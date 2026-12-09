/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Term-0 cell bounds from the certified Gaussian CDF table

Ledger item 12.21c, stage 10.  This module turns the certified one-sided tail
bounds `tailHi_le_tailHiFix` / `tailLoFix_le_gaussTail` into the 64 per-cell
mass bounds for term 0.

The geometric content is one generic identity: for `0 ≤ a ≤ b` and `θ > 0`, the
Gaussian mass of `{z | θ z² ∈ [a, b)}` is the difference of the absolute tails
at `√(a/θ)` and `√(b/θ)`:

```
gaussTailAbs_cell : mass = gaussTailAbs √(a/θ) - gaussTailAbs √(b/θ)
```

Each of the 64 cell theorems then feeds `gaussCell_bounds` with the four
rational square-root brackets of `D2CDFTable0`, rewrites the table entries
through `cellLoZ` / `cellHiZ`, and compares the fixed-scale endpoints with the
certified real bounds.

## Roadmap

- ✔ `gaussTailAbs_cell` — the generic cell identity.
- ✔ `d2_theta0_ge`, `d2_theta0_le`, `d2_theta0_pos` — the eigenvalue bracket.
- ✔ `tailLo_le_tailLoFix` — the two-regime rational lower bound, packaged.
- ✔ `d2_cdf_cell0_0 … d2_cdf_cell0_63` — the 64 cell bounds.
-/

import SteinGate.Numerics.GaussianTailCDFSound
import SteinGate.Numerics.D2CDFTable0
import SteinGate.Numerics.D2CellMassAnalytic

open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal Topology

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace SteinGate

/-! ## §1 The generic cell identity -/

/-- **The generic cell identity.**  For `0 ≤ a ≤ b` and `θ > 0`,
`P(θ Z² ∈ [a, b))` is the difference of the two absolute Gaussian tails at
`√(a/θ)` and `√(b/θ)`. -/
theorem gaussTailAbs_cell {a b θ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hθ : 0 < θ) :
    (gaussianReal 0 1).real {z : ℝ | θ * z^2 ∈ Set.Ico a b}
      = gaussTailAbs (Real.sqrt (a/θ)) - gaussTailAbs (Real.sqrt (b/θ)) := by
  have hb0 : 0 ≤ b := le_trans ha hab
  have hle : Real.sqrt (a/θ) ≤ Real.sqrt (b/θ) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab hθ.le)
  have hset : {z : ℝ | θ * z^2 ∈ Set.Ico a b}
      = {z : ℝ | Real.sqrt (a/θ) ≤ |z|} \ {z : ℝ | Real.sqrt (b/θ) ≤ |z|} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_sdiff]
    have h1 : Real.sqrt (a/θ) ≤ |z| ↔ a ≤ θ * z^2 := by
      rw [Real.sqrt_le_left (abs_nonneg z), sq_abs, div_le_iff₀ hθ]
      constructor <;> intro h <;> nlinarith
    have h2 : |z| < Real.sqrt (b/θ) ↔ θ * z^2 < b := by
      rw [Real.lt_sqrt (abs_nonneg z), sq_abs, lt_div_iff₀ hθ]
      constructor <;> intro h <;> nlinarith
    constructor
    · rintro ⟨hlo, hhi⟩
      exact ⟨h1.mpr hlo, not_le.mpr (h2.mpr hhi)⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨h1.mp hlo, h2.mp (not_le.mp hhi)⟩
  have hmeas : MeasurableSet {z : ℝ | Real.sqrt (b/θ) ≤ |z|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hsub : {z : ℝ | Real.sqrt (b/θ) ≤ |z|} ⊆ {z : ℝ | Real.sqrt (a/θ) ≤ |z|} := by
    intro z hz
    exact le_trans hle hz
  rw [hset, measureReal_sdiff hsub hmeas]
  rfl

/-! ## §2 The eigenvalue bracket for term 0 -/

/-- `16/1419 ≤ d2_theta0`. -/
theorem d2_theta0_ge : (16/1419 : ℝ) ≤ d2_theta0 := by
  have hb := d2_eigenvalues₀_bracket (0 : Fin 12)
  change (d2_bracketLo 0 : ℝ) ≤ d2_theta0 ∧
    d2_theta0 ≤ (d2_bracketHi 0 : ℝ) at hb
  have h1 := hb.1
  norm_num [d2_bracketLo, d2_bracketLoN] at h1
  exact h1

/-- `d2_theta0 ≤ 115/10199`. -/
theorem d2_theta0_le : d2_theta0 ≤ (115/10199 : ℝ) := by
  have hb := d2_eigenvalues₀_bracket (0 : Fin 12)
  change (d2_bracketLo 0 : ℝ) ≤ d2_theta0 ∧
    d2_theta0 ≤ (d2_bracketHi 0 : ℝ) at hb
  have h1 := hb.2
  norm_num [d2_bracketHi, d2_bracketHiN] at h1
  exact h1

/-- `d2_theta0 > 0`. -/
theorem d2_theta0_pos : 0 < d2_theta0 :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 16/1419) d2_theta0_ge

/-- The packaged two-regime rational lower bound for `tailLo`. -/
theorem tailLo_le_tailLoFix (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) :
    ((tailLoFix p q).lo : ℚ) / (fixD : ℚ) ≤ tailLo ((p:ℚ)/q) := by
  by_cases h : p ≤ 4*q
  · exact tailLoFix_le_tailLo_of_le p q hp hq h
  · exact tailLo_le_tailLoFix_of_ge p q hp hq (by omega)

/-- The packaged two-regime rational upper bound for `tailHi`. -/
theorem tailHi_le_tailHiFixQ (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) :
    tailHi ((p:ℚ)/q) ≤ ((tailHiFix p q).hi : ℚ) / (fixD : ℚ) := by
  by_cases h : p ≤ 4*q
  · exact tailHi_le_tailHiFix_of_le p q hp hq h
  · exact tailHi_le_tailHiFix_of_ge p q hp hq (by omega)

/-! ## §3 The table entries as rationals -/

/-- `rLo k = p/q` for the lower boundary bracket `(p, q) = table0RLo[k]`. -/
def rLo (k : ℕ) : ℚ :=
  ((table0RLo.getD k 0).1 : ℚ) / ((table0RLo.getD k 0).2 : ℚ)

/-- `rHi k = p/q` for the upper boundary bracket `(p, q) = table0RHi[k]`. -/
def rHi (k : ℕ) : ℚ :=
  ((table0RHi.getD k 0).1 : ℚ) / ((table0RHi.getD k 0).2 : ℚ)

/-- The lower cell value as a `Fix` expression. -/
def cellLoZ (k : ℕ) : ℤ :=
  (tailLoFix (table0RHi.getD k 0).1 (table0RHi.getD k 0).2).lo
    - (tailHiFix (table0RLo.getD (k+1) 0).1 (table0RLo.getD (k+1) 0).2).hi

/-- The upper cell value as a `Fix` expression. -/
def cellHiZ (k : ℕ) : ℤ :=
  (tailHiFix (table0RLo.getD k 0).1 (table0RLo.getD k 0).2).hi
    - (tailLoFix (table0RHi.getD (k+1) 0).1 (table0RHi.getD (k+1) 0).2).lo

/-! ## §4 The 64 cell bounds -/

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_0 :
    max 0 ((((table0CellLo.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((0 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 0 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 0 0 = cellLoZ 0 := rfl
  have hCH : table0CellHi.getD 0 0 = cellHiZ 0 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 0 : ℚ) : ℝ)
      ≤ Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 0 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (0 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (0 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((0 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 0) (rAHi := rHi 0)
    (rBLo := rLo (0 + 1)) (rBHi := rHi (0 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 0 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 0) - tailHi (rLo (0 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 0 0).1 (table0RHi.getD 0 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 0) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (0 + 1))
          ≤ (((tailHiFix (table0RLo.getD (0 + 1) 0).1
              (table0RLo.getD (0 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 0) : ℚ) : ℝ) - ((tailHi (rLo (0 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((0 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((0 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((0 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 0) - tailLo (rHi (0 + 1))
        ≤ (((cellHiZ 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 0)
          ≤ (((tailHiFix (table0RLo.getD 0 0).1
              (table0RLo.getD 0 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (0 + 1) 0).1
            (table0RHi.getD (0 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (0 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 0) : ℚ) : ℝ) - ((tailLo (rHi (0 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_1 :
    max 0 ((((table0CellLo.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((1 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 1 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 1 0 = cellLoZ 1 := rfl
  have hCH : table0CellHi.getD 1 0 = cellHiZ 1 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 1 : ℚ) : ℝ)
      ≤ Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 1 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (1 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (1 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((1 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 1) (rAHi := rHi 1)
    (rBLo := rLo (1 + 1)) (rBHi := rHi (1 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 1 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 1) - tailHi (rLo (1 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 1 0).1 (table0RHi.getD 1 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 1) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (1 + 1))
          ≤ (((tailHiFix (table0RLo.getD (1 + 1) 0).1
              (table0RLo.getD (1 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 1) : ℚ) : ℝ) - ((tailHi (rLo (1 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((1 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((1 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((1 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 1) - tailLo (rHi (1 + 1))
        ≤ (((cellHiZ 1 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 1)
          ≤ (((tailHiFix (table0RLo.getD 1 0).1
              (table0RLo.getD 1 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (1 + 1) 0).1
            (table0RHi.getD (1 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (1 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 1) : ℚ) : ℝ) - ((tailLo (rHi (1 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 1 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_2 :
    max 0 ((((table0CellLo.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((2 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 2 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 2 0 = cellLoZ 2 := rfl
  have hCH : table0CellHi.getD 2 0 = cellHiZ 2 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 2 : ℚ) : ℝ)
      ≤ Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 2 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (2 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (2 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((2 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 2) (rAHi := rHi 2)
    (rBLo := rLo (2 + 1)) (rBHi := rHi (2 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 2 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 2) - tailHi (rLo (2 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 2 0).1 (table0RHi.getD 2 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 2) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (2 + 1))
          ≤ (((tailHiFix (table0RLo.getD (2 + 1) 0).1
              (table0RLo.getD (2 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 2) : ℚ) : ℝ) - ((tailHi (rLo (2 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((2 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((2 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((2 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 2) - tailLo (rHi (2 + 1))
        ≤ (((cellHiZ 2 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 2)
          ≤ (((tailHiFix (table0RLo.getD 2 0).1
              (table0RLo.getD 2 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (2 + 1) 0).1
            (table0RHi.getD (2 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (2 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 2) : ℚ) : ℝ) - ((tailLo (rHi (2 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 2 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_3 :
    max 0 ((((table0CellLo.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((3 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 3 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 3 0 = cellLoZ 3 := rfl
  have hCH : table0CellHi.getD 3 0 = cellHiZ 3 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 3 : ℚ) : ℝ)
      ≤ Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 3 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (3 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (3 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((3 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 3) (rAHi := rHi 3)
    (rBLo := rLo (3 + 1)) (rBHi := rHi (3 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 3 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 3) - tailHi (rLo (3 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 3 0).1 (table0RHi.getD 3 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 3) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (3 + 1))
          ≤ (((tailHiFix (table0RLo.getD (3 + 1) 0).1
              (table0RLo.getD (3 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 3) : ℚ) : ℝ) - ((tailHi (rLo (3 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((3 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((3 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((3 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 3) - tailLo (rHi (3 + 1))
        ≤ (((cellHiZ 3 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 3)
          ≤ (((tailHiFix (table0RLo.getD 3 0).1
              (table0RLo.getD 3 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (3 + 1) 0).1
            (table0RHi.getD (3 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (3 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 3) : ℚ) : ℝ) - ((tailLo (rHi (3 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 3 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_4 :
    max 0 ((((table0CellLo.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((4 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 4 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 4 0 = cellLoZ 4 := rfl
  have hCH : table0CellHi.getD 4 0 = cellHiZ 4 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 4 : ℚ) : ℝ)
      ≤ Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 4 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (4 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (4 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((4 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 4) (rAHi := rHi 4)
    (rBLo := rLo (4 + 1)) (rBHi := rHi (4 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 4 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 4) - tailHi (rLo (4 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 4 0).1 (table0RHi.getD 4 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 4) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (4 + 1))
          ≤ (((tailHiFix (table0RLo.getD (4 + 1) 0).1
              (table0RLo.getD (4 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 4) : ℚ) : ℝ) - ((tailHi (rLo (4 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((4 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((4 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((4 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 4) - tailLo (rHi (4 + 1))
        ≤ (((cellHiZ 4 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 4)
          ≤ (((tailHiFix (table0RLo.getD 4 0).1
              (table0RLo.getD 4 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (4 + 1) 0).1
            (table0RHi.getD (4 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (4 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 4) : ℚ) : ℝ) - ((tailLo (rHi (4 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 4 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_5 :
    max 0 ((((table0CellLo.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((5 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 5 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 5 0 = cellLoZ 5 := rfl
  have hCH : table0CellHi.getD 5 0 = cellHiZ 5 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 5 : ℚ) : ℝ)
      ≤ Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 5 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (5 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (5 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((5 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 5) (rAHi := rHi 5)
    (rBLo := rLo (5 + 1)) (rBHi := rHi (5 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 5 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 5) - tailHi (rLo (5 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 5 0).1 (table0RHi.getD 5 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 5) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (5 + 1))
          ≤ (((tailHiFix (table0RLo.getD (5 + 1) 0).1
              (table0RLo.getD (5 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 5) : ℚ) : ℝ) - ((tailHi (rLo (5 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((5 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((5 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((5 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 5) - tailLo (rHi (5 + 1))
        ≤ (((cellHiZ 5 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 5)
          ≤ (((tailHiFix (table0RLo.getD 5 0).1
              (table0RLo.getD 5 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (5 + 1) 0).1
            (table0RHi.getD (5 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (5 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 5) : ℚ) : ℝ) - ((tailLo (rHi (5 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 5 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_6 :
    max 0 ((((table0CellLo.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((6 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 6 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 6 0 = cellLoZ 6 := rfl
  have hCH : table0CellHi.getD 6 0 = cellHiZ 6 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 6 : ℚ) : ℝ)
      ≤ Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 6 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (6 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (6 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((6 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 6) (rAHi := rHi 6)
    (rBLo := rLo (6 + 1)) (rBHi := rHi (6 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 6 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 6) - tailHi (rLo (6 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 6 0).1 (table0RHi.getD 6 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 6) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (6 + 1))
          ≤ (((tailHiFix (table0RLo.getD (6 + 1) 0).1
              (table0RLo.getD (6 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 6) : ℚ) : ℝ) - ((tailHi (rLo (6 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((6 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((6 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((6 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 6) - tailLo (rHi (6 + 1))
        ≤ (((cellHiZ 6 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 6)
          ≤ (((tailHiFix (table0RLo.getD 6 0).1
              (table0RLo.getD 6 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (6 + 1) 0).1
            (table0RHi.getD (6 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (6 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 6) : ℚ) : ℝ) - ((tailLo (rHi (6 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 6 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_7 :
    max 0 ((((table0CellLo.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((7 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 7 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 7 0 = cellLoZ 7 := rfl
  have hCH : table0CellHi.getD 7 0 = cellHiZ 7 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 7 : ℚ) : ℝ)
      ≤ Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 7 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (7 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (7 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((7 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 7) (rAHi := rHi 7)
    (rBLo := rLo (7 + 1)) (rBHi := rHi (7 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 7 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 7) - tailHi (rLo (7 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 7 0).1 (table0RHi.getD 7 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 7) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (7 + 1))
          ≤ (((tailHiFix (table0RLo.getD (7 + 1) 0).1
              (table0RLo.getD (7 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 7) : ℚ) : ℝ) - ((tailHi (rLo (7 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((7 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((7 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((7 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 7) - tailLo (rHi (7 + 1))
        ≤ (((cellHiZ 7 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 7)
          ≤ (((tailHiFix (table0RLo.getD 7 0).1
              (table0RLo.getD 7 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (7 + 1) 0).1
            (table0RHi.getD (7 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (7 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 7) : ℚ) : ℝ) - ((tailLo (rHi (7 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 7 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_8 :
    max 0 ((((table0CellLo.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((8 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 8 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 8 0 = cellLoZ 8 := rfl
  have hCH : table0CellHi.getD 8 0 = cellHiZ 8 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 8 : ℚ) : ℝ)
      ≤ Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 8 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (8 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (8 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((8 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 8) (rAHi := rHi 8)
    (rBLo := rLo (8 + 1)) (rBHi := rHi (8 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 8 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 8) - tailHi (rLo (8 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 8 0).1 (table0RHi.getD 8 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 8) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (8 + 1))
          ≤ (((tailHiFix (table0RLo.getD (8 + 1) 0).1
              (table0RLo.getD (8 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 8) : ℚ) : ℝ) - ((tailHi (rLo (8 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((8 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((8 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((8 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 8) - tailLo (rHi (8 + 1))
        ≤ (((cellHiZ 8 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 8)
          ≤ (((tailHiFix (table0RLo.getD 8 0).1
              (table0RLo.getD 8 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (8 + 1) 0).1
            (table0RHi.getD (8 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (8 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 8) : ℚ) : ℝ) - ((tailLo (rHi (8 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 8 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_9 :
    max 0 ((((table0CellLo.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((9 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 9 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 9 0 = cellLoZ 9 := rfl
  have hCH : table0CellHi.getD 9 0 = cellHiZ 9 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 9 : ℚ) : ℝ)
      ≤ Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 9 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (9 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (9 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((9 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 9) (rAHi := rHi 9)
    (rBLo := rLo (9 + 1)) (rBHi := rHi (9 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 9 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 9) - tailHi (rLo (9 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 9 0).1 (table0RHi.getD 9 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 9) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (9 + 1))
          ≤ (((tailHiFix (table0RLo.getD (9 + 1) 0).1
              (table0RLo.getD (9 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 9) : ℚ) : ℝ) - ((tailHi (rLo (9 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((9 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((9 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((9 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 9) - tailLo (rHi (9 + 1))
        ≤ (((cellHiZ 9 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 9)
          ≤ (((tailHiFix (table0RLo.getD 9 0).1
              (table0RLo.getD 9 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (9 + 1) 0).1
            (table0RHi.getD (9 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (9 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 9) : ℚ) : ℝ) - ((tailLo (rHi (9 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 9 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_10 :
    max 0 ((((table0CellLo.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((10 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 10 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 10 0 = cellLoZ 10 := rfl
  have hCH : table0CellHi.getD 10 0 = cellHiZ 10 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 10 : ℚ) : ℝ)
      ≤ Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 10 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (10 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (10 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((10 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 10) (rAHi := rHi 10)
    (rBLo := rLo (10 + 1)) (rBHi := rHi (10 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 10 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 10) - tailHi (rLo (10 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 10 0).1 (table0RHi.getD 10 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 10) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (10 + 1))
          ≤ (((tailHiFix (table0RLo.getD (10 + 1) 0).1
              (table0RLo.getD (10 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 10) : ℚ) : ℝ) - ((tailHi (rLo (10 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((10 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((10 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((10 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 10) - tailLo (rHi (10 + 1))
        ≤ (((cellHiZ 10 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 10)
          ≤ (((tailHiFix (table0RLo.getD 10 0).1
              (table0RLo.getD 10 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (10 + 1) 0).1
            (table0RHi.getD (10 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (10 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 10) : ℚ) : ℝ) - ((tailLo (rHi (10 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 10 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_11 :
    max 0 ((((table0CellLo.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((11 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 11 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 11 0 = cellLoZ 11 := rfl
  have hCH : table0CellHi.getD 11 0 = cellHiZ 11 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 11 : ℚ) : ℝ)
      ≤ Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 11 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (11 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (11 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((11 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 11) (rAHi := rHi 11)
    (rBLo := rLo (11 + 1)) (rBHi := rHi (11 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 11 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 11) - tailHi (rLo (11 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 11 0).1 (table0RHi.getD 11 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 11) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (11 + 1))
          ≤ (((tailHiFix (table0RLo.getD (11 + 1) 0).1
              (table0RLo.getD (11 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 11) : ℚ) : ℝ) - ((tailHi (rLo (11 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((11 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((11 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((11 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 11) - tailLo (rHi (11 + 1))
        ≤ (((cellHiZ 11 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 11)
          ≤ (((tailHiFix (table0RLo.getD 11 0).1
              (table0RLo.getD 11 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (11 + 1) 0).1
            (table0RHi.getD (11 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (11 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 11) : ℚ) : ℝ) - ((tailLo (rHi (11 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 11 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_12 :
    max 0 ((((table0CellLo.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((12 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 12 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 12 0 = cellLoZ 12 := rfl
  have hCH : table0CellHi.getD 12 0 = cellHiZ 12 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 12 : ℚ) : ℝ)
      ≤ Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 12 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (12 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (12 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((12 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 12) (rAHi := rHi 12)
    (rBLo := rLo (12 + 1)) (rBHi := rHi (12 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 12 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 12) - tailHi (rLo (12 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 12 0).1 (table0RHi.getD 12 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 12) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (12 + 1))
          ≤ (((tailHiFix (table0RLo.getD (12 + 1) 0).1
              (table0RLo.getD (12 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 12) : ℚ) : ℝ) - ((tailHi (rLo (12 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((12 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((12 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((12 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 12) - tailLo (rHi (12 + 1))
        ≤ (((cellHiZ 12 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 12)
          ≤ (((tailHiFix (table0RLo.getD 12 0).1
              (table0RLo.getD 12 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (12 + 1) 0).1
            (table0RHi.getD (12 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (12 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 12) : ℚ) : ℝ) - ((tailLo (rHi (12 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 12 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_13 :
    max 0 ((((table0CellLo.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((13 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 13 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 13 0 = cellLoZ 13 := rfl
  have hCH : table0CellHi.getD 13 0 = cellHiZ 13 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 13 : ℚ) : ℝ)
      ≤ Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 13 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (13 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (13 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((13 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 13) (rAHi := rHi 13)
    (rBLo := rLo (13 + 1)) (rBHi := rHi (13 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 13 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 13) - tailHi (rLo (13 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 13 0).1 (table0RHi.getD 13 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 13) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (13 + 1))
          ≤ (((tailHiFix (table0RLo.getD (13 + 1) 0).1
              (table0RLo.getD (13 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 13) : ℚ) : ℝ) - ((tailHi (rLo (13 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((13 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((13 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((13 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 13) - tailLo (rHi (13 + 1))
        ≤ (((cellHiZ 13 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 13)
          ≤ (((tailHiFix (table0RLo.getD 13 0).1
              (table0RLo.getD 13 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (13 + 1) 0).1
            (table0RHi.getD (13 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (13 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 13) : ℚ) : ℝ) - ((tailLo (rHi (13 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 13 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_14 :
    max 0 ((((table0CellLo.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((14 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 14 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 14 0 = cellLoZ 14 := rfl
  have hCH : table0CellHi.getD 14 0 = cellHiZ 14 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 14 : ℚ) : ℝ)
      ≤ Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 14 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (14 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (14 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((14 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 14) (rAHi := rHi 14)
    (rBLo := rLo (14 + 1)) (rBHi := rHi (14 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 14 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 14) - tailHi (rLo (14 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 14 0).1 (table0RHi.getD 14 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 14) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (14 + 1))
          ≤ (((tailHiFix (table0RLo.getD (14 + 1) 0).1
              (table0RLo.getD (14 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 14) : ℚ) : ℝ) - ((tailHi (rLo (14 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((14 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((14 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((14 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 14) - tailLo (rHi (14 + 1))
        ≤ (((cellHiZ 14 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 14)
          ≤ (((tailHiFix (table0RLo.getD 14 0).1
              (table0RLo.getD 14 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (14 + 1) 0).1
            (table0RHi.getD (14 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (14 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 14) : ℚ) : ℝ) - ((tailLo (rHi (14 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 14 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_15 :
    max 0 ((((table0CellLo.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((15 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 15 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 15 0 = cellLoZ 15 := rfl
  have hCH : table0CellHi.getD 15 0 = cellHiZ 15 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 15 : ℚ) : ℝ)
      ≤ Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 15 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (15 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (15 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((15 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 15) (rAHi := rHi 15)
    (rBLo := rLo (15 + 1)) (rBHi := rHi (15 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 15 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 15) - tailHi (rLo (15 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 15 0).1 (table0RHi.getD 15 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 15) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (15 + 1))
          ≤ (((tailHiFix (table0RLo.getD (15 + 1) 0).1
              (table0RLo.getD (15 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 15) : ℚ) : ℝ) - ((tailHi (rLo (15 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((15 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((15 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((15 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 15) - tailLo (rHi (15 + 1))
        ≤ (((cellHiZ 15 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 15)
          ≤ (((tailHiFix (table0RLo.getD 15 0).1
              (table0RLo.getD 15 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (15 + 1) 0).1
            (table0RHi.getD (15 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (15 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 15) : ℚ) : ℝ) - ((tailLo (rHi (15 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 15 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_16 :
    max 0 ((((table0CellLo.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((16 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 16 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 16 0 = cellLoZ 16 := rfl
  have hCH : table0CellHi.getD 16 0 = cellHiZ 16 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 16 : ℚ) : ℝ)
      ≤ Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 16 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (16 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (16 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((16 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 16) (rAHi := rHi 16)
    (rBLo := rLo (16 + 1)) (rBHi := rHi (16 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 16 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 16) - tailHi (rLo (16 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 16 0).1 (table0RHi.getD 16 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 16) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (16 + 1))
          ≤ (((tailHiFix (table0RLo.getD (16 + 1) 0).1
              (table0RLo.getD (16 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 16) : ℚ) : ℝ) - ((tailHi (rLo (16 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((16 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((16 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((16 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 16) - tailLo (rHi (16 + 1))
        ≤ (((cellHiZ 16 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 16)
          ≤ (((tailHiFix (table0RLo.getD 16 0).1
              (table0RLo.getD 16 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (16 + 1) 0).1
            (table0RHi.getD (16 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (16 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 16) : ℚ) : ℝ) - ((tailLo (rHi (16 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 16 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_17 :
    max 0 ((((table0CellLo.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((17 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 17 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 17 0 = cellLoZ 17 := rfl
  have hCH : table0CellHi.getD 17 0 = cellHiZ 17 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 17 : ℚ) : ℝ)
      ≤ Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 17 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (17 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (17 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((17 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 17) (rAHi := rHi 17)
    (rBLo := rLo (17 + 1)) (rBHi := rHi (17 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 17 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 17) - tailHi (rLo (17 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 17 0).1 (table0RHi.getD 17 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 17) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (17 + 1))
          ≤ (((tailHiFix (table0RLo.getD (17 + 1) 0).1
              (table0RLo.getD (17 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 17) : ℚ) : ℝ) - ((tailHi (rLo (17 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((17 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((17 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((17 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 17) - tailLo (rHi (17 + 1))
        ≤ (((cellHiZ 17 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 17)
          ≤ (((tailHiFix (table0RLo.getD 17 0).1
              (table0RLo.getD 17 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (17 + 1) 0).1
            (table0RHi.getD (17 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (17 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 17) : ℚ) : ℝ) - ((tailLo (rHi (17 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 17 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_18 :
    max 0 ((((table0CellLo.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((18 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 18 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 18 0 = cellLoZ 18 := rfl
  have hCH : table0CellHi.getD 18 0 = cellHiZ 18 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 18 : ℚ) : ℝ)
      ≤ Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 18 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (18 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (18 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((18 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 18) (rAHi := rHi 18)
    (rBLo := rLo (18 + 1)) (rBHi := rHi (18 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 18 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 18) - tailHi (rLo (18 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 18 0).1 (table0RHi.getD 18 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 18) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (18 + 1))
          ≤ (((tailHiFix (table0RLo.getD (18 + 1) 0).1
              (table0RLo.getD (18 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 18) : ℚ) : ℝ) - ((tailHi (rLo (18 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((18 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((18 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((18 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 18) - tailLo (rHi (18 + 1))
        ≤ (((cellHiZ 18 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 18)
          ≤ (((tailHiFix (table0RLo.getD 18 0).1
              (table0RLo.getD 18 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (18 + 1) 0).1
            (table0RHi.getD (18 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (18 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 18) : ℚ) : ℝ) - ((tailLo (rHi (18 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 18 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_19 :
    max 0 ((((table0CellLo.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((19 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 19 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 19 0 = cellLoZ 19 := rfl
  have hCH : table0CellHi.getD 19 0 = cellHiZ 19 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 19 : ℚ) : ℝ)
      ≤ Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 19 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (19 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (19 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((19 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 19) (rAHi := rHi 19)
    (rBLo := rLo (19 + 1)) (rBHi := rHi (19 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 19 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 19) - tailHi (rLo (19 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 19 0).1 (table0RHi.getD 19 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 19) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (19 + 1))
          ≤ (((tailHiFix (table0RLo.getD (19 + 1) 0).1
              (table0RLo.getD (19 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 19) : ℚ) : ℝ) - ((tailHi (rLo (19 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((19 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((19 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((19 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 19) - tailLo (rHi (19 + 1))
        ≤ (((cellHiZ 19 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 19)
          ≤ (((tailHiFix (table0RLo.getD 19 0).1
              (table0RLo.getD 19 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (19 + 1) 0).1
            (table0RHi.getD (19 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (19 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 19) : ℚ) : ℝ) - ((tailLo (rHi (19 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 19 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_20 :
    max 0 ((((table0CellLo.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((20 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 20 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 20 0 = cellLoZ 20 := rfl
  have hCH : table0CellHi.getD 20 0 = cellHiZ 20 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 20 : ℚ) : ℝ)
      ≤ Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 20 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (20 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (20 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((20 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 20) (rAHi := rHi 20)
    (rBLo := rLo (20 + 1)) (rBHi := rHi (20 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 20 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 20) - tailHi (rLo (20 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 20 0).1 (table0RHi.getD 20 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 20) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (20 + 1))
          ≤ (((tailHiFix (table0RLo.getD (20 + 1) 0).1
              (table0RLo.getD (20 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 20) : ℚ) : ℝ) - ((tailHi (rLo (20 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((20 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((20 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((20 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 20) - tailLo (rHi (20 + 1))
        ≤ (((cellHiZ 20 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 20)
          ≤ (((tailHiFix (table0RLo.getD 20 0).1
              (table0RLo.getD 20 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (20 + 1) 0).1
            (table0RHi.getD (20 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (20 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 20) : ℚ) : ℝ) - ((tailLo (rHi (20 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 20 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_21 :
    max 0 ((((table0CellLo.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((21 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 21 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 21 0 = cellLoZ 21 := rfl
  have hCH : table0CellHi.getD 21 0 = cellHiZ 21 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 21 : ℚ) : ℝ)
      ≤ Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 21 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (21 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (21 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((21 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 21) (rAHi := rHi 21)
    (rBLo := rLo (21 + 1)) (rBHi := rHi (21 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 21 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 21) - tailHi (rLo (21 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 21 0).1 (table0RHi.getD 21 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 21) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (21 + 1))
          ≤ (((tailHiFix (table0RLo.getD (21 + 1) 0).1
              (table0RLo.getD (21 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 21) : ℚ) : ℝ) - ((tailHi (rLo (21 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((21 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((21 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((21 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 21) - tailLo (rHi (21 + 1))
        ≤ (((cellHiZ 21 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 21)
          ≤ (((tailHiFix (table0RLo.getD 21 0).1
              (table0RLo.getD 21 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (21 + 1) 0).1
            (table0RHi.getD (21 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (21 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 21) : ℚ) : ℝ) - ((tailLo (rHi (21 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 21 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_22 :
    max 0 ((((table0CellLo.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((22 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 22 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 22 0 = cellLoZ 22 := rfl
  have hCH : table0CellHi.getD 22 0 = cellHiZ 22 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 22 : ℚ) : ℝ)
      ≤ Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 22 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (22 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (22 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((22 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 22) (rAHi := rHi 22)
    (rBLo := rLo (22 + 1)) (rBHi := rHi (22 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 22 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 22) - tailHi (rLo (22 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 22 0).1 (table0RHi.getD 22 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 22) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (22 + 1))
          ≤ (((tailHiFix (table0RLo.getD (22 + 1) 0).1
              (table0RLo.getD (22 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 22) : ℚ) : ℝ) - ((tailHi (rLo (22 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((22 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((22 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((22 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 22) - tailLo (rHi (22 + 1))
        ≤ (((cellHiZ 22 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 22)
          ≤ (((tailHiFix (table0RLo.getD 22 0).1
              (table0RLo.getD 22 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (22 + 1) 0).1
            (table0RHi.getD (22 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (22 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 22) : ℚ) : ℝ) - ((tailLo (rHi (22 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 22 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_23 :
    max 0 ((((table0CellLo.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((23 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 23 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 23 0 = cellLoZ 23 := rfl
  have hCH : table0CellHi.getD 23 0 = cellHiZ 23 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 23 : ℚ) : ℝ)
      ≤ Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 23 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (23 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (23 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((23 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 23) (rAHi := rHi 23)
    (rBLo := rLo (23 + 1)) (rBHi := rHi (23 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 23 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 23) - tailHi (rLo (23 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 23 0).1 (table0RHi.getD 23 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 23) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (23 + 1))
          ≤ (((tailHiFix (table0RLo.getD (23 + 1) 0).1
              (table0RLo.getD (23 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 23) : ℚ) : ℝ) - ((tailHi (rLo (23 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((23 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((23 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((23 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 23) - tailLo (rHi (23 + 1))
        ≤ (((cellHiZ 23 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 23)
          ≤ (((tailHiFix (table0RLo.getD 23 0).1
              (table0RLo.getD 23 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (23 + 1) 0).1
            (table0RHi.getD (23 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (23 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 23) : ℚ) : ℝ) - ((tailLo (rHi (23 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 23 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_24 :
    max 0 ((((table0CellLo.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((24 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 24 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 24 0 = cellLoZ 24 := rfl
  have hCH : table0CellHi.getD 24 0 = cellHiZ 24 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 24 : ℚ) : ℝ)
      ≤ Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 24 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (24 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (24 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((24 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 24) (rAHi := rHi 24)
    (rBLo := rLo (24 + 1)) (rBHi := rHi (24 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 24 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 24) - tailHi (rLo (24 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 24 0).1 (table0RHi.getD 24 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 24) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (24 + 1))
          ≤ (((tailHiFix (table0RLo.getD (24 + 1) 0).1
              (table0RLo.getD (24 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 24) : ℚ) : ℝ) - ((tailHi (rLo (24 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((24 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((24 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((24 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 24) - tailLo (rHi (24 + 1))
        ≤ (((cellHiZ 24 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 24)
          ≤ (((tailHiFix (table0RLo.getD 24 0).1
              (table0RLo.getD 24 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (24 + 1) 0).1
            (table0RHi.getD (24 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (24 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 24) : ℚ) : ℝ) - ((tailLo (rHi (24 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 24 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_25 :
    max 0 ((((table0CellLo.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((25 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 25 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 25 0 = cellLoZ 25 := rfl
  have hCH : table0CellHi.getD 25 0 = cellHiZ 25 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 25 : ℚ) : ℝ)
      ≤ Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 25 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (25 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (25 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((25 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 25) (rAHi := rHi 25)
    (rBLo := rLo (25 + 1)) (rBHi := rHi (25 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 25 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 25) - tailHi (rLo (25 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 25 0).1 (table0RHi.getD 25 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 25) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (25 + 1))
          ≤ (((tailHiFix (table0RLo.getD (25 + 1) 0).1
              (table0RLo.getD (25 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 25) : ℚ) : ℝ) - ((tailHi (rLo (25 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((25 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((25 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((25 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 25) - tailLo (rHi (25 + 1))
        ≤ (((cellHiZ 25 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 25)
          ≤ (((tailHiFix (table0RLo.getD 25 0).1
              (table0RLo.getD 25 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (25 + 1) 0).1
            (table0RHi.getD (25 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (25 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 25) : ℚ) : ℝ) - ((tailLo (rHi (25 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 25 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_26 :
    max 0 ((((table0CellLo.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((26 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 26 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 26 0 = cellLoZ 26 := rfl
  have hCH : table0CellHi.getD 26 0 = cellHiZ 26 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 26 : ℚ) : ℝ)
      ≤ Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 26 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (26 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (26 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((26 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 26) (rAHi := rHi 26)
    (rBLo := rLo (26 + 1)) (rBHi := rHi (26 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 26 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 26) - tailHi (rLo (26 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 26 0).1 (table0RHi.getD 26 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 26) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (26 + 1))
          ≤ (((tailHiFix (table0RLo.getD (26 + 1) 0).1
              (table0RLo.getD (26 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 26) : ℚ) : ℝ) - ((tailHi (rLo (26 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((26 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((26 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((26 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 26) - tailLo (rHi (26 + 1))
        ≤ (((cellHiZ 26 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 26)
          ≤ (((tailHiFix (table0RLo.getD 26 0).1
              (table0RLo.getD 26 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (26 + 1) 0).1
            (table0RHi.getD (26 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (26 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 26) : ℚ) : ℝ) - ((tailLo (rHi (26 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 26 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_27 :
    max 0 ((((table0CellLo.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((27 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 27 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 27 0 = cellLoZ 27 := rfl
  have hCH : table0CellHi.getD 27 0 = cellHiZ 27 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 27 : ℚ) : ℝ)
      ≤ Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 27 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (27 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (27 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((27 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 27) (rAHi := rHi 27)
    (rBLo := rLo (27 + 1)) (rBHi := rHi (27 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 27 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 27) - tailHi (rLo (27 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 27 0).1 (table0RHi.getD 27 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 27) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (27 + 1))
          ≤ (((tailHiFix (table0RLo.getD (27 + 1) 0).1
              (table0RLo.getD (27 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 27) : ℚ) : ℝ) - ((tailHi (rLo (27 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((27 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((27 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((27 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 27) - tailLo (rHi (27 + 1))
        ≤ (((cellHiZ 27 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 27)
          ≤ (((tailHiFix (table0RLo.getD 27 0).1
              (table0RLo.getD 27 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (27 + 1) 0).1
            (table0RHi.getD (27 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (27 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 27) : ℚ) : ℝ) - ((tailLo (rHi (27 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 27 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_28 :
    max 0 ((((table0CellLo.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((28 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 28 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 28 0 = cellLoZ 28 := rfl
  have hCH : table0CellHi.getD 28 0 = cellHiZ 28 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 28 : ℚ) : ℝ)
      ≤ Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 28 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (28 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (28 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((28 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 28) (rAHi := rHi 28)
    (rBLo := rLo (28 + 1)) (rBHi := rHi (28 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 28 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 28) - tailHi (rLo (28 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 28 0).1 (table0RHi.getD 28 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 28) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (28 + 1))
          ≤ (((tailHiFix (table0RLo.getD (28 + 1) 0).1
              (table0RLo.getD (28 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 28) : ℚ) : ℝ) - ((tailHi (rLo (28 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((28 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((28 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((28 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 28) - tailLo (rHi (28 + 1))
        ≤ (((cellHiZ 28 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 28)
          ≤ (((tailHiFix (table0RLo.getD 28 0).1
              (table0RLo.getD 28 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (28 + 1) 0).1
            (table0RHi.getD (28 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (28 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 28) : ℚ) : ℝ) - ((tailLo (rHi (28 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 28 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_29 :
    max 0 ((((table0CellLo.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((29 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 29 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 29 0 = cellLoZ 29 := rfl
  have hCH : table0CellHi.getD 29 0 = cellHiZ 29 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 29 : ℚ) : ℝ)
      ≤ Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 29 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (29 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (29 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((29 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 29) (rAHi := rHi 29)
    (rBLo := rLo (29 + 1)) (rBHi := rHi (29 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 29 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 29) - tailHi (rLo (29 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 29 0).1 (table0RHi.getD 29 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 29) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (29 + 1))
          ≤ (((tailHiFix (table0RLo.getD (29 + 1) 0).1
              (table0RLo.getD (29 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 29) : ℚ) : ℝ) - ((tailHi (rLo (29 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((29 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((29 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((29 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 29) - tailLo (rHi (29 + 1))
        ≤ (((cellHiZ 29 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 29)
          ≤ (((tailHiFix (table0RLo.getD 29 0).1
              (table0RLo.getD 29 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (29 + 1) 0).1
            (table0RHi.getD (29 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (29 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 29) : ℚ) : ℝ) - ((tailLo (rHi (29 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 29 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_30 :
    max 0 ((((table0CellLo.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((30 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 30 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 30 0 = cellLoZ 30 := rfl
  have hCH : table0CellHi.getD 30 0 = cellHiZ 30 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 30 : ℚ) : ℝ)
      ≤ Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 30 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (30 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (30 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((30 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 30) (rAHi := rHi 30)
    (rBLo := rLo (30 + 1)) (rBHi := rHi (30 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 30 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 30) - tailHi (rLo (30 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 30 0).1 (table0RHi.getD 30 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 30) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (30 + 1))
          ≤ (((tailHiFix (table0RLo.getD (30 + 1) 0).1
              (table0RLo.getD (30 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 30) : ℚ) : ℝ) - ((tailHi (rLo (30 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((30 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((30 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((30 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 30) - tailLo (rHi (30 + 1))
        ≤ (((cellHiZ 30 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 30)
          ≤ (((tailHiFix (table0RLo.getD 30 0).1
              (table0RLo.getD 30 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (30 + 1) 0).1
            (table0RHi.getD (30 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (30 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 30) : ℚ) : ℝ) - ((tailLo (rHi (30 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 30 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_31 :
    max 0 ((((table0CellLo.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((31 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 31 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 31 0 = cellLoZ 31 := rfl
  have hCH : table0CellHi.getD 31 0 = cellHiZ 31 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 31 : ℚ) : ℝ)
      ≤ Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 31 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (31 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (31 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((31 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 31) (rAHi := rHi 31)
    (rBLo := rLo (31 + 1)) (rBHi := rHi (31 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 31 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 31) - tailHi (rLo (31 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 31 0).1 (table0RHi.getD 31 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 31) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (31 + 1))
          ≤ (((tailHiFix (table0RLo.getD (31 + 1) 0).1
              (table0RLo.getD (31 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 31) : ℚ) : ℝ) - ((tailHi (rLo (31 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((31 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((31 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((31 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 31) - tailLo (rHi (31 + 1))
        ≤ (((cellHiZ 31 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 31)
          ≤ (((tailHiFix (table0RLo.getD 31 0).1
              (table0RLo.getD 31 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (31 + 1) 0).1
            (table0RHi.getD (31 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (31 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 31) : ℚ) : ℝ) - ((tailLo (rHi (31 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 31 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_32 :
    max 0 ((((table0CellLo.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((32 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 32 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 32 0 = cellLoZ 32 := rfl
  have hCH : table0CellHi.getD 32 0 = cellHiZ 32 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 32 : ℚ) : ℝ)
      ≤ Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 32 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (32 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (32 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((32 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 32) (rAHi := rHi 32)
    (rBLo := rLo (32 + 1)) (rBHi := rHi (32 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 32 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 32) - tailHi (rLo (32 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 32 0).1 (table0RHi.getD 32 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 32) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (32 + 1))
          ≤ (((tailHiFix (table0RLo.getD (32 + 1) 0).1
              (table0RLo.getD (32 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 32) : ℚ) : ℝ) - ((tailHi (rLo (32 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((32 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((32 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((32 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 32) - tailLo (rHi (32 + 1))
        ≤ (((cellHiZ 32 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 32)
          ≤ (((tailHiFix (table0RLo.getD 32 0).1
              (table0RLo.getD 32 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (32 + 1) 0).1
            (table0RHi.getD (32 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (32 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 32) : ℚ) : ℝ) - ((tailLo (rHi (32 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 32 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_33 :
    max 0 ((((table0CellLo.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((33 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 33 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 33 0 = cellLoZ 33 := rfl
  have hCH : table0CellHi.getD 33 0 = cellHiZ 33 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 33 : ℚ) : ℝ)
      ≤ Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 33 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (33 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (33 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((33 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 33) (rAHi := rHi 33)
    (rBLo := rLo (33 + 1)) (rBHi := rHi (33 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 33 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 33) - tailHi (rLo (33 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 33 0).1 (table0RHi.getD 33 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 33) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (33 + 1))
          ≤ (((tailHiFix (table0RLo.getD (33 + 1) 0).1
              (table0RLo.getD (33 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 33) : ℚ) : ℝ) - ((tailHi (rLo (33 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((33 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((33 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((33 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 33) - tailLo (rHi (33 + 1))
        ≤ (((cellHiZ 33 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 33)
          ≤ (((tailHiFix (table0RLo.getD 33 0).1
              (table0RLo.getD 33 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (33 + 1) 0).1
            (table0RHi.getD (33 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (33 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 33) : ℚ) : ℝ) - ((tailLo (rHi (33 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 33 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_34 :
    max 0 ((((table0CellLo.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((34 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 34 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 34 0 = cellLoZ 34 := rfl
  have hCH : table0CellHi.getD 34 0 = cellHiZ 34 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 34 : ℚ) : ℝ)
      ≤ Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 34 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (34 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (34 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((34 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 34) (rAHi := rHi 34)
    (rBLo := rLo (34 + 1)) (rBHi := rHi (34 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 34 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 34) - tailHi (rLo (34 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 34 0).1 (table0RHi.getD 34 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 34) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (34 + 1))
          ≤ (((tailHiFix (table0RLo.getD (34 + 1) 0).1
              (table0RLo.getD (34 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 34) : ℚ) : ℝ) - ((tailHi (rLo (34 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((34 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((34 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((34 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 34) - tailLo (rHi (34 + 1))
        ≤ (((cellHiZ 34 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 34)
          ≤ (((tailHiFix (table0RLo.getD 34 0).1
              (table0RLo.getD 34 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (34 + 1) 0).1
            (table0RHi.getD (34 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (34 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 34) : ℚ) : ℝ) - ((tailLo (rHi (34 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 34 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_35 :
    max 0 ((((table0CellLo.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((35 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 35 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 35 0 = cellLoZ 35 := rfl
  have hCH : table0CellHi.getD 35 0 = cellHiZ 35 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 35 : ℚ) : ℝ)
      ≤ Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 35 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (35 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (35 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((35 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 35) (rAHi := rHi 35)
    (rBLo := rLo (35 + 1)) (rBHi := rHi (35 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 35 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 35) - tailHi (rLo (35 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 35 0).1 (table0RHi.getD 35 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 35) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (35 + 1))
          ≤ (((tailHiFix (table0RLo.getD (35 + 1) 0).1
              (table0RLo.getD (35 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 35) : ℚ) : ℝ) - ((tailHi (rLo (35 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((35 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((35 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((35 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 35) - tailLo (rHi (35 + 1))
        ≤ (((cellHiZ 35 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 35)
          ≤ (((tailHiFix (table0RLo.getD 35 0).1
              (table0RLo.getD 35 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (35 + 1) 0).1
            (table0RHi.getD (35 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (35 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 35) : ℚ) : ℝ) - ((tailLo (rHi (35 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 35 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_36 :
    max 0 ((((table0CellLo.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((36 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 36 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 36 0 = cellLoZ 36 := rfl
  have hCH : table0CellHi.getD 36 0 = cellHiZ 36 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 36 : ℚ) : ℝ)
      ≤ Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 36 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (36 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (36 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((36 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 36) (rAHi := rHi 36)
    (rBLo := rLo (36 + 1)) (rBHi := rHi (36 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 36 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 36) - tailHi (rLo (36 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 36 0).1 (table0RHi.getD 36 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 36) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (36 + 1))
          ≤ (((tailHiFix (table0RLo.getD (36 + 1) 0).1
              (table0RLo.getD (36 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 36) : ℚ) : ℝ) - ((tailHi (rLo (36 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((36 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((36 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((36 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 36) - tailLo (rHi (36 + 1))
        ≤ (((cellHiZ 36 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 36)
          ≤ (((tailHiFix (table0RLo.getD 36 0).1
              (table0RLo.getD 36 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (36 + 1) 0).1
            (table0RHi.getD (36 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (36 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 36) : ℚ) : ℝ) - ((tailLo (rHi (36 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 36 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_37 :
    max 0 ((((table0CellLo.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((37 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 37 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 37 0 = cellLoZ 37 := rfl
  have hCH : table0CellHi.getD 37 0 = cellHiZ 37 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 37 : ℚ) : ℝ)
      ≤ Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 37 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (37 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (37 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((37 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 37) (rAHi := rHi 37)
    (rBLo := rLo (37 + 1)) (rBHi := rHi (37 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 37 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 37) - tailHi (rLo (37 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 37 0).1 (table0RHi.getD 37 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 37) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (37 + 1))
          ≤ (((tailHiFix (table0RLo.getD (37 + 1) 0).1
              (table0RLo.getD (37 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 37) : ℚ) : ℝ) - ((tailHi (rLo (37 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((37 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((37 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((37 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 37) - tailLo (rHi (37 + 1))
        ≤ (((cellHiZ 37 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 37)
          ≤ (((tailHiFix (table0RLo.getD 37 0).1
              (table0RLo.getD 37 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (37 + 1) 0).1
            (table0RHi.getD (37 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (37 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 37) : ℚ) : ℝ) - ((tailLo (rHi (37 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 37 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_38 :
    max 0 ((((table0CellLo.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((38 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 38 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 38 0 = cellLoZ 38 := rfl
  have hCH : table0CellHi.getD 38 0 = cellHiZ 38 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 38 : ℚ) : ℝ)
      ≤ Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 38 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (38 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (38 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((38 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 38) (rAHi := rHi 38)
    (rBLo := rLo (38 + 1)) (rBHi := rHi (38 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 38 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 38) - tailHi (rLo (38 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 38 0).1 (table0RHi.getD 38 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 38) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (38 + 1))
          ≤ (((tailHiFix (table0RLo.getD (38 + 1) 0).1
              (table0RLo.getD (38 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 38) : ℚ) : ℝ) - ((tailHi (rLo (38 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((38 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((38 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((38 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 38) - tailLo (rHi (38 + 1))
        ≤ (((cellHiZ 38 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 38)
          ≤ (((tailHiFix (table0RLo.getD 38 0).1
              (table0RLo.getD 38 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (38 + 1) 0).1
            (table0RHi.getD (38 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (38 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 38) : ℚ) : ℝ) - ((tailLo (rHi (38 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 38 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_39 :
    max 0 ((((table0CellLo.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((39 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 39 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 39 0 = cellLoZ 39 := rfl
  have hCH : table0CellHi.getD 39 0 = cellHiZ 39 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 39 : ℚ) : ℝ)
      ≤ Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 39 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (39 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (39 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((39 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 39) (rAHi := rHi 39)
    (rBLo := rLo (39 + 1)) (rBHi := rHi (39 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 39 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 39) - tailHi (rLo (39 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 39 0).1 (table0RHi.getD 39 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 39) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (39 + 1))
          ≤ (((tailHiFix (table0RLo.getD (39 + 1) 0).1
              (table0RLo.getD (39 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 39) : ℚ) : ℝ) - ((tailHi (rLo (39 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((39 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((39 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((39 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 39) - tailLo (rHi (39 + 1))
        ≤ (((cellHiZ 39 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 39)
          ≤ (((tailHiFix (table0RLo.getD 39 0).1
              (table0RLo.getD 39 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (39 + 1) 0).1
            (table0RHi.getD (39 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (39 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 39) : ℚ) : ℝ) - ((tailLo (rHi (39 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 39 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_40 :
    max 0 ((((table0CellLo.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((40 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 40 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 40 0 = cellLoZ 40 := rfl
  have hCH : table0CellHi.getD 40 0 = cellHiZ 40 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 40 : ℚ) : ℝ)
      ≤ Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 40 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (40 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (40 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((40 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 40) (rAHi := rHi 40)
    (rBLo := rLo (40 + 1)) (rBHi := rHi (40 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 40 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 40) - tailHi (rLo (40 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 40 0).1 (table0RHi.getD 40 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 40) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (40 + 1))
          ≤ (((tailHiFix (table0RLo.getD (40 + 1) 0).1
              (table0RLo.getD (40 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 40) : ℚ) : ℝ) - ((tailHi (rLo (40 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((40 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((40 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((40 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 40) - tailLo (rHi (40 + 1))
        ≤ (((cellHiZ 40 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 40)
          ≤ (((tailHiFix (table0RLo.getD 40 0).1
              (table0RLo.getD 40 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (40 + 1) 0).1
            (table0RHi.getD (40 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (40 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 40) : ℚ) : ℝ) - ((tailLo (rHi (40 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 40 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_41 :
    max 0 ((((table0CellLo.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((41 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 41 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 41 0 = cellLoZ 41 := rfl
  have hCH : table0CellHi.getD 41 0 = cellHiZ 41 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 41 : ℚ) : ℝ)
      ≤ Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 41 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (41 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (41 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((41 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 41) (rAHi := rHi 41)
    (rBLo := rLo (41 + 1)) (rBHi := rHi (41 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 41 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 41) - tailHi (rLo (41 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 41 0).1 (table0RHi.getD 41 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 41) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (41 + 1))
          ≤ (((tailHiFix (table0RLo.getD (41 + 1) 0).1
              (table0RLo.getD (41 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 41) : ℚ) : ℝ) - ((tailHi (rLo (41 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((41 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((41 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((41 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 41) - tailLo (rHi (41 + 1))
        ≤ (((cellHiZ 41 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 41)
          ≤ (((tailHiFix (table0RLo.getD 41 0).1
              (table0RLo.getD 41 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (41 + 1) 0).1
            (table0RHi.getD (41 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (41 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 41) : ℚ) : ℝ) - ((tailLo (rHi (41 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 41 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_42 :
    max 0 ((((table0CellLo.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((42 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 42 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 42 0 = cellLoZ 42 := rfl
  have hCH : table0CellHi.getD 42 0 = cellHiZ 42 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 42 : ℚ) : ℝ)
      ≤ Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 42 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (42 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (42 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((42 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 42) (rAHi := rHi 42)
    (rBLo := rLo (42 + 1)) (rBHi := rHi (42 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 42 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 42) - tailHi (rLo (42 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 42 0).1 (table0RHi.getD 42 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 42) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (42 + 1))
          ≤ (((tailHiFix (table0RLo.getD (42 + 1) 0).1
              (table0RLo.getD (42 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 42) : ℚ) : ℝ) - ((tailHi (rLo (42 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((42 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((42 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((42 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 42) - tailLo (rHi (42 + 1))
        ≤ (((cellHiZ 42 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 42)
          ≤ (((tailHiFix (table0RLo.getD 42 0).1
              (table0RLo.getD 42 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (42 + 1) 0).1
            (table0RHi.getD (42 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (42 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 42) : ℚ) : ℝ) - ((tailLo (rHi (42 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 42 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_43 :
    max 0 ((((table0CellLo.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((43 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 43 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 43 0 = cellLoZ 43 := rfl
  have hCH : table0CellHi.getD 43 0 = cellHiZ 43 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 43 : ℚ) : ℝ)
      ≤ Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 43 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (43 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (43 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((43 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 43) (rAHi := rHi 43)
    (rBLo := rLo (43 + 1)) (rBHi := rHi (43 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 43 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 43) - tailHi (rLo (43 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 43 0).1 (table0RHi.getD 43 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 43) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (43 + 1))
          ≤ (((tailHiFix (table0RLo.getD (43 + 1) 0).1
              (table0RLo.getD (43 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 43) : ℚ) : ℝ) - ((tailHi (rLo (43 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((43 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((43 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((43 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 43) - tailLo (rHi (43 + 1))
        ≤ (((cellHiZ 43 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 43)
          ≤ (((tailHiFix (table0RLo.getD 43 0).1
              (table0RLo.getD 43 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (43 + 1) 0).1
            (table0RHi.getD (43 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (43 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 43) : ℚ) : ℝ) - ((tailLo (rHi (43 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 43 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_44 :
    max 0 ((((table0CellLo.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((44 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 44 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 44 0 = cellLoZ 44 := rfl
  have hCH : table0CellHi.getD 44 0 = cellHiZ 44 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 44 : ℚ) : ℝ)
      ≤ Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 44 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (44 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (44 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((44 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 44) (rAHi := rHi 44)
    (rBLo := rLo (44 + 1)) (rBHi := rHi (44 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 44 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 44) - tailHi (rLo (44 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 44 0).1 (table0RHi.getD 44 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 44) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (44 + 1))
          ≤ (((tailHiFix (table0RLo.getD (44 + 1) 0).1
              (table0RLo.getD (44 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 44) : ℚ) : ℝ) - ((tailHi (rLo (44 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((44 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((44 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((44 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 44) - tailLo (rHi (44 + 1))
        ≤ (((cellHiZ 44 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 44)
          ≤ (((tailHiFix (table0RLo.getD 44 0).1
              (table0RLo.getD 44 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (44 + 1) 0).1
            (table0RHi.getD (44 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (44 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 44) : ℚ) : ℝ) - ((tailLo (rHi (44 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 44 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_45 :
    max 0 ((((table0CellLo.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((45 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 45 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 45 0 = cellLoZ 45 := rfl
  have hCH : table0CellHi.getD 45 0 = cellHiZ 45 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 45 : ℚ) : ℝ)
      ≤ Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 45 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (45 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (45 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((45 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 45) (rAHi := rHi 45)
    (rBLo := rLo (45 + 1)) (rBHi := rHi (45 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 45 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 45) - tailHi (rLo (45 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 45 0).1 (table0RHi.getD 45 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 45) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (45 + 1))
          ≤ (((tailHiFix (table0RLo.getD (45 + 1) 0).1
              (table0RLo.getD (45 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 45) : ℚ) : ℝ) - ((tailHi (rLo (45 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((45 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((45 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((45 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 45) - tailLo (rHi (45 + 1))
        ≤ (((cellHiZ 45 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 45)
          ≤ (((tailHiFix (table0RLo.getD 45 0).1
              (table0RLo.getD 45 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (45 + 1) 0).1
            (table0RHi.getD (45 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (45 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 45) : ℚ) : ℝ) - ((tailLo (rHi (45 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 45 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_46 :
    max 0 ((((table0CellLo.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((46 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 46 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 46 0 = cellLoZ 46 := rfl
  have hCH : table0CellHi.getD 46 0 = cellHiZ 46 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 46 : ℚ) : ℝ)
      ≤ Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 46 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (46 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (46 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((46 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 46) (rAHi := rHi 46)
    (rBLo := rLo (46 + 1)) (rBHi := rHi (46 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 46 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 46) - tailHi (rLo (46 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 46 0).1 (table0RHi.getD 46 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 46) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (46 + 1))
          ≤ (((tailHiFix (table0RLo.getD (46 + 1) 0).1
              (table0RLo.getD (46 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 46) : ℚ) : ℝ) - ((tailHi (rLo (46 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((46 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((46 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((46 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 46) - tailLo (rHi (46 + 1))
        ≤ (((cellHiZ 46 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 46)
          ≤ (((tailHiFix (table0RLo.getD 46 0).1
              (table0RLo.getD 46 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (46 + 1) 0).1
            (table0RHi.getD (46 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (46 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 46) : ℚ) : ℝ) - ((tailLo (rHi (46 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 46 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_47 :
    max 0 ((((table0CellLo.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((47 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 47 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 47 0 = cellLoZ 47 := rfl
  have hCH : table0CellHi.getD 47 0 = cellHiZ 47 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 47 : ℚ) : ℝ)
      ≤ Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 47 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (47 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (47 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((47 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 47) (rAHi := rHi 47)
    (rBLo := rLo (47 + 1)) (rBHi := rHi (47 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 47 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 47) - tailHi (rLo (47 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 47 0).1 (table0RHi.getD 47 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 47) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (47 + 1))
          ≤ (((tailHiFix (table0RLo.getD (47 + 1) 0).1
              (table0RLo.getD (47 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 47) : ℚ) : ℝ) - ((tailHi (rLo (47 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((47 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((47 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((47 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 47) - tailLo (rHi (47 + 1))
        ≤ (((cellHiZ 47 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 47)
          ≤ (((tailHiFix (table0RLo.getD 47 0).1
              (table0RLo.getD 47 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (47 + 1) 0).1
            (table0RHi.getD (47 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (47 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 47) : ℚ) : ℝ) - ((tailLo (rHi (47 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 47 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_48 :
    max 0 ((((table0CellLo.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((48 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 48 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 48 0 = cellLoZ 48 := rfl
  have hCH : table0CellHi.getD 48 0 = cellHiZ 48 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 48 : ℚ) : ℝ)
      ≤ Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 48 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (48 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (48 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((48 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 48) (rAHi := rHi 48)
    (rBLo := rLo (48 + 1)) (rBHi := rHi (48 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 48 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 48) - tailHi (rLo (48 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 48 0).1 (table0RHi.getD 48 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 48) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (48 + 1))
          ≤ (((tailHiFix (table0RLo.getD (48 + 1) 0).1
              (table0RLo.getD (48 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 48) : ℚ) : ℝ) - ((tailHi (rLo (48 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((48 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((48 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((48 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 48) - tailLo (rHi (48 + 1))
        ≤ (((cellHiZ 48 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 48)
          ≤ (((tailHiFix (table0RLo.getD 48 0).1
              (table0RLo.getD 48 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (48 + 1) 0).1
            (table0RHi.getD (48 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (48 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 48) : ℚ) : ℝ) - ((tailLo (rHi (48 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 48 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_49 :
    max 0 ((((table0CellLo.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((49 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 49 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 49 0 = cellLoZ 49 := rfl
  have hCH : table0CellHi.getD 49 0 = cellHiZ 49 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 49 : ℚ) : ℝ)
      ≤ Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 49 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (49 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (49 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((49 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 49) (rAHi := rHi 49)
    (rBLo := rLo (49 + 1)) (rBHi := rHi (49 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 49 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 49) - tailHi (rLo (49 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 49 0).1 (table0RHi.getD 49 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 49) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (49 + 1))
          ≤ (((tailHiFix (table0RLo.getD (49 + 1) 0).1
              (table0RLo.getD (49 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 49) : ℚ) : ℝ) - ((tailHi (rLo (49 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((49 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((49 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((49 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 49) - tailLo (rHi (49 + 1))
        ≤ (((cellHiZ 49 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 49)
          ≤ (((tailHiFix (table0RLo.getD 49 0).1
              (table0RLo.getD 49 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (49 + 1) 0).1
            (table0RHi.getD (49 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (49 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 49) : ℚ) : ℝ) - ((tailLo (rHi (49 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 49 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_50 :
    max 0 ((((table0CellLo.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((50 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 50 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 50 0 = cellLoZ 50 := rfl
  have hCH : table0CellHi.getD 50 0 = cellHiZ 50 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 50 : ℚ) : ℝ)
      ≤ Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 50 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (50 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (50 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((50 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 50) (rAHi := rHi 50)
    (rBLo := rLo (50 + 1)) (rBHi := rHi (50 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 50 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 50) - tailHi (rLo (50 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 50 0).1 (table0RHi.getD 50 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 50) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (50 + 1))
          ≤ (((tailHiFix (table0RLo.getD (50 + 1) 0).1
              (table0RLo.getD (50 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 50) : ℚ) : ℝ) - ((tailHi (rLo (50 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((50 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((50 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((50 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 50) - tailLo (rHi (50 + 1))
        ≤ (((cellHiZ 50 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 50)
          ≤ (((tailHiFix (table0RLo.getD 50 0).1
              (table0RLo.getD 50 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (50 + 1) 0).1
            (table0RHi.getD (50 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (50 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 50) : ℚ) : ℝ) - ((tailLo (rHi (50 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 50 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_51 :
    max 0 ((((table0CellLo.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((51 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 51 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 51 0 = cellLoZ 51 := rfl
  have hCH : table0CellHi.getD 51 0 = cellHiZ 51 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 51 : ℚ) : ℝ)
      ≤ Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 51 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (51 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (51 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((51 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 51) (rAHi := rHi 51)
    (rBLo := rLo (51 + 1)) (rBHi := rHi (51 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 51 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 51) - tailHi (rLo (51 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 51 0).1 (table0RHi.getD 51 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 51) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (51 + 1))
          ≤ (((tailHiFix (table0RLo.getD (51 + 1) 0).1
              (table0RLo.getD (51 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 51) : ℚ) : ℝ) - ((tailHi (rLo (51 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((51 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((51 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((51 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 51) - tailLo (rHi (51 + 1))
        ≤ (((cellHiZ 51 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 51)
          ≤ (((tailHiFix (table0RLo.getD 51 0).1
              (table0RLo.getD 51 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (51 + 1) 0).1
            (table0RHi.getD (51 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (51 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 51) : ℚ) : ℝ) - ((tailLo (rHi (51 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 51 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_52 :
    max 0 ((((table0CellLo.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((52 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 52 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 52 0 = cellLoZ 52 := rfl
  have hCH : table0CellHi.getD 52 0 = cellHiZ 52 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 52 : ℚ) : ℝ)
      ≤ Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 52 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (52 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (52 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((52 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 52) (rAHi := rHi 52)
    (rBLo := rLo (52 + 1)) (rBHi := rHi (52 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 52 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 52) - tailHi (rLo (52 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 52 0).1 (table0RHi.getD 52 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 52) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (52 + 1))
          ≤ (((tailHiFix (table0RLo.getD (52 + 1) 0).1
              (table0RLo.getD (52 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 52) : ℚ) : ℝ) - ((tailHi (rLo (52 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((52 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((52 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((52 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 52) - tailLo (rHi (52 + 1))
        ≤ (((cellHiZ 52 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 52)
          ≤ (((tailHiFix (table0RLo.getD 52 0).1
              (table0RLo.getD 52 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (52 + 1) 0).1
            (table0RHi.getD (52 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (52 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 52) : ℚ) : ℝ) - ((tailLo (rHi (52 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 52 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_53 :
    max 0 ((((table0CellLo.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((53 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 53 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 53 0 = cellLoZ 53 := rfl
  have hCH : table0CellHi.getD 53 0 = cellHiZ 53 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 53 : ℚ) : ℝ)
      ≤ Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 53 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (53 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (53 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((53 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 53) (rAHi := rHi 53)
    (rBLo := rLo (53 + 1)) (rBHi := rHi (53 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 53 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 53) - tailHi (rLo (53 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 53 0).1 (table0RHi.getD 53 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 53) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (53 + 1))
          ≤ (((tailHiFix (table0RLo.getD (53 + 1) 0).1
              (table0RLo.getD (53 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 53) : ℚ) : ℝ) - ((tailHi (rLo (53 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((53 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((53 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((53 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 53) - tailLo (rHi (53 + 1))
        ≤ (((cellHiZ 53 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 53)
          ≤ (((tailHiFix (table0RLo.getD 53 0).1
              (table0RLo.getD 53 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (53 + 1) 0).1
            (table0RHi.getD (53 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (53 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 53) : ℚ) : ℝ) - ((tailLo (rHi (53 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 53 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_54 :
    max 0 ((((table0CellLo.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((54 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 54 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 54 0 = cellLoZ 54 := rfl
  have hCH : table0CellHi.getD 54 0 = cellHiZ 54 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 54 : ℚ) : ℝ)
      ≤ Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 54 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (54 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (54 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((54 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 54) (rAHi := rHi 54)
    (rBLo := rLo (54 + 1)) (rBHi := rHi (54 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 54 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 54) - tailHi (rLo (54 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 54 0).1 (table0RHi.getD 54 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 54) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (54 + 1))
          ≤ (((tailHiFix (table0RLo.getD (54 + 1) 0).1
              (table0RLo.getD (54 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 54) : ℚ) : ℝ) - ((tailHi (rLo (54 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((54 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((54 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((54 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 54) - tailLo (rHi (54 + 1))
        ≤ (((cellHiZ 54 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 54)
          ≤ (((tailHiFix (table0RLo.getD 54 0).1
              (table0RLo.getD 54 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (54 + 1) 0).1
            (table0RHi.getD (54 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (54 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 54) : ℚ) : ℝ) - ((tailLo (rHi (54 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 54 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_55 :
    max 0 ((((table0CellLo.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((55 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 55 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 55 0 = cellLoZ 55 := rfl
  have hCH : table0CellHi.getD 55 0 = cellHiZ 55 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 55 : ℚ) : ℝ)
      ≤ Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 55 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (55 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (55 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((55 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 55) (rAHi := rHi 55)
    (rBLo := rLo (55 + 1)) (rBHi := rHi (55 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 55 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 55) - tailHi (rLo (55 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 55 0).1 (table0RHi.getD 55 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 55) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (55 + 1))
          ≤ (((tailHiFix (table0RLo.getD (55 + 1) 0).1
              (table0RLo.getD (55 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 55) : ℚ) : ℝ) - ((tailHi (rLo (55 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((55 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((55 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((55 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 55) - tailLo (rHi (55 + 1))
        ≤ (((cellHiZ 55 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 55)
          ≤ (((tailHiFix (table0RLo.getD 55 0).1
              (table0RLo.getD 55 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (55 + 1) 0).1
            (table0RHi.getD (55 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (55 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 55) : ℚ) : ℝ) - ((tailLo (rHi (55 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 55 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_56 :
    max 0 ((((table0CellLo.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((56 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 56 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 56 0 = cellLoZ 56 := rfl
  have hCH : table0CellHi.getD 56 0 = cellHiZ 56 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 56 : ℚ) : ℝ)
      ≤ Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 56 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (56 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (56 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((56 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 56) (rAHi := rHi 56)
    (rBLo := rLo (56 + 1)) (rBHi := rHi (56 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 56 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 56) - tailHi (rLo (56 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 56 0).1 (table0RHi.getD 56 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 56) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (56 + 1))
          ≤ (((tailHiFix (table0RLo.getD (56 + 1) 0).1
              (table0RLo.getD (56 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 56) : ℚ) : ℝ) - ((tailHi (rLo (56 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((56 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((56 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((56 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 56) - tailLo (rHi (56 + 1))
        ≤ (((cellHiZ 56 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 56)
          ≤ (((tailHiFix (table0RLo.getD 56 0).1
              (table0RLo.getD 56 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (56 + 1) 0).1
            (table0RHi.getD (56 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (56 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 56) : ℚ) : ℝ) - ((tailLo (rHi (56 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 56 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_57 :
    max 0 ((((table0CellLo.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((57 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 57 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 57 0 = cellLoZ 57 := rfl
  have hCH : table0CellHi.getD 57 0 = cellHiZ 57 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 57 : ℚ) : ℝ)
      ≤ Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 57 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (57 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (57 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((57 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 57) (rAHi := rHi 57)
    (rBLo := rLo (57 + 1)) (rBHi := rHi (57 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 57 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 57) - tailHi (rLo (57 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 57 0).1 (table0RHi.getD 57 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 57) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (57 + 1))
          ≤ (((tailHiFix (table0RLo.getD (57 + 1) 0).1
              (table0RLo.getD (57 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 57) : ℚ) : ℝ) - ((tailHi (rLo (57 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((57 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((57 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((57 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 57) - tailLo (rHi (57 + 1))
        ≤ (((cellHiZ 57 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 57)
          ≤ (((tailHiFix (table0RLo.getD 57 0).1
              (table0RLo.getD 57 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (57 + 1) 0).1
            (table0RHi.getD (57 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (57 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 57) : ℚ) : ℝ) - ((tailLo (rHi (57 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 57 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_58 :
    max 0 ((((table0CellLo.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((58 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 58 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 58 0 = cellLoZ 58 := rfl
  have hCH : table0CellHi.getD 58 0 = cellHiZ 58 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 58 : ℚ) : ℝ)
      ≤ Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 58 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (58 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (58 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((58 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 58) (rAHi := rHi 58)
    (rBLo := rLo (58 + 1)) (rBHi := rHi (58 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 58 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 58) - tailHi (rLo (58 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 58 0).1 (table0RHi.getD 58 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 58) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (58 + 1))
          ≤ (((tailHiFix (table0RLo.getD (58 + 1) 0).1
              (table0RLo.getD (58 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 58) : ℚ) : ℝ) - ((tailHi (rLo (58 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((58 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((58 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((58 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 58) - tailLo (rHi (58 + 1))
        ≤ (((cellHiZ 58 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 58)
          ≤ (((tailHiFix (table0RLo.getD 58 0).1
              (table0RLo.getD 58 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (58 + 1) 0).1
            (table0RHi.getD (58 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (58 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 58) : ℚ) : ℝ) - ((tailLo (rHi (58 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 58 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_59 :
    max 0 ((((table0CellLo.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((59 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 59 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 59 0 = cellLoZ 59 := rfl
  have hCH : table0CellHi.getD 59 0 = cellHiZ 59 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 59 : ℚ) : ℝ)
      ≤ Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 59 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (59 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (59 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((59 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 59) (rAHi := rHi 59)
    (rBLo := rLo (59 + 1)) (rBHi := rHi (59 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 59 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 59) - tailHi (rLo (59 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 59 0).1 (table0RHi.getD 59 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 59) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (59 + 1))
          ≤ (((tailHiFix (table0RLo.getD (59 + 1) 0).1
              (table0RLo.getD (59 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 59) : ℚ) : ℝ) - ((tailHi (rLo (59 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((59 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((59 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((59 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 59) - tailLo (rHi (59 + 1))
        ≤ (((cellHiZ 59 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 59)
          ≤ (((tailHiFix (table0RLo.getD 59 0).1
              (table0RLo.getD 59 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (59 + 1) 0).1
            (table0RHi.getD (59 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (59 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 59) : ℚ) : ℝ) - ((tailLo (rHi (59 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 59 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_60 :
    max 0 ((((table0CellLo.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((60 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 60 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 60 0 = cellLoZ 60 := rfl
  have hCH : table0CellHi.getD 60 0 = cellHiZ 60 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 60 : ℚ) : ℝ)
      ≤ Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 60 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (60 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (60 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((60 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 60) (rAHi := rHi 60)
    (rBLo := rLo (60 + 1)) (rBHi := rHi (60 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 60 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 60) - tailHi (rLo (60 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 60 0).1 (table0RHi.getD 60 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 60) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (60 + 1))
          ≤ (((tailHiFix (table0RLo.getD (60 + 1) 0).1
              (table0RLo.getD (60 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 60) : ℚ) : ℝ) - ((tailHi (rLo (60 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((60 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((60 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((60 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 60) - tailLo (rHi (60 + 1))
        ≤ (((cellHiZ 60 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 60)
          ≤ (((tailHiFix (table0RLo.getD 60 0).1
              (table0RLo.getD 60 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (60 + 1) 0).1
            (table0RHi.getD (60 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (60 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 60) : ℚ) : ℝ) - ((tailLo (rHi (60 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 60 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_61 :
    max 0 ((((table0CellLo.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((61 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 61 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 61 0 = cellLoZ 61 := rfl
  have hCH : table0CellHi.getD 61 0 = cellHiZ 61 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 61 : ℚ) : ℝ)
      ≤ Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 61 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (61 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (61 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((61 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 61) (rAHi := rHi 61)
    (rBLo := rLo (61 + 1)) (rBHi := rHi (61 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 61 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 61) - tailHi (rLo (61 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 61 0).1 (table0RHi.getD 61 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 61) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (61 + 1))
          ≤ (((tailHiFix (table0RLo.getD (61 + 1) 0).1
              (table0RLo.getD (61 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 61) : ℚ) : ℝ) - ((tailHi (rLo (61 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((61 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((61 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((61 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 61) - tailLo (rHi (61 + 1))
        ≤ (((cellHiZ 61 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 61)
          ≤ (((tailHiFix (table0RLo.getD 61 0).1
              (table0RLo.getD 61 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (61 + 1) 0).1
            (table0RHi.getD (61 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (61 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 61) : ℚ) : ℝ) - ((tailLo (rHi (61 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 61 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_62 :
    max 0 ((((table0CellLo.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((62 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 62 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 62 0 = cellLoZ 62 := rfl
  have hCH : table0CellHi.getD 62 0 = cellHiZ 62 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 62 : ℚ) : ℝ)
      ≤ Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 62 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (62 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (62 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((62 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 62) (rAHi := rHi 62)
    (rBLo := rLo (62 + 1)) (rBHi := rHi (62 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 62 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 62) - tailHi (rLo (62 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 62 0).1 (table0RHi.getD 62 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 62) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (62 + 1))
          ≤ (((tailHiFix (table0RLo.getD (62 + 1) 0).1
              (table0RLo.getD (62 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 62) : ℚ) : ℝ) - ((tailHi (rLo (62 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((62 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((62 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((62 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 62) - tailLo (rHi (62 + 1))
        ≤ (((cellHiZ 62 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 62)
          ≤ (((tailHiFix (table0RLo.getD 62 0).1
              (table0RLo.getD 62 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (62 + 1) 0).1
            (table0RHi.getD (62 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (62 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 62) : ℚ) : ℝ) - ((tailLo (rHi (62 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 62 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith

/-- **Term 0, cell `k`**: the mass of `{z | θ₀ z² ∈ [k·3/4, (k+1)·3/4)}` is
bracketed by the table cell sums `table0CellLo[k]` / `table0CellHi[k]`. -/
theorem d2_cdf_cell0_63 :
    max 0 ((((table0CellLo.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
      ∧ (gaussianReal 0 1).real {z : ℝ |
            d2_theta0 * z^2 ∈ Set.Ico (((63 : ℚ) * (3/4) : ℚ) : ℝ)
              ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)}
        ≤ ((((table0CellHi.getD 63 0 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hCL : table0CellLo.getD 63 0 = cellLoZ 63 := rfl
  have hCH : table0CellHi.getD 63 0 = cellHiZ 63 := rfl
  rw [hCL, hCH]
  rw [gaussTailAbs_cell (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
        (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
        (by norm_num) (by norm_num) d2_theta0_pos]
  have hALo : ((rLo 63 : ℚ) : ℝ)
      ≤ Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hAHi : Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi 63 : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  have hBLo : ((rLo (63 + 1) : ℚ) : ℝ)
      ≤ Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0) := by
    refine sqrt_bracket_lower (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (115/10199 : ℝ)) (by norm_num) d2_theta0_pos
      d2_theta0_le ?_ ?_
    · norm_num [rLo, table0RLo, List.getD]
    · unfold rLo
      norm_num [table0RLo, List.getD]
  have hBHi : Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)
      ≤ ((rHi (63 + 1) : ℚ) : ℝ) := by
    refine sqrt_bracket_upper (a := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ))
      (θ := d2_theta0) (w := (16/1419 : ℝ)) (by norm_num) (by norm_num)
      d2_theta0_ge ?_ ?_
    · norm_num [rHi, table0RHi, List.getD]
    · unfold rHi
      norm_num [table0RHi, List.getD]
  obtain ⟨hlo, hhi⟩ := gaussCell_bounds
    (a := (((63 : ℚ) * (3/4) : ℚ) : ℝ))
    (b := ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ)) (θ := d2_theta0)
    (by norm_num) (by norm_num) d2_theta0_pos
    (rALo := rLo 63) (rAHi := rHi 63)
    (rBLo := rLo (63 + 1)) (rBHi := rHi (63 + 1))
    hALo hAHi hBLo hBHi
    (by norm_num [rLo, table0RLo, List.getD])
    (by norm_num [rLo, table0RLo, List.getD])
  constructor
  · have hQ : (((cellLoZ 63 : ℤ) : ℚ) / (fixD : ℚ))
        ≤ tailLo (rHi 63) - tailHi (rLo (63 + 1)) := by
      have h1 : (((tailLoFix (table0RHi.getD 63 0).1 (table0RHi.getD 63 0).2).lo : ℚ)
            / (fixD : ℚ)) ≤ tailLo (rHi 63) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      have h2 : tailHi (rLo (63 + 1))
          ≤ (((tailHiFix (table0RLo.getD (63 + 1) 0).1
              (table0RLo.getD (63 + 1) 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      rw [cellLoZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((((cellLoZ 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
        ≤ ((tailLo (rHi 63) : ℚ) : ℝ) - ((tailHi (rLo (63 + 1)) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    have hm0 : (0:ℝ)
        ≤ gaussTailAbs (Real.sqrt ((((63 : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0))
          - gaussTailAbs (Real.sqrt (((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) / d2_theta0)) := by
      have hab' : (((63 : ℚ) * (3/4) : ℚ) : ℝ)
          ≤ ((((63 + 1 : ℕ) : ℚ) * (3/4) : ℚ) : ℝ) := by norm_num
      have hanti := gaussTailAbs_anti
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hab' d2_theta0_pos.le))
      linarith
    exact max_le_iff.mpr ⟨hm0, by linarith⟩
  · have hQ : tailHi (rLo 63) - tailLo (rHi (63 + 1))
        ≤ (((cellHiZ 63 : ℤ) : ℚ) / (fixD : ℚ)) := by
      have h1 : tailHi (rLo 63)
          ≤ (((tailHiFix (table0RLo.getD 63 0).1
              (table0RLo.getD 63 0).2).hi : ℚ) / (fixD : ℚ)) :=
        tailHi_le_tailHiFixQ _ _ (by decide) (by decide)
      have h2 : (((tailLoFix (table0RHi.getD (63 + 1) 0).1
            (table0RHi.getD (63 + 1) 0).2).lo : ℚ) / (fixD : ℚ))
          ≤ tailLo (rHi (63 + 1)) :=
        tailLo_le_tailLoFix _ _ (by decide) (by decide)
      rw [cellHiZ]
      push_cast
      rw [sub_div]
      linarith
    have hQR : ((tailHi (rLo 63) : ℚ) : ℝ) - ((tailLo (rHi (63 + 1)) : ℚ) : ℝ)
        ≤ ((((cellHiZ 63 : ℤ) : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hQ
    linarith


/-! ## §5 Exact aggregate sums -/

/-- Exact sum of the upper cell bounds: `D + 42445182613764164076329793`. -/
theorem table0_cellHi_sum_eq :
    table0CellHi.sum = 10000000000000042445182613764164076329793 := by decide

/-- Exact sum of the raw lower cell bounds: `D - 42445182617764164076329794`. -/
theorem table0_cellLo_sum_eq :
    table0CellLo.sum = 9999999999999957554817382235835923670206 := by decide

/-- Exact sum of the clamped lower cell bounds: raw sum plus `61` (the 61
negative entries `-1` become `0`). -/
theorem table0_cellLo_clamped_sum_eq :
    (table0CellLo.map (fun x => max 0 x)).sum
      = 9999999999999957554817382235835923670267 := by decide

end SteinGate
