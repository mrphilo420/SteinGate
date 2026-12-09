/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# D2-CDFCERT: the twelve-term certificate from the certified CDF cell bounds

Ledger item 12.21c, the certificate rewire.  Replaces the crude
rectangle-rule cell bounds of `D2CellMassAnalytic` by the certified Gaussian
CDF cell bounds of `GaussianTailCell` / `GaussianTailCell1..11`.

For each term `j` and cell `m < 64` the surrogate is exactly the table cell
value at scale `fixD = 10^40`:

```
d2_cdfHiFun j m = table(j)CellHi[m] / fixD
d2_cdfLoFun j m = max 0 (table(j)CellLo[m] / fixD)
```

with `1` / `0` off the 64-cell grid.  The integer numerator arrays
`termsHi`/`termsLo` are the ceiling/floor at scale `d2_D`; because the
surrogates are already at that scale they reduce to `max 0` of the table
integers (no big-number `norm_num` in `wf`).

## Roadmap

- ✔ `d2_cdfHiFun`, `d2_cdfLoFun` — the twelve surrogates.
- ✔ `d2_cdfTermsHiHi/j`, `d2_cdfTermsHiLo/j`, `d2_cdfTermsLoHi/j`,
  `d2_cdfTermsLoLo/j` — the integer arrays.
- ✔ `d2_cdfCertHiAt`, `d2_cdfCertLoAt` — the two certificates at a free `k`.
- ✔ `d2_cdfCertHiAt_wf`, `d2_cdfCertLoAt_wf` — well-formedness.
-/

import SteinGate.Numerics.D2CDFTable0
import SteinGate.Numerics.D2CDFTable1
import SteinGate.Numerics.D2CDFTable2
import SteinGate.Numerics.D2CDFTable3
import SteinGate.Numerics.D2CDFTable4
import SteinGate.Numerics.D2CDFTable5
import SteinGate.Numerics.D2CDFTable6
import SteinGate.Numerics.D2CDFTable7
import SteinGate.Numerics.D2CDFTable8
import SteinGate.Numerics.D2CDFTable9
import SteinGate.Numerics.D2CDFTable10
import SteinGate.Numerics.D2CDFTable11
import SteinGate.Numerics.D2CellMassCertificate12

open Matrix Polynomial MeasureTheory ProbabilityTheory Finset
open scoped NNReal
open SteinGate

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace SteinGate

/-! ## §1 The surrogates -/

/-- The certified upper surrogate of term `j` at cell `m`: the table cell
value at scale `fixD`, and `1` off the 64-cell grid. -/
def d2_cdfHiFun (j : Fin 12) (m : ℕ) : ℚ :=
  match j.val with
  | 0 => if m < 64 then ((table0CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) else 1
  | 1 => if m < 64 then ((table1CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) else 1
  | 2 => if m < 64 then ((table2CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) else 1
  | 3 => if m < 64 then ((table3CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) else 1
  | 4 => if m < 64 then ((table4CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) else 1
  | 5 => if m < 64 then ((table5CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) else 1
  | 6 => if m < 64 then ((table6CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) else 1
  | 7 => if m < 64 then ((table7CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) else 1
  | 8 => if m < 64 then ((table8CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) else 1
  | 9 => if m < 64 then ((table9CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) else 1
  | 10 => if m < 64 then ((table10CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) else 1
  | 11 => if m < 64 then ((table11CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) else 1
  | _ => 1

/-- The certified lower surrogate of term `j` at cell `m`: `max 0` of the
table cell value at scale `fixD`, and `0` off the 64-cell grid. -/
def d2_cdfLoFun (j : Fin 12) (m : ℕ) : ℚ :=
  match j.val with
  | 0 => if m < 64 then max 0 (((table0CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) else 0
  | 1 => if m < 64 then max 0 (((table1CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) else 0
  | 2 => if m < 64 then max 0 (((table2CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) else 0
  | 3 => if m < 64 then max 0 (((table3CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) else 0
  | 4 => if m < 64 then max 0 (((table4CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) else 0
  | 5 => if m < 64 then max 0 (((table5CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) else 0
  | 6 => if m < 64 then max 0 (((table6CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) else 0
  | 7 => if m < 64 then max 0 (((table7CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) else 0
  | 8 => if m < 64 then max 0 (((table8CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) else 0
  | 9 => if m < 64 then max 0 (((table9CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) else 0
  | 10 => if m < 64 then max 0 (((table10CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) else 0
  | 11 => if m < 64 then max 0 (((table11CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) else 0
  | _ => 0

/-! ## §2 Grid reductions of the surrogates -/


theorem d2_cdfHiFun0_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfHiFun 0 m = ((table0CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfHiFun0_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfHiFun 0 m = 1 := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfLoFun0_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfLoFun 0 m = max 0 (((table0CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfLoFun0_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfLoFun 0 m = 0 := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfHiFun1_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfHiFun 1 m = ((table1CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfHiFun1_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfHiFun 1 m = 1 := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfLoFun1_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfLoFun 1 m = max 0 (((table1CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfLoFun1_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfLoFun 1 m = 0 := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfHiFun2_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfHiFun 2 m = ((table2CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfHiFun2_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfHiFun 2 m = 1 := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfLoFun2_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfLoFun 2 m = max 0 (((table2CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfLoFun2_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfLoFun 2 m = 0 := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfHiFun3_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfHiFun 3 m = ((table3CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfHiFun3_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfHiFun 3 m = 1 := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfLoFun3_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfLoFun 3 m = max 0 (((table3CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfLoFun3_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfLoFun 3 m = 0 := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfHiFun4_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfHiFun 4 m = ((table4CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfHiFun4_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfHiFun 4 m = 1 := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfLoFun4_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfLoFun 4 m = max 0 (((table4CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfLoFun4_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfLoFun 4 m = 0 := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfHiFun5_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfHiFun 5 m = ((table5CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfHiFun5_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfHiFun 5 m = 1 := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfLoFun5_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfLoFun 5 m = max 0 (((table5CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfLoFun5_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfLoFun 5 m = 0 := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfHiFun6_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfHiFun 6 m = ((table6CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfHiFun6_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfHiFun 6 m = 1 := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfLoFun6_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfLoFun 6 m = max 0 (((table6CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfLoFun6_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfLoFun 6 m = 0 := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfHiFun7_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfHiFun 7 m = ((table7CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfHiFun7_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfHiFun 7 m = 1 := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfLoFun7_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfLoFun 7 m = max 0 (((table7CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfLoFun7_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfLoFun 7 m = 0 := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfHiFun8_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfHiFun 8 m = ((table8CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfHiFun8_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfHiFun 8 m = 1 := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfLoFun8_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfLoFun 8 m = max 0 (((table8CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfLoFun8_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfLoFun 8 m = 0 := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfHiFun9_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfHiFun 9 m = ((table9CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfHiFun9_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfHiFun 9 m = 1 := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfLoFun9_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfLoFun 9 m = max 0 (((table9CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfLoFun9_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfLoFun 9 m = 0 := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfHiFun10_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfHiFun 10 m = ((table10CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfHiFun10_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfHiFun 10 m = 1 := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfLoFun10_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfLoFun 10 m = max 0 (((table10CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfLoFun10_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfLoFun 10 m = 0 := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfHiFun11_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfHiFun 11 m = ((table11CellHi.getD m 0 : ℤ) : ℚ) / (fixD : ℚ) := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfHiFun11_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfHiFun 11 m = 1 := by
  simp [d2_cdfHiFun, hm]

theorem d2_cdfLoFun11_of_lt (m : ℕ) (hm : m < 64) :
    d2_cdfLoFun 11 m = max 0 (((table11CellLo.getD m 0 : ℤ) : ℚ) / (fixD : ℚ)) := by
  simp [d2_cdfLoFun, hm]

theorem d2_cdfLoFun11_of_ge (m : ℕ) (hm : ¬ m < 64) : d2_cdfLoFun 11 m = 0 := by
  simp [d2_cdfLoFun, hm]


/-! ## §3 Nonnegativity -/


theorem table0_CellHi_nonneg (m : ℕ) : 0 ≤ table0CellHi.getD m 0 := by
  have hall : table0CellHi.all (fun x => decide (0 ≤ x)) = true := by decide
  by_cases hm : m < table0CellHi.length
  · have hmem : table0CellHi.getD m 0 ∈ table0CellHi := by
      rw [List.getD_eq_getElem _ _ hm]
      exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hmem)
  · rw [List.getD_eq_default _ _ (by omega)]

theorem table1_CellHi_nonneg (m : ℕ) : 0 ≤ table1CellHi.getD m 0 := by
  have hall : table1CellHi.all (fun x => decide (0 ≤ x)) = true := by decide
  by_cases hm : m < table1CellHi.length
  · have hmem : table1CellHi.getD m 0 ∈ table1CellHi := by
      rw [List.getD_eq_getElem _ _ hm]
      exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hmem)
  · rw [List.getD_eq_default _ _ (by omega)]

theorem table2_CellHi_nonneg (m : ℕ) : 0 ≤ table2CellHi.getD m 0 := by
  have hall : table2CellHi.all (fun x => decide (0 ≤ x)) = true := by decide
  by_cases hm : m < table2CellHi.length
  · have hmem : table2CellHi.getD m 0 ∈ table2CellHi := by
      rw [List.getD_eq_getElem _ _ hm]
      exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hmem)
  · rw [List.getD_eq_default _ _ (by omega)]

theorem table3_CellHi_nonneg (m : ℕ) : 0 ≤ table3CellHi.getD m 0 := by
  have hall : table3CellHi.all (fun x => decide (0 ≤ x)) = true := by decide
  by_cases hm : m < table3CellHi.length
  · have hmem : table3CellHi.getD m 0 ∈ table3CellHi := by
      rw [List.getD_eq_getElem _ _ hm]
      exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hmem)
  · rw [List.getD_eq_default _ _ (by omega)]

theorem table4_CellHi_nonneg (m : ℕ) : 0 ≤ table4CellHi.getD m 0 := by
  have hall : table4CellHi.all (fun x => decide (0 ≤ x)) = true := by decide
  by_cases hm : m < table4CellHi.length
  · have hmem : table4CellHi.getD m 0 ∈ table4CellHi := by
      rw [List.getD_eq_getElem _ _ hm]
      exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hmem)
  · rw [List.getD_eq_default _ _ (by omega)]

theorem table5_CellHi_nonneg (m : ℕ) : 0 ≤ table5CellHi.getD m 0 := by
  have hall : table5CellHi.all (fun x => decide (0 ≤ x)) = true := by decide
  by_cases hm : m < table5CellHi.length
  · have hmem : table5CellHi.getD m 0 ∈ table5CellHi := by
      rw [List.getD_eq_getElem _ _ hm]
      exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hmem)
  · rw [List.getD_eq_default _ _ (by omega)]

theorem table6_CellHi_nonneg (m : ℕ) : 0 ≤ table6CellHi.getD m 0 := by
  have hall : table6CellHi.all (fun x => decide (0 ≤ x)) = true := by decide
  by_cases hm : m < table6CellHi.length
  · have hmem : table6CellHi.getD m 0 ∈ table6CellHi := by
      rw [List.getD_eq_getElem _ _ hm]
      exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hmem)
  · rw [List.getD_eq_default _ _ (by omega)]

theorem table7_CellHi_nonneg (m : ℕ) : 0 ≤ table7CellHi.getD m 0 := by
  have hall : table7CellHi.all (fun x => decide (0 ≤ x)) = true := by decide
  by_cases hm : m < table7CellHi.length
  · have hmem : table7CellHi.getD m 0 ∈ table7CellHi := by
      rw [List.getD_eq_getElem _ _ hm]
      exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hmem)
  · rw [List.getD_eq_default _ _ (by omega)]

theorem table8_CellHi_nonneg (m : ℕ) : 0 ≤ table8CellHi.getD m 0 := by
  have hall : table8CellHi.all (fun x => decide (0 ≤ x)) = true := by decide
  by_cases hm : m < table8CellHi.length
  · have hmem : table8CellHi.getD m 0 ∈ table8CellHi := by
      rw [List.getD_eq_getElem _ _ hm]
      exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hmem)
  · rw [List.getD_eq_default _ _ (by omega)]

theorem table9_CellHi_nonneg (m : ℕ) : 0 ≤ table9CellHi.getD m 0 := by
  have hall : table9CellHi.all (fun x => decide (0 ≤ x)) = true := by decide
  by_cases hm : m < table9CellHi.length
  · have hmem : table9CellHi.getD m 0 ∈ table9CellHi := by
      rw [List.getD_eq_getElem _ _ hm]
      exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hmem)
  · rw [List.getD_eq_default _ _ (by omega)]

theorem table10_CellHi_nonneg (m : ℕ) : 0 ≤ table10CellHi.getD m 0 := by
  have hall : table10CellHi.all (fun x => decide (0 ≤ x)) = true := by decide
  by_cases hm : m < table10CellHi.length
  · have hmem : table10CellHi.getD m 0 ∈ table10CellHi := by
      rw [List.getD_eq_getElem _ _ hm]
      exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hmem)
  · rw [List.getD_eq_default _ _ (by omega)]

theorem table11_CellHi_nonneg (m : ℕ) : 0 ≤ table11CellHi.getD m 0 := by
  have hall : table11CellHi.all (fun x => decide (0 ≤ x)) = true := by decide
  by_cases hm : m < table11CellHi.length
  · have hmem : table11CellHi.getD m 0 ∈ table11CellHi := by
      rw [List.getD_eq_getElem _ _ hm]
      exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hmem)
  · rw [List.getD_eq_default _ _ (by omega)]



theorem d2_cdfHiFun0_nonneg (m : ℕ) : 0 ≤ d2_cdfHiFun 0 m := by
  by_cases hm : m < 64
  · rw [d2_cdfHiFun0_of_lt m hm]
    exact div_nonneg (by exact_mod_cast table0_CellHi_nonneg m) (by exact_mod_cast fixD_pos.le)
  · rw [d2_cdfHiFun0_of_ge m hm]
    norm_num

theorem d2_cdfLoFun0_nonneg (m : ℕ) : 0 ≤ d2_cdfLoFun 0 m := by
  by_cases hm : m < 64
  · rw [d2_cdfLoFun0_of_lt m hm]
    exact le_max_left _ _
  · rw [d2_cdfLoFun0_of_ge m hm]

theorem d2_cdfHiFun1_nonneg (m : ℕ) : 0 ≤ d2_cdfHiFun 1 m := by
  by_cases hm : m < 64
  · rw [d2_cdfHiFun1_of_lt m hm]
    exact div_nonneg (by exact_mod_cast table1_CellHi_nonneg m) (by exact_mod_cast fixD_pos.le)
  · rw [d2_cdfHiFun1_of_ge m hm]
    norm_num

theorem d2_cdfLoFun1_nonneg (m : ℕ) : 0 ≤ d2_cdfLoFun 1 m := by
  by_cases hm : m < 64
  · rw [d2_cdfLoFun1_of_lt m hm]
    exact le_max_left _ _
  · rw [d2_cdfLoFun1_of_ge m hm]

theorem d2_cdfHiFun2_nonneg (m : ℕ) : 0 ≤ d2_cdfHiFun 2 m := by
  by_cases hm : m < 64
  · rw [d2_cdfHiFun2_of_lt m hm]
    exact div_nonneg (by exact_mod_cast table2_CellHi_nonneg m) (by exact_mod_cast fixD_pos.le)
  · rw [d2_cdfHiFun2_of_ge m hm]
    norm_num

theorem d2_cdfLoFun2_nonneg (m : ℕ) : 0 ≤ d2_cdfLoFun 2 m := by
  by_cases hm : m < 64
  · rw [d2_cdfLoFun2_of_lt m hm]
    exact le_max_left _ _
  · rw [d2_cdfLoFun2_of_ge m hm]

theorem d2_cdfHiFun3_nonneg (m : ℕ) : 0 ≤ d2_cdfHiFun 3 m := by
  by_cases hm : m < 64
  · rw [d2_cdfHiFun3_of_lt m hm]
    exact div_nonneg (by exact_mod_cast table3_CellHi_nonneg m) (by exact_mod_cast fixD_pos.le)
  · rw [d2_cdfHiFun3_of_ge m hm]
    norm_num

theorem d2_cdfLoFun3_nonneg (m : ℕ) : 0 ≤ d2_cdfLoFun 3 m := by
  by_cases hm : m < 64
  · rw [d2_cdfLoFun3_of_lt m hm]
    exact le_max_left _ _
  · rw [d2_cdfLoFun3_of_ge m hm]

theorem d2_cdfHiFun4_nonneg (m : ℕ) : 0 ≤ d2_cdfHiFun 4 m := by
  by_cases hm : m < 64
  · rw [d2_cdfHiFun4_of_lt m hm]
    exact div_nonneg (by exact_mod_cast table4_CellHi_nonneg m) (by exact_mod_cast fixD_pos.le)
  · rw [d2_cdfHiFun4_of_ge m hm]
    norm_num

theorem d2_cdfLoFun4_nonneg (m : ℕ) : 0 ≤ d2_cdfLoFun 4 m := by
  by_cases hm : m < 64
  · rw [d2_cdfLoFun4_of_lt m hm]
    exact le_max_left _ _
  · rw [d2_cdfLoFun4_of_ge m hm]

theorem d2_cdfHiFun5_nonneg (m : ℕ) : 0 ≤ d2_cdfHiFun 5 m := by
  by_cases hm : m < 64
  · rw [d2_cdfHiFun5_of_lt m hm]
    exact div_nonneg (by exact_mod_cast table5_CellHi_nonneg m) (by exact_mod_cast fixD_pos.le)
  · rw [d2_cdfHiFun5_of_ge m hm]
    norm_num

theorem d2_cdfLoFun5_nonneg (m : ℕ) : 0 ≤ d2_cdfLoFun 5 m := by
  by_cases hm : m < 64
  · rw [d2_cdfLoFun5_of_lt m hm]
    exact le_max_left _ _
  · rw [d2_cdfLoFun5_of_ge m hm]

theorem d2_cdfHiFun6_nonneg (m : ℕ) : 0 ≤ d2_cdfHiFun 6 m := by
  by_cases hm : m < 64
  · rw [d2_cdfHiFun6_of_lt m hm]
    exact div_nonneg (by exact_mod_cast table6_CellHi_nonneg m) (by exact_mod_cast fixD_pos.le)
  · rw [d2_cdfHiFun6_of_ge m hm]
    norm_num

theorem d2_cdfLoFun6_nonneg (m : ℕ) : 0 ≤ d2_cdfLoFun 6 m := by
  by_cases hm : m < 64
  · rw [d2_cdfLoFun6_of_lt m hm]
    exact le_max_left _ _
  · rw [d2_cdfLoFun6_of_ge m hm]

theorem d2_cdfHiFun7_nonneg (m : ℕ) : 0 ≤ d2_cdfHiFun 7 m := by
  by_cases hm : m < 64
  · rw [d2_cdfHiFun7_of_lt m hm]
    exact div_nonneg (by exact_mod_cast table7_CellHi_nonneg m) (by exact_mod_cast fixD_pos.le)
  · rw [d2_cdfHiFun7_of_ge m hm]
    norm_num

theorem d2_cdfLoFun7_nonneg (m : ℕ) : 0 ≤ d2_cdfLoFun 7 m := by
  by_cases hm : m < 64
  · rw [d2_cdfLoFun7_of_lt m hm]
    exact le_max_left _ _
  · rw [d2_cdfLoFun7_of_ge m hm]

theorem d2_cdfHiFun8_nonneg (m : ℕ) : 0 ≤ d2_cdfHiFun 8 m := by
  by_cases hm : m < 64
  · rw [d2_cdfHiFun8_of_lt m hm]
    exact div_nonneg (by exact_mod_cast table8_CellHi_nonneg m) (by exact_mod_cast fixD_pos.le)
  · rw [d2_cdfHiFun8_of_ge m hm]
    norm_num

theorem d2_cdfLoFun8_nonneg (m : ℕ) : 0 ≤ d2_cdfLoFun 8 m := by
  by_cases hm : m < 64
  · rw [d2_cdfLoFun8_of_lt m hm]
    exact le_max_left _ _
  · rw [d2_cdfLoFun8_of_ge m hm]

theorem d2_cdfHiFun9_nonneg (m : ℕ) : 0 ≤ d2_cdfHiFun 9 m := by
  by_cases hm : m < 64
  · rw [d2_cdfHiFun9_of_lt m hm]
    exact div_nonneg (by exact_mod_cast table9_CellHi_nonneg m) (by exact_mod_cast fixD_pos.le)
  · rw [d2_cdfHiFun9_of_ge m hm]
    norm_num

theorem d2_cdfLoFun9_nonneg (m : ℕ) : 0 ≤ d2_cdfLoFun 9 m := by
  by_cases hm : m < 64
  · rw [d2_cdfLoFun9_of_lt m hm]
    exact le_max_left _ _
  · rw [d2_cdfLoFun9_of_ge m hm]

theorem d2_cdfHiFun10_nonneg (m : ℕ) : 0 ≤ d2_cdfHiFun 10 m := by
  by_cases hm : m < 64
  · rw [d2_cdfHiFun10_of_lt m hm]
    exact div_nonneg (by exact_mod_cast table10_CellHi_nonneg m) (by exact_mod_cast fixD_pos.le)
  · rw [d2_cdfHiFun10_of_ge m hm]
    norm_num

theorem d2_cdfLoFun10_nonneg (m : ℕ) : 0 ≤ d2_cdfLoFun 10 m := by
  by_cases hm : m < 64
  · rw [d2_cdfLoFun10_of_lt m hm]
    exact le_max_left _ _
  · rw [d2_cdfLoFun10_of_ge m hm]

theorem d2_cdfHiFun11_nonneg (m : ℕ) : 0 ≤ d2_cdfHiFun 11 m := by
  by_cases hm : m < 64
  · rw [d2_cdfHiFun11_of_lt m hm]
    exact div_nonneg (by exact_mod_cast table11_CellHi_nonneg m) (by exact_mod_cast fixD_pos.le)
  · rw [d2_cdfHiFun11_of_ge m hm]
    norm_num

theorem d2_cdfLoFun11_nonneg (m : ℕ) : 0 ≤ d2_cdfLoFun 11 m := by
  by_cases hm : m < 64
  · rw [d2_cdfLoFun11_of_lt m hm]
    exact le_max_left _ _
  · rw [d2_cdfLoFun11_of_ge m hm]


/-! ## §4 The integer arrays -/


def d2_cdfTermsHiHi0 (m : Fin 64) : ℕ :=
  ⌈d2_cdfHiFun 0 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsHiLo0 (m : Fin 64) : ℕ :=
  ⌊d2_cdfHiFun 0 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsLoHi0 (m : Fin 64) : ℕ :=
  ⌈d2_cdfLoFun 0 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsLoLo0 (m : Fin 64) : ℕ :=
  ⌊d2_cdfLoFun 0 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsHiHi1 (m : Fin 64) : ℕ :=
  ⌈d2_cdfHiFun 1 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsHiLo1 (m : Fin 64) : ℕ :=
  ⌊d2_cdfHiFun 1 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsLoHi1 (m : Fin 64) : ℕ :=
  ⌈d2_cdfLoFun 1 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsLoLo1 (m : Fin 64) : ℕ :=
  ⌊d2_cdfLoFun 1 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsHiHi2 (m : Fin 64) : ℕ :=
  ⌈d2_cdfHiFun 2 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsHiLo2 (m : Fin 64) : ℕ :=
  ⌊d2_cdfHiFun 2 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsLoHi2 (m : Fin 64) : ℕ :=
  ⌈d2_cdfLoFun 2 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsLoLo2 (m : Fin 64) : ℕ :=
  ⌊d2_cdfLoFun 2 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsHiHi3 (m : Fin 64) : ℕ :=
  ⌈d2_cdfHiFun 3 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsHiLo3 (m : Fin 64) : ℕ :=
  ⌊d2_cdfHiFun 3 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsLoHi3 (m : Fin 64) : ℕ :=
  ⌈d2_cdfLoFun 3 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsLoLo3 (m : Fin 64) : ℕ :=
  ⌊d2_cdfLoFun 3 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsHiHi4 (m : Fin 64) : ℕ :=
  ⌈d2_cdfHiFun 4 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsHiLo4 (m : Fin 64) : ℕ :=
  ⌊d2_cdfHiFun 4 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsLoHi4 (m : Fin 64) : ℕ :=
  ⌈d2_cdfLoFun 4 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsLoLo4 (m : Fin 64) : ℕ :=
  ⌊d2_cdfLoFun 4 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsHiHi5 (m : Fin 64) : ℕ :=
  ⌈d2_cdfHiFun 5 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsHiLo5 (m : Fin 64) : ℕ :=
  ⌊d2_cdfHiFun 5 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsLoHi5 (m : Fin 64) : ℕ :=
  ⌈d2_cdfLoFun 5 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsLoLo5 (m : Fin 64) : ℕ :=
  ⌊d2_cdfLoFun 5 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsHiHi6 (m : Fin 64) : ℕ :=
  ⌈d2_cdfHiFun 6 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsHiLo6 (m : Fin 64) : ℕ :=
  ⌊d2_cdfHiFun 6 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsLoHi6 (m : Fin 64) : ℕ :=
  ⌈d2_cdfLoFun 6 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsLoLo6 (m : Fin 64) : ℕ :=
  ⌊d2_cdfLoFun 6 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsHiHi7 (m : Fin 64) : ℕ :=
  ⌈d2_cdfHiFun 7 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsHiLo7 (m : Fin 64) : ℕ :=
  ⌊d2_cdfHiFun 7 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsLoHi7 (m : Fin 64) : ℕ :=
  ⌈d2_cdfLoFun 7 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsLoLo7 (m : Fin 64) : ℕ :=
  ⌊d2_cdfLoFun 7 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsHiHi8 (m : Fin 64) : ℕ :=
  ⌈d2_cdfHiFun 8 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsHiLo8 (m : Fin 64) : ℕ :=
  ⌊d2_cdfHiFun 8 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsLoHi8 (m : Fin 64) : ℕ :=
  ⌈d2_cdfLoFun 8 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsLoLo8 (m : Fin 64) : ℕ :=
  ⌊d2_cdfLoFun 8 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsHiHi9 (m : Fin 64) : ℕ :=
  ⌈d2_cdfHiFun 9 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsHiLo9 (m : Fin 64) : ℕ :=
  ⌊d2_cdfHiFun 9 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsLoHi9 (m : Fin 64) : ℕ :=
  ⌈d2_cdfLoFun 9 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsLoLo9 (m : Fin 64) : ℕ :=
  ⌊d2_cdfLoFun 9 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsHiHi10 (m : Fin 64) : ℕ :=
  ⌈d2_cdfHiFun 10 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsHiLo10 (m : Fin 64) : ℕ :=
  ⌊d2_cdfHiFun 10 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsLoHi10 (m : Fin 64) : ℕ :=
  ⌈d2_cdfLoFun 10 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsLoLo10 (m : Fin 64) : ℕ :=
  ⌊d2_cdfLoFun 10 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsHiHi11 (m : Fin 64) : ℕ :=
  ⌈d2_cdfHiFun 11 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsHiLo11 (m : Fin 64) : ℕ :=
  ⌊d2_cdfHiFun 11 m.val * (d2_D : ℚ)⌋₊

def d2_cdfTermsLoHi11 (m : Fin 64) : ℕ :=
  ⌈d2_cdfLoFun 11 m.val * (d2_D : ℚ)⌉₊

def d2_cdfTermsLoLo11 (m : Fin 64) : ℕ :=
  ⌊d2_cdfLoFun 11 m.val * (d2_D : ℚ)⌋₊


/-! ## §5 The exact ceiling/floor reductions -/

theorem d2_cdf_ceil_int (c : ℤ) :
    ⌈(((c : ℚ) / (d2_D : ℚ)) * (d2_D : ℚ))⌉₊ = (max 0 c).toNat := by
  have hD : (d2_D : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (d2_D : ℚ) := by exact_mod_cast d2_D_pos
    exact ne_of_gt this
  rw [div_mul_cancel₀ _ hD, Nat.ceil_intCast]
  by_cases hc : 0 ≤ c
  · rw [max_eq_right hc]
  · rw [max_eq_left (le_of_lt (not_le.mp hc)), Int.toNat_zero]
    exact Int.toNat_of_nonpos (le_of_lt (not_le.mp hc))

theorem d2_cdf_floor_int (c : ℤ) :
    ⌊(((c : ℚ) / (d2_D : ℚ)) * (d2_D : ℚ))⌋₊ = (max 0 c).toNat := by
  have hD : (d2_D : ℚ) ≠ 0 := by
    have : (0 : ℚ) < (d2_D : ℚ) := by exact_mod_cast d2_D_pos
    exact ne_of_gt this
  rw [div_mul_cancel₀ _ hD]
  by_cases hc : 0 ≤ c
  · rw [max_eq_right hc]
    apply Nat.cast_injective (R := ℤ)
    rw [Int.natCast_floor_eq_floor (by exact_mod_cast hc), Int.floor_intCast,
      Int.toNat_of_nonneg hc]
  · rw [max_eq_left (le_of_lt (not_le.mp hc)), Int.toNat_zero]
    rw [Nat.floor_eq_zero]
    have : (c : ℚ) < 0 := by exact_mod_cast (not_le.mp hc)
    linarith

theorem d2_cdf_ceil_max_int (c : ℤ) :
    ⌈max 0 (((c : ℚ) / (d2_D : ℚ))) * (d2_D : ℚ)⌉₊ = (max 0 c).toNat := by
  have hD : (0 : ℚ) < (d2_D : ℚ) := by exact_mod_cast d2_D_pos
  by_cases hc : 0 ≤ c
  · have hcQ : (0 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc
    rw [max_eq_right (div_nonneg hcQ hD.le), div_mul_cancel₀ _ hD.ne',
      max_eq_right hc, Nat.ceil_intCast]
  · have hcQ : (c : ℚ) < 0 := by exact_mod_cast (not_le.mp hc)
    rw [max_eq_left (le_of_lt (div_neg_of_neg_of_pos hcQ hD)),
      max_eq_left (le_of_lt (not_le.mp hc)), Int.toNat_zero]
    simp

theorem d2_cdf_floor_max_int (c : ℤ) :
    ⌊max 0 (((c : ℚ) / (d2_D : ℚ))) * (d2_D : ℚ)⌋₊ = (max 0 c).toNat := by
  have hD : (0 : ℚ) < (d2_D : ℚ) := by exact_mod_cast d2_D_pos
  by_cases hc : 0 ≤ c
  · have hcQ : (0 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc
    rw [max_eq_right (div_nonneg hcQ hD.le), div_mul_cancel₀ _ hD.ne',
      max_eq_right hc]
    apply Nat.cast_injective (R := ℤ)
    rw [Int.natCast_floor_eq_floor (by exact_mod_cast hc), Int.floor_intCast,
      Int.toNat_of_nonneg hc]
  · have hcQ : (c : ℚ) < 0 := by exact_mod_cast (not_le.mp hc)
    rw [max_eq_left (le_of_lt (div_neg_of_neg_of_pos hcQ hD)),
      max_eq_left (le_of_lt (not_le.mp hc)), Int.toNat_zero]
    simp



theorem d2_cdfTermsHiHi0_eq (m : Fin 64) :
    d2_cdfTermsHiHi0 m = (max 0 (table0CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiHi0
  rw [d2_cdfHiFun0_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_int (table0CellHi.getD m.val 0)

theorem d2_cdfTermsHiLo0_eq (m : Fin 64) :
    d2_cdfTermsHiLo0 m = (max 0 (table0CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiLo0
  rw [d2_cdfHiFun0_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_int (table0CellHi.getD m.val 0)

theorem d2_cdfTermsLoHi0_eq (m : Fin 64) :
    d2_cdfTermsLoHi0 m = (max 0 (table0CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoHi0
  rw [d2_cdfLoFun0_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_max_int (table0CellLo.getD m.val 0)

theorem d2_cdfTermsLoLo0_eq (m : Fin 64) :
    d2_cdfTermsLoLo0 m = (max 0 (table0CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoLo0
  rw [d2_cdfLoFun0_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_max_int (table0CellLo.getD m.val 0)

theorem d2_cdfTermsHiHi1_eq (m : Fin 64) :
    d2_cdfTermsHiHi1 m = (max 0 (table1CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiHi1
  rw [d2_cdfHiFun1_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_int (table1CellHi.getD m.val 0)

theorem d2_cdfTermsHiLo1_eq (m : Fin 64) :
    d2_cdfTermsHiLo1 m = (max 0 (table1CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiLo1
  rw [d2_cdfHiFun1_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_int (table1CellHi.getD m.val 0)

theorem d2_cdfTermsLoHi1_eq (m : Fin 64) :
    d2_cdfTermsLoHi1 m = (max 0 (table1CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoHi1
  rw [d2_cdfLoFun1_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_max_int (table1CellLo.getD m.val 0)

theorem d2_cdfTermsLoLo1_eq (m : Fin 64) :
    d2_cdfTermsLoLo1 m = (max 0 (table1CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoLo1
  rw [d2_cdfLoFun1_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_max_int (table1CellLo.getD m.val 0)

theorem d2_cdfTermsHiHi2_eq (m : Fin 64) :
    d2_cdfTermsHiHi2 m = (max 0 (table2CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiHi2
  rw [d2_cdfHiFun2_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_int (table2CellHi.getD m.val 0)

theorem d2_cdfTermsHiLo2_eq (m : Fin 64) :
    d2_cdfTermsHiLo2 m = (max 0 (table2CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiLo2
  rw [d2_cdfHiFun2_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_int (table2CellHi.getD m.val 0)

theorem d2_cdfTermsLoHi2_eq (m : Fin 64) :
    d2_cdfTermsLoHi2 m = (max 0 (table2CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoHi2
  rw [d2_cdfLoFun2_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_max_int (table2CellLo.getD m.val 0)

theorem d2_cdfTermsLoLo2_eq (m : Fin 64) :
    d2_cdfTermsLoLo2 m = (max 0 (table2CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoLo2
  rw [d2_cdfLoFun2_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_max_int (table2CellLo.getD m.val 0)

theorem d2_cdfTermsHiHi3_eq (m : Fin 64) :
    d2_cdfTermsHiHi3 m = (max 0 (table3CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiHi3
  rw [d2_cdfHiFun3_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_int (table3CellHi.getD m.val 0)

theorem d2_cdfTermsHiLo3_eq (m : Fin 64) :
    d2_cdfTermsHiLo3 m = (max 0 (table3CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiLo3
  rw [d2_cdfHiFun3_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_int (table3CellHi.getD m.val 0)

theorem d2_cdfTermsLoHi3_eq (m : Fin 64) :
    d2_cdfTermsLoHi3 m = (max 0 (table3CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoHi3
  rw [d2_cdfLoFun3_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_max_int (table3CellLo.getD m.val 0)

theorem d2_cdfTermsLoLo3_eq (m : Fin 64) :
    d2_cdfTermsLoLo3 m = (max 0 (table3CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoLo3
  rw [d2_cdfLoFun3_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_max_int (table3CellLo.getD m.val 0)

theorem d2_cdfTermsHiHi4_eq (m : Fin 64) :
    d2_cdfTermsHiHi4 m = (max 0 (table4CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiHi4
  rw [d2_cdfHiFun4_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_int (table4CellHi.getD m.val 0)

theorem d2_cdfTermsHiLo4_eq (m : Fin 64) :
    d2_cdfTermsHiLo4 m = (max 0 (table4CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiLo4
  rw [d2_cdfHiFun4_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_int (table4CellHi.getD m.val 0)

theorem d2_cdfTermsLoHi4_eq (m : Fin 64) :
    d2_cdfTermsLoHi4 m = (max 0 (table4CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoHi4
  rw [d2_cdfLoFun4_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_max_int (table4CellLo.getD m.val 0)

theorem d2_cdfTermsLoLo4_eq (m : Fin 64) :
    d2_cdfTermsLoLo4 m = (max 0 (table4CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoLo4
  rw [d2_cdfLoFun4_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_max_int (table4CellLo.getD m.val 0)

theorem d2_cdfTermsHiHi5_eq (m : Fin 64) :
    d2_cdfTermsHiHi5 m = (max 0 (table5CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiHi5
  rw [d2_cdfHiFun5_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_int (table5CellHi.getD m.val 0)

theorem d2_cdfTermsHiLo5_eq (m : Fin 64) :
    d2_cdfTermsHiLo5 m = (max 0 (table5CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiLo5
  rw [d2_cdfHiFun5_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_int (table5CellHi.getD m.val 0)

theorem d2_cdfTermsLoHi5_eq (m : Fin 64) :
    d2_cdfTermsLoHi5 m = (max 0 (table5CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoHi5
  rw [d2_cdfLoFun5_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_max_int (table5CellLo.getD m.val 0)

theorem d2_cdfTermsLoLo5_eq (m : Fin 64) :
    d2_cdfTermsLoLo5 m = (max 0 (table5CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoLo5
  rw [d2_cdfLoFun5_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_max_int (table5CellLo.getD m.val 0)

theorem d2_cdfTermsHiHi6_eq (m : Fin 64) :
    d2_cdfTermsHiHi6 m = (max 0 (table6CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiHi6
  rw [d2_cdfHiFun6_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_int (table6CellHi.getD m.val 0)

theorem d2_cdfTermsHiLo6_eq (m : Fin 64) :
    d2_cdfTermsHiLo6 m = (max 0 (table6CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiLo6
  rw [d2_cdfHiFun6_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_int (table6CellHi.getD m.val 0)

theorem d2_cdfTermsLoHi6_eq (m : Fin 64) :
    d2_cdfTermsLoHi6 m = (max 0 (table6CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoHi6
  rw [d2_cdfLoFun6_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_max_int (table6CellLo.getD m.val 0)

theorem d2_cdfTermsLoLo6_eq (m : Fin 64) :
    d2_cdfTermsLoLo6 m = (max 0 (table6CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoLo6
  rw [d2_cdfLoFun6_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_max_int (table6CellLo.getD m.val 0)

theorem d2_cdfTermsHiHi7_eq (m : Fin 64) :
    d2_cdfTermsHiHi7 m = (max 0 (table7CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiHi7
  rw [d2_cdfHiFun7_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_int (table7CellHi.getD m.val 0)

theorem d2_cdfTermsHiLo7_eq (m : Fin 64) :
    d2_cdfTermsHiLo7 m = (max 0 (table7CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiLo7
  rw [d2_cdfHiFun7_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_int (table7CellHi.getD m.val 0)

theorem d2_cdfTermsLoHi7_eq (m : Fin 64) :
    d2_cdfTermsLoHi7 m = (max 0 (table7CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoHi7
  rw [d2_cdfLoFun7_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_max_int (table7CellLo.getD m.val 0)

theorem d2_cdfTermsLoLo7_eq (m : Fin 64) :
    d2_cdfTermsLoLo7 m = (max 0 (table7CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoLo7
  rw [d2_cdfLoFun7_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_max_int (table7CellLo.getD m.val 0)

theorem d2_cdfTermsHiHi8_eq (m : Fin 64) :
    d2_cdfTermsHiHi8 m = (max 0 (table8CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiHi8
  rw [d2_cdfHiFun8_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_int (table8CellHi.getD m.val 0)

theorem d2_cdfTermsHiLo8_eq (m : Fin 64) :
    d2_cdfTermsHiLo8 m = (max 0 (table8CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiLo8
  rw [d2_cdfHiFun8_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_int (table8CellHi.getD m.val 0)

theorem d2_cdfTermsLoHi8_eq (m : Fin 64) :
    d2_cdfTermsLoHi8 m = (max 0 (table8CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoHi8
  rw [d2_cdfLoFun8_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_max_int (table8CellLo.getD m.val 0)

theorem d2_cdfTermsLoLo8_eq (m : Fin 64) :
    d2_cdfTermsLoLo8 m = (max 0 (table8CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoLo8
  rw [d2_cdfLoFun8_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_max_int (table8CellLo.getD m.val 0)

theorem d2_cdfTermsHiHi9_eq (m : Fin 64) :
    d2_cdfTermsHiHi9 m = (max 0 (table9CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiHi9
  rw [d2_cdfHiFun9_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_int (table9CellHi.getD m.val 0)

theorem d2_cdfTermsHiLo9_eq (m : Fin 64) :
    d2_cdfTermsHiLo9 m = (max 0 (table9CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiLo9
  rw [d2_cdfHiFun9_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_int (table9CellHi.getD m.val 0)

theorem d2_cdfTermsLoHi9_eq (m : Fin 64) :
    d2_cdfTermsLoHi9 m = (max 0 (table9CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoHi9
  rw [d2_cdfLoFun9_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_max_int (table9CellLo.getD m.val 0)

theorem d2_cdfTermsLoLo9_eq (m : Fin 64) :
    d2_cdfTermsLoLo9 m = (max 0 (table9CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoLo9
  rw [d2_cdfLoFun9_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_max_int (table9CellLo.getD m.val 0)

theorem d2_cdfTermsHiHi10_eq (m : Fin 64) :
    d2_cdfTermsHiHi10 m = (max 0 (table10CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiHi10
  rw [d2_cdfHiFun10_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_int (table10CellHi.getD m.val 0)

theorem d2_cdfTermsHiLo10_eq (m : Fin 64) :
    d2_cdfTermsHiLo10 m = (max 0 (table10CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiLo10
  rw [d2_cdfHiFun10_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_int (table10CellHi.getD m.val 0)

theorem d2_cdfTermsLoHi10_eq (m : Fin 64) :
    d2_cdfTermsLoHi10 m = (max 0 (table10CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoHi10
  rw [d2_cdfLoFun10_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_max_int (table10CellLo.getD m.val 0)

theorem d2_cdfTermsLoLo10_eq (m : Fin 64) :
    d2_cdfTermsLoLo10 m = (max 0 (table10CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoLo10
  rw [d2_cdfLoFun10_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_max_int (table10CellLo.getD m.val 0)

theorem d2_cdfTermsHiHi11_eq (m : Fin 64) :
    d2_cdfTermsHiHi11 m = (max 0 (table11CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiHi11
  rw [d2_cdfHiFun11_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_int (table11CellHi.getD m.val 0)

theorem d2_cdfTermsHiLo11_eq (m : Fin 64) :
    d2_cdfTermsHiLo11 m = (max 0 (table11CellHi.getD m.val 0)).toNat := by
  unfold d2_cdfTermsHiLo11
  rw [d2_cdfHiFun11_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_int (table11CellHi.getD m.val 0)

theorem d2_cdfTermsLoHi11_eq (m : Fin 64) :
    d2_cdfTermsLoHi11 m = (max 0 (table11CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoHi11
  rw [d2_cdfLoFun11_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_ceil_max_int (table11CellLo.getD m.val 0)

theorem d2_cdfTermsLoLo11_eq (m : Fin 64) :
    d2_cdfTermsLoLo11 m = (max 0 (table11CellLo.getD m.val 0)).toNat := by
  unfold d2_cdfTermsLoLo11
  rw [d2_cdfLoFun11_of_lt m.val m.isLt]
  rw [show (fixD : ℚ) = (d2_D : ℚ) by norm_num [fixD, d2_D]]
  exact d2_cdf_floor_max_int (table11CellLo.getD m.val 0)


/-! ## §6 The two certificates -/

/-- The upper-surrogate certificate at a free `k < 64`. -/
def d2_cdfCertHiAt (k : ℕ) : WeightedChiSqFastCertificate where
  N := 64
  D := d2_D
  hD := d2_D_pos
  trueTerms := [d2_cdfHiFun 0, d2_cdfHiFun 1, d2_cdfHiFun 2, d2_cdfHiFun 3, d2_cdfHiFun 4, d2_cdfHiFun 5, d2_cdfHiFun 6, d2_cdfHiFun 7, d2_cdfHiFun 8, d2_cdfHiFun 9, d2_cdfHiFun 10, d2_cdfHiFun 11]
  termsHi := [d2_cdfTermsHiHi0, d2_cdfTermsHiHi1, d2_cdfTermsHiHi2, d2_cdfTermsHiHi3, d2_cdfTermsHiHi4, d2_cdfTermsHiHi5, d2_cdfTermsHiHi6, d2_cdfTermsHiHi7, d2_cdfTermsHiHi8, d2_cdfTermsHiHi9, d2_cdfTermsHiHi10, d2_cdfTermsHiHi11]
  termsLo := [d2_cdfTermsHiLo0, d2_cdfTermsHiLo1, d2_cdfTermsHiLo2, d2_cdfTermsHiLo3, d2_cdfTermsHiLo4, d2_cdfTermsHiLo5, d2_cdfTermsHiLo6, d2_cdfTermsHiLo7, d2_cdfTermsHiLo8, d2_cdfTermsHiLo9, d2_cdfTermsHiLo10, d2_cdfTermsHiLo11]
  k := k

/-- The lower-surrogate certificate at a free `k < 64`. -/
def d2_cdfCertLoAt (k : ℕ) : WeightedChiSqFastCertificate where
  N := 64
  D := d2_D
  hD := d2_D_pos
  trueTerms := [d2_cdfLoFun 0, d2_cdfLoFun 1, d2_cdfLoFun 2, d2_cdfLoFun 3, d2_cdfLoFun 4, d2_cdfLoFun 5, d2_cdfLoFun 6, d2_cdfLoFun 7, d2_cdfLoFun 8, d2_cdfLoFun 9, d2_cdfLoFun 10, d2_cdfLoFun 11]
  termsHi := [d2_cdfTermsLoHi0, d2_cdfTermsLoHi1, d2_cdfTermsLoHi2, d2_cdfTermsLoHi3, d2_cdfTermsLoHi4, d2_cdfTermsLoHi5, d2_cdfTermsLoHi6, d2_cdfTermsLoHi7, d2_cdfTermsLoHi8, d2_cdfTermsLoHi9, d2_cdfTermsLoHi10, d2_cdfTermsLoHi11]
  termsLo := [d2_cdfTermsLoLo0, d2_cdfTermsLoLo1, d2_cdfTermsLoLo2, d2_cdfTermsLoLo3, d2_cdfTermsLoLo4, d2_cdfTermsLoLo5, d2_cdfTermsLoLo6, d2_cdfTermsLoLo7, d2_cdfTermsLoLo8, d2_cdfTermsLoLo9, d2_cdfTermsLoLo10, d2_cdfTermsLoLo11]
  k := k

/-- The upper-surrogate certificate at the pilot point `k = 32`. -/
def d2_cdfCertHi : WeightedChiSqFastCertificate := d2_cdfCertHiAt 32

/-- The lower-surrogate certificate at the pilot point `k = 32`. -/
def d2_cdfCertLo : WeightedChiSqFastCertificate := d2_cdfCertLoAt 32

/-! ## §7 Well-formedness -/


theorem d2_cdfHiTerms_nonneg {p : ℕ → ℚ} (hp : p ∈
    [d2_cdfHiFun 0, d2_cdfHiFun 1, d2_cdfHiFun 2, d2_cdfHiFun 3,
     d2_cdfHiFun 4, d2_cdfHiFun 5, d2_cdfHiFun 6, d2_cdfHiFun 7,
     d2_cdfHiFun 8, d2_cdfHiFun 9, d2_cdfHiFun 10, d2_cdfHiFun 11]) (m : ℕ) :
    0 ≤ p m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d2_cdfHiFun0_nonneg m
  · exact d2_cdfHiFun1_nonneg m
  · exact d2_cdfHiFun2_nonneg m
  · exact d2_cdfHiFun3_nonneg m
  · exact d2_cdfHiFun4_nonneg m
  · exact d2_cdfHiFun5_nonneg m
  · exact d2_cdfHiFun6_nonneg m
  · exact d2_cdfHiFun7_nonneg m
  · exact d2_cdfHiFun8_nonneg m
  · exact d2_cdfHiFun9_nonneg m
  · exact d2_cdfHiFun10_nonneg m
  · exact d2_cdfHiFun11_nonneg m



theorem d2_cdfLoTerms_nonneg {p : ℕ → ℚ} (hp : p ∈
    [d2_cdfLoFun 0, d2_cdfLoFun 1, d2_cdfLoFun 2, d2_cdfLoFun 3,
     d2_cdfLoFun 4, d2_cdfLoFun 5, d2_cdfLoFun 6, d2_cdfLoFun 7,
     d2_cdfLoFun 8, d2_cdfLoFun 9, d2_cdfLoFun 10, d2_cdfLoFun 11]) (m : ℕ) :
    0 ≤ p m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact d2_cdfLoFun0_nonneg m
  · exact d2_cdfLoFun1_nonneg m
  · exact d2_cdfLoFun2_nonneg m
  · exact d2_cdfLoFun3_nonneg m
  · exact d2_cdfLoFun4_nonneg m
  · exact d2_cdfLoFun5_nonneg m
  · exact d2_cdfLoFun6_nonneg m
  · exact d2_cdfLoFun7_nonneg m
  · exact d2_cdfLoFun8_nonneg m
  · exact d2_cdfLoFun9_nonneg m
  · exact d2_cdfLoFun10_nonneg m
  · exact d2_cdfLoFun11_nonneg m



theorem d2_cdfCertHiAt_wf (k : ℕ) (hk : k < 64) : (d2_cdfCertHiAt k).wf := by
  have hDpos : (0 : ℚ) < (d2_D : ℚ) := by exact_mod_cast d2_D_pos
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp j
    exact d2_cdfHiTerms_nonneg hp j
  · simp [d2_cdfCertHiAt]
  · simp [d2_cdfCertHiAt]
  · intro i hi m
    simp only [d2_cdfCertHiAt, List.length_cons, List.length_nil, List.getD_cons_zero,
      List.getD_cons_succ] at hi ⊢
    interval_cases i <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] <;>
      rw [le_div_iff₀ hDpos]
    all_goals exact Nat.le_ceil _
  · intro i hi m
    simp only [d2_cdfCertHiAt, List.length_cons, List.length_nil, List.getD_cons_zero,
      List.getD_cons_succ] at hi ⊢
    have hmem : [d2_cdfHiFun 0, d2_cdfHiFun 1, d2_cdfHiFun 2, d2_cdfHiFun 3,
        d2_cdfHiFun 4, d2_cdfHiFun 5, d2_cdfHiFun 6, d2_cdfHiFun 7,
        d2_cdfHiFun 8, d2_cdfHiFun 9, d2_cdfHiFun 10,
        d2_cdfHiFun 11].getD i (fun _ => 0) ∈
        [d2_cdfHiFun 0, d2_cdfHiFun 1, d2_cdfHiFun 2, d2_cdfHiFun 3,
         d2_cdfHiFun 4, d2_cdfHiFun 5, d2_cdfHiFun 6, d2_cdfHiFun 7,
         d2_cdfHiFun 8, d2_cdfHiFun 9, d2_cdfHiFun 10, d2_cdfHiFun 11] := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]
      exact List.getElem_mem _
    interval_cases i <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] <;>
      rw [div_le_iff₀ hDpos]
    all_goals exact Nat.floor_le (mul_nonneg (d2_cdfHiTerms_nonneg hmem m.val) hDpos.le)



theorem d2_cdfCertLoAt_wf (k : ℕ) (hk : k < 64) : (d2_cdfCertLoAt k).wf := by
  have hDpos : (0 : ℚ) < (d2_D : ℚ) := by exact_mod_cast d2_D_pos
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp j
    exact d2_cdfLoTerms_nonneg hp j
  · simp [d2_cdfCertLoAt]
  · simp [d2_cdfCertLoAt]
  · intro i hi m
    simp only [d2_cdfCertLoAt, List.length_cons, List.length_nil, List.getD_cons_zero,
      List.getD_cons_succ] at hi ⊢
    interval_cases i <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] <;>
      rw [le_div_iff₀ hDpos]
    all_goals exact Nat.le_ceil _
  · intro i hi m
    simp only [d2_cdfCertLoAt, List.length_cons, List.length_nil, List.getD_cons_zero,
      List.getD_cons_succ] at hi ⊢
    have hmem : [d2_cdfLoFun 0, d2_cdfLoFun 1, d2_cdfLoFun 2, d2_cdfLoFun 3,
        d2_cdfLoFun 4, d2_cdfLoFun 5, d2_cdfLoFun 6, d2_cdfLoFun 7,
        d2_cdfLoFun 8, d2_cdfLoFun 9, d2_cdfLoFun 10,
        d2_cdfLoFun 11].getD i (fun _ => 0) ∈
        [d2_cdfLoFun 0, d2_cdfLoFun 1, d2_cdfLoFun 2, d2_cdfLoFun 3,
         d2_cdfLoFun 4, d2_cdfLoFun 5, d2_cdfLoFun 6, d2_cdfLoFun 7,
         d2_cdfLoFun 8, d2_cdfLoFun 9, d2_cdfLoFun 10, d2_cdfLoFun 11] := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]
      exact List.getElem_mem _
    interval_cases i <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] <;>
      rw [div_le_iff₀ hDpos]
    all_goals exact Nat.floor_le (mul_nonneg (d2_cdfLoTerms_nonneg hmem m.val) hDpos.le)


end SteinGate
