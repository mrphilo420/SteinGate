/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# D2-CDFNUMBERS: kernel-checked coarse brackets from the CDF certificate

Ledger item 12.21c, numeric reporting.  The decimal values of `pLoFast` /
`pHiFast` were previously computed by an external memoized fold.  This module
turns the coarse decimals into theorems.

The certificate's `fastFhi` / `fastFlo` use function accumulators, so naive
kernel reduction is exponential, and the rational `Nat.ceil` does not reduce
under `decide`.  The bridge here is:

1. a memoized list fold `d2_cdfFastHiList` / `d2_cdfFastLoList`, proved equal
   to `fastFhi` / `fastFlo` (`d2_cdfFastHiList_eq_fastFhi`, dual);
2. the table-integer arrays `d2_cdfHiTableList` / `d2_cdfLoTableList`, proved
   equal to the certificate's `termsHi` / `termsLo` by the reduction lemmas
   `d2_cdfTermsHiHi{j}_eq` / `d2_cdfTermsLoLo{j}_eq`;
3. four `decide` fold numerals and four `norm_num` bounds;
4. the decimal bracket theorems at `k = 22` and `k = 32`.

## Roadmap

- ✔ the memoized folds and their equivalence to `fastFhi` / `fastFlo`.
- ✔ the four fold numerals (kernel `decide`).
- ✔ `d2_cdf_lo22_ge`, `d2_cdf_hi22_le`, `d2_cdf_hi32_le`, `d2_cdf_lo32_le`.
- ✔ `d2_cdf_bracket22_decimals`, `d2_cdf_bracket32_decimals`.
-/

import SteinGate.Numerics.D2CDFFinalBracket

open Matrix Polynomial MeasureTheory ProbabilityTheory Finset
open scoped NNReal
open SteinGate

set_option maxRecDepth 1000000
set_option maxHeartbeats 100000000

namespace SteinGate

/-! ## §1 The memoized list folds -/

/-- The memoized upper fold: the same recurrence as `fastFhi`, with the
accumulator represented as a list. -/
def d2_cdfFastHiList (D N : ℕ) (ps : List (Fin N → ℕ)) : List ℕ :=
  ps.foldl
    (fun acc p => List.ofFn (fun k : Fin N =>
      fastFhiStep D N p (fun j => acc.getD j.val 0) k.val))
    (List.replicate N D)

/-- The memoized lower fold: the same recurrence as `fastFlo`. -/
def d2_cdfFastLoList (D N : ℕ) (ps : List (Fin N → ℕ)) : List ℕ :=
  ps.foldl
    (fun acc p => List.ofFn (fun k : Fin N =>
      fastFloStep D N p (fun j => acc.getD j.val 0) k.val))
    (List.replicate N D)

/-- Pointwise equivalence of the memoized upper fold and `fastFhi`, for an
arbitrary starting accumulator. -/
theorem d2_cdfFastHiList_aux (D N : ℕ) (ps : List (Fin N → ℕ))
    (accL : List ℕ) (accF : Fin N → ℕ)
    (hacc : ∀ j : Fin N, accL.getD j.val 0 = accF j) :
    ∀ k : Fin N,
      (ps.foldl (fun acc p => List.ofFn (fun k : Fin N =>
        fastFhiStep D N p (fun j => acc.getD j.val 0) k.val)) accL).getD k.val 0
        = ps.foldl (fun acc p k => fastFhiStep D N p acc k.val) accF k := by
  induction ps generalizing accL accF with
  | nil => intro k; exact hacc k
  | cons p ps ih =>
      intro k
      simp only [List.foldl_cons]
      apply ih
      intro j
      have hofn : ∀ (f : Fin N → ℕ) (i : Fin N), (List.ofFn f).getD i.val 0 = f i := by
        intro f i; simp
      rw [hofn]
      exact congrArg (fun a => fastFhiStep D N p a j) (funext hacc)

/-- **The memoized upper fold is `fastFhi`.** -/
theorem d2_cdfFastHiList_eq_fastFhi (D N : ℕ) (ps : List (Fin N → ℕ)) (k : Fin N) :
    (d2_cdfFastHiList D N ps).getD k.val 0 = fastFhi D N ps k := by
  unfold d2_cdfFastHiList fastFhi
  exact d2_cdfFastHiList_aux D N ps (List.replicate N D) (fun _ => D)
    (by intro j; simp [List.getD_replicate]) k

/-- Pointwise equivalence of the memoized lower fold and `fastFlo`. -/
theorem d2_cdfFastLoList_aux (D N : ℕ) (ps : List (Fin N → ℕ))
    (accL : List ℕ) (accF : Fin N → ℕ)
    (hacc : ∀ j : Fin N, accL.getD j.val 0 = accF j) :
    ∀ k : Fin N,
      (ps.foldl (fun acc p => List.ofFn (fun k : Fin N =>
        fastFloStep D N p (fun j => acc.getD j.val 0) k.val)) accL).getD k.val 0
        = ps.foldl (fun acc p k => fastFloStep D N p acc k.val) accF k := by
  induction ps generalizing accL accF with
  | nil => intro k; exact hacc k
  | cons p ps ih =>
      intro k
      simp only [List.foldl_cons]
      apply ih
      intro j
      have hofn : ∀ (f : Fin N → ℕ) (i : Fin N), (List.ofFn f).getD i.val 0 = f i := by
        intro f i; simp
      rw [hofn]
      exact congrArg (fun a => fastFloStep D N p a j) (funext hacc)

/-- **The memoized lower fold is `fastFlo`.** -/
theorem d2_cdfFastLoList_eq_fastFlo (D N : ℕ) (ps : List (Fin N → ℕ)) (k : Fin N) :
    (d2_cdfFastLoList D N ps).getD k.val 0 = fastFlo D N ps k := by
  unfold d2_cdfFastLoList fastFlo
  exact d2_cdfFastLoList_aux D N ps (List.replicate N D) (fun _ => D)
    (by intro j; simp [List.getD_replicate]) k

/-! ## §2 The table-integer arrays -/

/-- The upper table-integer array of term `j`. -/
def d2_cdfHiTable (j : Fin 12) : Fin 64 → ℕ :=
  match j.val with
  | 0 => fun m => (max 0 (table0CellHi.getD m.val 0)).toNat
  | 1 => fun m => (max 0 (table1CellHi.getD m.val 0)).toNat
  | 2 => fun m => (max 0 (table2CellHi.getD m.val 0)).toNat
  | 3 => fun m => (max 0 (table3CellHi.getD m.val 0)).toNat
  | 4 => fun m => (max 0 (table4CellHi.getD m.val 0)).toNat
  | 5 => fun m => (max 0 (table5CellHi.getD m.val 0)).toNat
  | 6 => fun m => (max 0 (table6CellHi.getD m.val 0)).toNat
  | 7 => fun m => (max 0 (table7CellHi.getD m.val 0)).toNat
  | 8 => fun m => (max 0 (table8CellHi.getD m.val 0)).toNat
  | 9 => fun m => (max 0 (table9CellHi.getD m.val 0)).toNat
  | 10 => fun m => (max 0 (table10CellHi.getD m.val 0)).toNat
  | 11 => fun m => (max 0 (table11CellHi.getD m.val 0)).toNat
  | _ => fun _ => 0

/-- The lower table-integer array of term `j`. -/
def d2_cdfLoTable (j : Fin 12) : Fin 64 → ℕ :=
  match j.val with
  | 0 => fun m => (max 0 (table0CellLo.getD m.val 0)).toNat
  | 1 => fun m => (max 0 (table1CellLo.getD m.val 0)).toNat
  | 2 => fun m => (max 0 (table2CellLo.getD m.val 0)).toNat
  | 3 => fun m => (max 0 (table3CellLo.getD m.val 0)).toNat
  | 4 => fun m => (max 0 (table4CellLo.getD m.val 0)).toNat
  | 5 => fun m => (max 0 (table5CellLo.getD m.val 0)).toNat
  | 6 => fun m => (max 0 (table6CellLo.getD m.val 0)).toNat
  | 7 => fun m => (max 0 (table7CellLo.getD m.val 0)).toNat
  | 8 => fun m => (max 0 (table8CellLo.getD m.val 0)).toNat
  | 9 => fun m => (max 0 (table9CellLo.getD m.val 0)).toNat
  | 10 => fun m => (max 0 (table10CellLo.getD m.val 0)).toNat
  | 11 => fun m => (max 0 (table11CellLo.getD m.val 0)).toNat
  | _ => fun _ => 0

/-- The twelve upper table arrays. -/
def d2_cdfHiTableList : List (Fin 64 → ℕ) :=
  [d2_cdfHiTable 0, d2_cdfHiTable 1, d2_cdfHiTable 2, d2_cdfHiTable 3,
   d2_cdfHiTable 4, d2_cdfHiTable 5, d2_cdfHiTable 6, d2_cdfHiTable 7,
   d2_cdfHiTable 8, d2_cdfHiTable 9, d2_cdfHiTable 10, d2_cdfHiTable 11]

/-- The twelve lower table arrays. -/
def d2_cdfLoTableList : List (Fin 64 → ℕ) :=
  [d2_cdfLoTable 0, d2_cdfLoTable 1, d2_cdfLoTable 2, d2_cdfLoTable 3,
   d2_cdfLoTable 4, d2_cdfLoTable 5, d2_cdfLoTable 6, d2_cdfLoTable 7,
   d2_cdfLoTable 8, d2_cdfLoTable 9, d2_cdfLoTable 10, d2_cdfLoTable 11]

/-! ## §3 The certificate arrays are the table arrays -/

theorem d2_cdfHiTable0_eq : d2_cdfTermsHiHi0 = d2_cdfHiTable 0 := by
  funext m; rw [d2_cdfTermsHiHi0_eq]; rfl

theorem d2_cdfHiTable1_eq : d2_cdfTermsHiHi1 = d2_cdfHiTable 1 := by
  funext m; rw [d2_cdfTermsHiHi1_eq]; rfl

theorem d2_cdfHiTable2_eq : d2_cdfTermsHiHi2 = d2_cdfHiTable 2 := by
  funext m; rw [d2_cdfTermsHiHi2_eq]; rfl

theorem d2_cdfHiTable3_eq : d2_cdfTermsHiHi3 = d2_cdfHiTable 3 := by
  funext m; rw [d2_cdfTermsHiHi3_eq]; rfl

theorem d2_cdfHiTable4_eq : d2_cdfTermsHiHi4 = d2_cdfHiTable 4 := by
  funext m; rw [d2_cdfTermsHiHi4_eq]; rfl

theorem d2_cdfHiTable5_eq : d2_cdfTermsHiHi5 = d2_cdfHiTable 5 := by
  funext m; rw [d2_cdfTermsHiHi5_eq]; rfl

theorem d2_cdfHiTable6_eq : d2_cdfTermsHiHi6 = d2_cdfHiTable 6 := by
  funext m; rw [d2_cdfTermsHiHi6_eq]; rfl

theorem d2_cdfHiTable7_eq : d2_cdfTermsHiHi7 = d2_cdfHiTable 7 := by
  funext m; rw [d2_cdfTermsHiHi7_eq]; rfl

theorem d2_cdfHiTable8_eq : d2_cdfTermsHiHi8 = d2_cdfHiTable 8 := by
  funext m; rw [d2_cdfTermsHiHi8_eq]; rfl

theorem d2_cdfHiTable9_eq : d2_cdfTermsHiHi9 = d2_cdfHiTable 9 := by
  funext m; rw [d2_cdfTermsHiHi9_eq]; rfl

theorem d2_cdfHiTable10_eq : d2_cdfTermsHiHi10 = d2_cdfHiTable 10 := by
  funext m; rw [d2_cdfTermsHiHi10_eq]; rfl

theorem d2_cdfHiTable11_eq : d2_cdfTermsHiHi11 = d2_cdfHiTable 11 := by
  funext m; rw [d2_cdfTermsHiHi11_eq]; rfl

theorem d2_cdfLoTable0_eq : d2_cdfTermsLoLo0 = d2_cdfLoTable 0 := by
  funext m; rw [d2_cdfTermsLoLo0_eq]; rfl

theorem d2_cdfLoTable1_eq : d2_cdfTermsLoLo1 = d2_cdfLoTable 1 := by
  funext m; rw [d2_cdfTermsLoLo1_eq]; rfl

theorem d2_cdfLoTable2_eq : d2_cdfTermsLoLo2 = d2_cdfLoTable 2 := by
  funext m; rw [d2_cdfTermsLoLo2_eq]; rfl

theorem d2_cdfLoTable3_eq : d2_cdfTermsLoLo3 = d2_cdfLoTable 3 := by
  funext m; rw [d2_cdfTermsLoLo3_eq]; rfl

theorem d2_cdfLoTable4_eq : d2_cdfTermsLoLo4 = d2_cdfLoTable 4 := by
  funext m; rw [d2_cdfTermsLoLo4_eq]; rfl

theorem d2_cdfLoTable5_eq : d2_cdfTermsLoLo5 = d2_cdfLoTable 5 := by
  funext m; rw [d2_cdfTermsLoLo5_eq]; rfl

theorem d2_cdfLoTable6_eq : d2_cdfTermsLoLo6 = d2_cdfLoTable 6 := by
  funext m; rw [d2_cdfTermsLoLo6_eq]; rfl

theorem d2_cdfLoTable7_eq : d2_cdfTermsLoLo7 = d2_cdfLoTable 7 := by
  funext m; rw [d2_cdfTermsLoLo7_eq]; rfl

theorem d2_cdfLoTable8_eq : d2_cdfTermsLoLo8 = d2_cdfLoTable 8 := by
  funext m; rw [d2_cdfTermsLoLo8_eq]; rfl

theorem d2_cdfLoTable9_eq : d2_cdfTermsLoLo9 = d2_cdfLoTable 9 := by
  funext m; rw [d2_cdfTermsLoLo9_eq]; rfl

theorem d2_cdfLoTable10_eq : d2_cdfTermsLoLo10 = d2_cdfLoTable 10 := by
  funext m; rw [d2_cdfTermsLoLo10_eq]; rfl

theorem d2_cdfLoTable11_eq : d2_cdfTermsLoLo11 = d2_cdfLoTable 11 := by
  funext m; rw [d2_cdfTermsLoLo11_eq]; rfl

theorem d2_cdfHiTableList_eq (k : ℕ) :
    (d2_cdfCertHiAt k).termsHi = d2_cdfHiTableList := by
  simp [d2_cdfCertHiAt, d2_cdfHiTableList,
    d2_cdfHiTable0_eq, d2_cdfHiTable1_eq, d2_cdfHiTable2_eq, d2_cdfHiTable3_eq,
    d2_cdfHiTable4_eq, d2_cdfHiTable5_eq, d2_cdfHiTable6_eq, d2_cdfHiTable7_eq,
    d2_cdfHiTable8_eq, d2_cdfHiTable9_eq, d2_cdfHiTable10_eq, d2_cdfHiTable11_eq]

theorem d2_cdfLoTableList_eq (k : ℕ) :
    (d2_cdfCertLoAt k).termsLo = d2_cdfLoTableList := by
  simp [d2_cdfCertLoAt, d2_cdfLoTableList,
    d2_cdfLoTable0_eq, d2_cdfLoTable1_eq, d2_cdfLoTable2_eq, d2_cdfLoTable3_eq,
    d2_cdfLoTable4_eq, d2_cdfLoTable5_eq, d2_cdfLoTable6_eq, d2_cdfLoTable7_eq,
    d2_cdfLoTable8_eq, d2_cdfLoTable9_eq, d2_cdfLoTable10_eq, d2_cdfLoTable11_eq]

/-! ## §4 The fold numerals (kernel `decide`) -/

theorem d2_cdf_foldHi22 :
    (d2_cdfFastHiList d2_D 64 d2_cdfHiTableList).getD 22 0
      = 9998736066538064846024016864436286667959 := by
  decide

theorem d2_cdf_foldHi32 :
    (d2_cdfFastHiList d2_D 64 d2_cdfHiTableList).getD 32 0
      = 10006139118861413465702146380893624175539 := by
  decide

theorem d2_cdf_foldLo22 :
    (d2_cdfFastLoList d2_D 64 d2_cdfLoTableList).getD 22 0
      = 9707619174801878445614283523350170709636 := by
  decide

theorem d2_cdf_foldLo32 :
    (d2_cdfFastLoList d2_D 64 d2_cdfLoTableList).getD 32 0
      = 9984687353446581767649666699449763005305 := by
  decide


/-! ## §5 The coarse bounds -/

/-- Unfold `pLoFast` at a grid point `k < N`. -/
theorem pLoFast_eq_of_lt (c : WeightedChiSqFastCertificate) (h : c.k < c.N) :
    c.pLoFast = 1 - (fastFhi c.D c.N c.termsHi ⟨c.k, h⟩ : ℚ) / c.D := by
  unfold WeightedChiSqFastCertificate.pLoFast
  exact dite_eq_left h

/-- Unfold `pHiFast` at a grid point `k < N`. -/
theorem pHiFast_eq_of_lt (c : WeightedChiSqFastCertificate) (h : c.k < c.N) :
    c.pHiFast = 1 - (fastFlo c.D c.N c.termsLo ⟨c.k, h⟩ : ℚ) / c.D := by
  unfold WeightedChiSqFastCertificate.pHiFast
  exact dite_eq_left h

/-- `pLoFast` at `k = 22` is at least `1/10000`. -/
theorem d2_cdf_lo22_ge : (1/10000 : ℚ) ≤ (d2_cdfCertHiAt 22).pLoFast := by
  have hp := pLoFast_eq_of_lt (d2_cdfCertHiAt 22) (by simp [d2_cdfCertHiAt])
  rw [hp]
  rw [d2_cdfHiTableList_eq]
  simp only [d2_cdfCertHiAt]
  rw [← d2_cdfFastHiList_eq_fastFhi (D := d2_D) (N := 64)
    (ps := d2_cdfHiTableList) (k := ⟨22, by norm_num⟩)]
  rw [d2_cdf_foldHi22]
  norm_num [d2_D]

/-- `pHiFast` at `k = 22` is at most `3/100`. -/
theorem d2_cdf_hi22_le : (d2_cdfCertLoAt 22).pHiFast ≤ (3/100 : ℚ) := by
  have hp := pHiFast_eq_of_lt (d2_cdfCertLoAt 22) (by simp [d2_cdfCertLoAt])
  rw [hp]
  rw [d2_cdfLoTableList_eq]
  simp only [d2_cdfCertLoAt]
  rw [← d2_cdfFastLoList_eq_fastFlo (D := d2_D) (N := 64)
    (ps := d2_cdfLoTableList) (k := ⟨22, by norm_num⟩)]
  rw [d2_cdf_foldLo22]
  norm_num [d2_D]

/-- `pHiFast` at `k = 32` is at most `2/1000`. -/
theorem d2_cdf_hi32_le : (d2_cdfCertLoAt 32).pHiFast ≤ (2/1000 : ℚ) := by
  have hp := pHiFast_eq_of_lt (d2_cdfCertLoAt 32) (by simp [d2_cdfCertLoAt])
  rw [hp]
  rw [d2_cdfLoTableList_eq]
  simp only [d2_cdfCertLoAt]
  rw [← d2_cdfFastLoList_eq_fastFlo (D := d2_D) (N := 64)
    (ps := d2_cdfLoTableList) (k := ⟨32, by norm_num⟩)]
  rw [d2_cdf_foldLo32]
  norm_num [d2_D]

/-- `pLoFast` at `k = 32` is at most `0` (the trivial lower endpoint). -/
theorem d2_cdf_lo32_le : (d2_cdfCertHiAt 32).pLoFast ≤ 0 := by
  have hp := pLoFast_eq_of_lt (d2_cdfCertHiAt 32) (by simp [d2_cdfCertHiAt])
  rw [hp]
  rw [d2_cdfHiTableList_eq]
  simp only [d2_cdfCertHiAt]
  rw [← d2_cdfFastHiList_eq_fastFhi (D := d2_D) (N := 64)
    (ps := d2_cdfHiTableList) (k := ⟨32, by norm_num⟩)]
  rw [d2_cdf_foldHi32]
  norm_num [d2_D]

/-! ## §6 The decimal bracket theorems -/

/-- **The certified decimal bracket at `k = 22` (`q = 16.5`).** -/
theorem d2_cdf_bracket22_decimals :
    (1/10000 : ℝ) ≤ d2_S.real (Set.Ioi ((22 : ℝ) * (3/4)))
      ∧ d2_S.real (Set.Ioi ((22 : ℝ) * (3/4))) ≤ (3/100 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := d2_cdf_tail_bracket_22
  have hlo22 : ((1/10000 : ℚ) : ℝ) ≤ ((d2_cdfCertHiAt 22).pLoFast : ℝ) := by
    exact_mod_cast d2_cdf_lo22_ge
  have hhi22 : ((d2_cdfCertLoAt 22).pHiFast : ℝ) ≤ ((3/100 : ℚ) : ℝ) := by
    exact_mod_cast d2_cdf_hi22_le
  constructor
  · exact le_trans (by norm_num at hlo22 ⊢; exact hlo22) hlo
  · exact hhi.trans (by norm_num at hhi22 ⊢; exact hhi22)

/-- **The certified decimal upper bracket at `k = 32` (`q = 24`).** -/
theorem d2_cdf_bracket32_decimals :
    d2_S.real (Set.Ioi ((32 : ℝ) * (3/4))) ≤ (2/1000 : ℝ) := by
  have hhi32 : ((d2_cdfCertLoAt 32).pHiFast : ℝ) ≤ ((2/1000 : ℚ) : ℝ) := by
    exact_mod_cast d2_cdf_hi32_le
  exact d2_cdf_tail_bracket_32.2.trans (by norm_num at hhi32 ⊢; exact hhi32)

end SteinGate
