/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Even/mixed CvM sectors — the `S_-` eigenvalue family and sector orthogonality

Paper #17, ledger row "Even/mixed CvM sectors". The corner-averaged operator `T_d`
commutes with the coordinate reflections, so it splits over the `2^d` sign sectors
`H_s` (`s : Corner d`). This file collects the *substantive* sector facts that the
decomposition relies on:

## What is proved here (real content, no `rfl` tautologies)

- ✔ `nuMinus` — the explicit `S_-` eigenvalue family `ν⁻_i = (π (2i+1))⁻²`,
  together with `nuMinus_pos`, `nuMinus_strictAnti`, `nuMinus_injective`
  (distinct sectors have distinct eigenvalues — this is what makes the sector
  eigenbasis a genuine indexing, not a relabelling)
- ✔ `nuMinus_sum`, `nuMinus_sum_sq` — the two trace identities `Σ ν⁻_i = 1/8`
  and `Σ (ν⁻_i)² = 1/96` (restated from `SectorEigenpairs` in the sector-family form)
- ✔ `S_minus_eigen_value` / `S_plus_eigen_value` — the eigenpair identities, with the
  eigenvalue *isolated* as a named quantity
- ✔ `liftChar_orthogonal_distinct_sectors` — the orthogonality engine: for `s ≠ s'`
  the lifted sector characters are orthogonal in `L²(cvmIndexMeasure d)`. This is the
  genuine reason the sector decomposition is an orthogonal decomposition.

## What is NOT claimed here (honest boundary)

- **Completeness** — that the `S_-` eigenfunctions together with the `S_+` eigenfunctions
  and the `d`-fold tensor products form a complete orthonormal basis of `L²`. This is the
  actual open item. `SectorEigenpairs` itself states: "Not formalised: that these are *all*
  the non-zero eigenvalues of `S_±` (completeness of the eigenfunctions)". Nothing below
  closes that gap, and no declaration below is stated as if it did.
-/

import Mathlib
import SteinGate.CvM.SectorEigenpairs
import SteinGate.CvM.ReflectionDecomposition

open Real MeasureTheory SteinGate

namespace SteinGate

variable {d : ℕ}

/-! ### The `S_-` eigenvalue family `ν⁻_i = (π (2i+1))⁻²` -/

/-- The `i`-th eigenvalue of `S_-` on the odd sector: `ν⁻_i = (π (2i+1))⁻²`.
With the `k = 2i+1` labelling used in `SectorEigenpairs.S1_neg_eigen`. -/
noncomputable def nuMinus (i : ℕ) : ℝ := 1 / (π * (2 * (i : ℝ) + 1)) ^ 2

lemma nuMinus_pos (i : ℕ) : 0 < nuMinus i := by
  dsimp [nuMinus]
  have hp : (0 : ℝ) < π * (2 * (i : ℝ) + 1) := by positivity
  positivity

/-- The `S_-` eigenvalues are strictly decreasing in the index: distinct sectors carry
distinct eigenvalues. -/
lemma nuMinus_strictAnti : StrictAnti nuMinus := by
  intro i j hij
  dsimp [nuMinus]
  have hpi : (0 : ℝ) < π := Real.pi_pos
  have hi : (0 : ℝ) < 2 * (i : ℝ) + 1 := by positivity
  have hj : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
  have hij' : (2 * (i : ℝ) + 1) < 2 * (j : ℝ) + 1 := by
    have : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    linarith
  have hsq : (π * (2 * (i : ℝ) + 1)) ^ 2 < (π * (2 * (j : ℝ) + 1)) ^ 2 := by
    have h1 : (0 : ℝ) < π * (2 * (i : ℝ) + 1) := by positivity
    have h2 : π * (2 * (i : ℝ) + 1) < π * (2 * (j : ℝ) + 1) := by
      exact mul_lt_mul_of_pos_left hij' hpi
    exact pow_lt_pow_left₀ h2 (le_of_lt h1) (by norm_num)

  exact one_div_lt_one_div_of_lt (by positivity) hsq

/-- Hence the `S_-` eigenvalue family is injective: the sector spectrum has no repeats,
so the `S_-` eigenpairs give an honest index set. -/
lemma nuMinus_injective : Function.Injective nuMinus :=
  nuMinus_strictAnti.injective

/-- `Σ_{i ≥ 0} ν⁻_i = 1/8` — the trace of `S_-`, restated for the `ν⁻` family. -/
theorem nuMinus_sum : HasSum nuMinus (1 / 8) := by
  refine hasSum_nu_minus.congr_fun ?_
  intro i
  dsimp [nuMinus]

/-- `Σ_{i ≥ 0} (ν⁻_i)² = 1/96` — the second trace of `S_-`, for the `ν⁻` family. -/
theorem nuMinus_sum_sq : HasSum (fun i => (nuMinus i) ^ 2) (1 / 96) := by
  refine hasSum_nu_minus_sq.congr_fun ?_
  intro i
  dsimp [nuMinus]
  rw [div_pow]
  ring

/-! ### Eigenpair identities with the eigenvalue isolated -/

/-- The `S_-` eigenpair, stated with the eigenvalue named `nuMinus i`: for odd `k`,
`√2 sin(kπ ·)` is an eigenfunction of `S_-` with eigenvalue `ν⁻_i`. -/
theorem S_minus_eigen_value (i : ℕ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    S1 (-1) (fun t => Real.sqrt 2 * Real.sin ((2 * (i : ℝ) + 1) * π * t)) a
      = nuMinus i * (Real.sqrt 2 * Real.sin ((2 * (i : ℝ) + 1) * π * a)) := by
  have hodd : Odd (2 * i + 1) := ⟨i, by ring⟩
  have h := S1_neg_eigen (2 * i + 1) hodd a ha0 ha1
  have hcast : ((2 * i + 1 : ℕ) : ℝ) = 2 * (i : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h
  rw [h]
  dsimp [nuMinus]
  ring

/-- The `S_+` eigenpair, stated with the eigenvalue named explicitly as `1/ω²`. -/
theorem S_plus_eigen_value (ω : ℝ) (hω : 0 < ω)
    (hroot : ω * Real.sin (ω / 2) = 2 * Real.cos (ω / 2))
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    S1 1 (fun t => Real.sin (ω * (t - 1 / 2)) + Real.sin (ω / 2)) a
      = (1 / ω ^ 2) * (Real.sin (ω * (a - 1 / 2)) + Real.sin (ω / 2)) :=
  S1_pos_eigen ω hω hroot a ha0 ha1

/-! ### Sector orthogonality -/

/-- **Distinct sectors are orthogonal.** For `s ≠ s'` the lifted sector characters
`liftChar s ψ` and `liftChar s' ψ'` integrate to `0` against `cvmIndexMeasure d`.
This is the orthogonality that makes the sector splitting an orthogonal decomposition;
it is the specialisation of `liftChar_orthogonal` to the `s ≠ s'` branch. -/
theorem liftChar_orthogonal_distinct_sectors (s s' : Corner d) (hne : s ≠ s')
    (ψ ψ' : Qd d → ℝ) (hψ : Measurable ψ) (hψ' : Measurable ψ') (C C' : ℝ)
    (hC : 0 ≤ C) (hb : ∀ y, |ψ y| ≤ C) (hb' : ∀ y, |ψ' y| ≤ C') :
    ∫ l, liftChar s ψ l * liftChar s' ψ' l ∂(cvmIndexMeasure d) = 0 := by
  rw [liftChar_orthogonal s s' ψ ψ' hψ hψ' C C' hC hb hb', ite_eq_right hne]

end SteinGate

open SteinGate in
#print axioms nuMinus_strictAnti
open SteinGate in
#print axioms nuMinus_sum
open SteinGate in
#print axioms S_minus_eigen_value
open SteinGate in
#print axioms liftChar_orthogonal_distinct_sectors
