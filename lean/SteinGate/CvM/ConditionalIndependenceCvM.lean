/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-CVM-CI: a stratified (conditional) independence CvM statistic (candidate)

**Purpose.** `docs/cvm_test_family_scope.md` lists "conditional-independence CvM"
(null: `X ⟂ Y | Z`; missing: conditional CvM limit, kernel/weighting choice,
calibration; size XL) as a candidate test family. This file formalizes the first,
purely algebraic slice of that family: given a finite stratification `σ` — the
cells of a discrete conditioning variable `Z` — compute the ordinary bivariate
independence statistic `bkrStat` *inside each cell* and add the results.

**Positioning.** It consumes `CvM/BivariateIndependenceCvM.lean` (`bkrStat`,
`bkrStat_nonneg`, `bkrStat_eq_zero_of_product_ranks`) and
`CvM/BivariateIndependenceCvMBounded.lean` (`bkrStat_le_one_div_sixteen`), and
nothing else. It hands downstream a named objective for a conditional test: any
later null law, bootstrap or asymptotic study has a concrete stratified
functional to target.

**What this is not.** `conditionalBkrStat` is a *stratified sum of per-stratum,
unconditional* independence statistics. It is not a fully conditional CvM test:

* the conditioning mechanism is reduced to a fixed finite stratum index `σ`; how
  a conditioning variable `Z` is estimated, discretized or smoothed is not
  modelled;
* no weighting of strata (by cell probability, kernel weight, or otherwise) is
  applied, so the statistic scales linearly with the number of strata;
* the null hypothesis `X ⟂ Y | Z` is not stated as a probability statement at
  all — only the deterministic product-rank condition of
  `bkrStat_eq_zero_of_product_ranks` is transported stratum by stratum;
* no null law, no asymptotic distribution and no calibration (critical values,
  permutation/bootstrap scheme) is claimed.

## Roadmap

- ✔ `conditionalBkrStat` — sum of the per-stratum `bkrStat`s
- ✔ `conditionalBkrStat_nonneg` — nonnegative
- ✔ `conditionalBkrStat_congr` — depends only on the pointwise values of `X`, `Y`
- ✔ `conditionalBkrStat_unit` — a one-cell stratification is exactly `bkrStat`
- ✔ `conditionalBkrStat_le_card_mul_one_div_sixteen` — the `1/16` bound, summed
- ✔ `conditionalBkrStat_const_strata` — constant strata multiply by the cell count
- ✔ `conditionalBkrStat_eq_zero_of_product_ranks` — per-stratum product ranks give zero
- ✔ `bkrStat_ex_stratum` / `conditionalBkrStat_example_two_strata` — a concrete,
  non-vacuous two-stratum value
- ⏳ the null `X ⟂ Y | Z` as a probability statement, stratum weights, and the
  conditional empirical process — separate modelling work, not owned here
- ⏳ null law, bootstrap and calibration — separate proof and modelling work
- ✗ a full conditional CvM limit theorem — not formalized; the classical theory
  needs a conditional empirical-process Donsker theorem that this library does
  not have
-/
import Mathlib
import SteinGate.CvM.BivariateIndependenceCvM
import SteinGate.CvM.BivariateIndependenceCvMBounded

namespace SteinGate

open Finset

/-! ## The stratified statistic -/

/-- **The stratified (conditional) independence CvM statistic.** For a finite
stratification `σ` (the cells of a discrete conditioning variable), sum the
bivariate independence statistic `bkrStat` computed *within* each cell from the
cell-`s` observations `X s`, `Y s : Fin n → Unit → ℝ`.

This is a sum, not an average: it scales with the number of cells and applies no
cell-probability weights. See the module docstring for the precise boundary
between this algebraic slice and a genuine conditional test. -/
noncomputable def conditionalBkrStat {σ : Type*} [Fintype σ] {n : ℕ}
    (X Y : σ → Fin n → Unit → ℝ) : ℝ :=
  ∑ z : σ, bkrStat (X z) (Y z) (Finset.univ : Finset (Fin n)) ()

/-! ## Basic properties -/

/-- **Nonnegativity.** A sum of nonnegative per-stratum statistics is
nonnegative; no hypothesis on `X`, `Y` or the stratification. -/
theorem conditionalBkrStat_nonneg {σ : Type*} [Fintype σ] {n : ℕ}
    (X Y : σ → Fin n → Unit → ℝ) : 0 ≤ conditionalBkrStat X Y := by
  unfold conditionalBkrStat
  exact Finset.sum_nonneg fun z _ => bkrStat_nonneg (X z) (Y z) _ ()

/-- **Congruence.** The statistic depends only on the pointwise values of `X`
and `Y`, not on how those functions are presented. -/
theorem conditionalBkrStat_congr {σ : Type*} [Fintype σ] {n : ℕ}
    {X X' Y Y' : σ → Fin n → Unit → ℝ}
    (hX : ∀ z i ω, X z i ω = X' z i ω)
    (hY : ∀ z i ω, Y z i ω = Y' z i ω) :
    conditionalBkrStat X Y = conditionalBkrStat X' Y' := by
  unfold conditionalBkrStat
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [show X z = X' z from funext fun i => funext fun ω => hX z i ω,
    show Y z = Y' z from funext fun i => funext fun ω => hY z i ω]

/-- **One-cell reduction.** With a single stratum (`σ = Unit`) the stratified
statistic is exactly the ordinary bivariate independence statistic on that cell.
This is the consistency check tying the definition back to `bkrStat`. -/
theorem conditionalBkrStat_unit {n : ℕ} (X Y : Unit → Fin n → Unit → ℝ) :
    conditionalBkrStat X Y
      = bkrStat (X ()) (Y ()) (Finset.univ : Finset (Fin n)) () := by
  unfold conditionalBkrStat
  exact Fintype.sum_unique _

/-! ## The uniform bound, summed over strata -/

/-- **The `1/16` per-cell bound, summed.** Every stratum contributes at most
`1/16` (`bkrStat_le_one_div_sixteen`), so a stratification with `|σ|` cells is
bounded by `|σ| / 16`. Deterministic: no probabilistic hypothesis. -/
theorem conditionalBkrStat_le_card_mul_one_div_sixteen {σ : Type*} [Fintype σ]
    {n : ℕ} (X Y : σ → Fin n → Unit → ℝ) :
    conditionalBkrStat X Y ≤ (Fintype.card σ : ℝ) * (1 / 16 : ℝ) := by
  unfold conditionalBkrStat
  calc
    ∑ z : σ, bkrStat (X z) (Y z) (Finset.univ : Finset (Fin n)) ()
        ≤ ∑ _z : σ, (1 / 16 : ℝ) :=
      Finset.sum_le_sum fun z _ =>
        bkrStat_le_one_div_sixteen (X z) (Y z) (Finset.univ : Finset (Fin n)) ()
    _ = (Fintype.card σ : ℝ) * (1 / 16 : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Constant strata scale linearly.** If every cell carries the same pair of
fields, the stratified statistic is the cell count times the single-cell
statistic. This records explicitly that no averaging or weighting is applied. -/
theorem conditionalBkrStat_const_strata {σ : Type*} [Fintype σ] {n : ℕ}
    (X Y : Fin n → Unit → ℝ) :
    conditionalBkrStat (fun _ : σ => X) (fun _ : σ => Y)
      = (Fintype.card σ : ℝ) * bkrStat X Y (Finset.univ : Finset (Fin n)) () := by
  unfold conditionalBkrStat
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ## A null-like regression check: per-stratum product ranks -/

/-- **Per-stratum product ranks give a zero stratified statistic.** If, in every
stratum, the joint and marginal rank counts satisfy the discrete
"independence-like" relation `n · N_k = R_k · S_k` at every sample point, then
each per-stratum `bkrStat` vanishes (`bkrStat_eq_zero_of_product_ranks`) and so
does their sum. This is the deterministic shadow of the conditional null
`X ⟂ Y | Z`; it is not the null itself. -/
theorem conditionalBkrStat_eq_zero_of_product_ranks {σ : Type*} [Fintype σ]
    {n : ℕ} (X Y : σ → Fin n → Unit → ℝ)
    (hprod : ∀ z (k : Fin n),
      ((Finset.univ : Finset (Fin n)).card : ℝ)
          * (jointRankCount (X z) (Y z) (Finset.univ : Finset (Fin n)) k () : ℝ)
        = (rankCountX (X z) (Finset.univ : Finset (Fin n)) k () : ℝ)
          * (rankCountY (Y z) (Finset.univ : Finset (Fin n)) k () : ℝ)) :
    conditionalBkrStat X Y = 0 := by
  unfold conditionalBkrStat
  refine Finset.sum_eq_zero fun z _ => ?_
  exact bkrStat_eq_zero_of_product_ranks (X z) (Y z) (Finset.univ : Finset (Fin n)) ()
    (fun k _ => hprod z k)

/-! ## A concrete two-stratum example -/

/-- The `X` field of an `n = 3` cell: `X = (1, 2, 3)`, the same in both cells. -/
private def exX : Fin 2 → Fin 3 → Unit → ℝ := fun _ a _ => (a.val : ℝ) + 1

/-- The `Y` field of an `n = 3` cell: `Y = (3, 1, 2)`, the same in both cells.
This is the same genuinely non-degenerate pattern as `bkrStat_n3_example`, whose
value is `1/243`. -/
private def exY : Fin 2 → Fin 3 → Unit → ℝ := fun _ a _ =>
  if a.val = 0 then 3 else if a.val = 1 then 1 else 2

/-- **Each `n = 3` cell contributes `1/243`**, recomputed from the raw
definition rather than cited from `bkrStat_n3_example`. -/
theorem bkrStat_ex_stratum (z : Fin 2) :
    bkrStat (exX z) (exY z) (Finset.univ : Finset (Fin 3)) () = 1 / 243 := by
  unfold bkrStat jointEdf margEdfX margEdfY exX exY
  simp only [Fin.sum_univ_three]
  norm_num

/-- **The two-stratum example is non-vacuous**: both cells carry the same
`n = 3` pattern, so the stratified statistic is exactly `2/243`, twice
`1/243` — confirming the sum (not average) semantics on a concrete instance. -/
theorem conditionalBkrStat_example_two_strata : conditionalBkrStat exX exY = 2 / 243 := by
  unfold conditionalBkrStat
  trans ∑ _z : Fin 2, (1 / 243 : ℝ)
  · exact Finset.sum_congr rfl fun z _ => bkrStat_ex_stratum z
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

end SteinGate
