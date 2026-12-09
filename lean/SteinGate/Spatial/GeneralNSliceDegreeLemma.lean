/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The general-`n` fixed-data, vary-shift slice difference polynomial has degree `2d`

Plan-id: SB-SAC-B9 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** Second step toward closing `hAtomless` for `omegaBarSqD`'s toroidal-shift
bootstrap at general `n ≥ 3`. `GeneralNDegreeLemma.lean` compared `crossFactorAvgLine`
(degree `2d`) against `pairFactorAvgLine` (degree `≤ d`) along a *shared* shift line —
but that comparison cannot directly certify the shifted-vs-unshifted `crossFactorAvg`
*difference* is nonzero, because both sides have the *same* leading coefficient
`(-1)^d/2^d` (independent of the offset), so a naive degree argument risks leading-term
cancellation. This is exactly why `ToroidalShiftRegionDecomposition.lean`'s `n = 1`
`diffPoly_ne_zero` uses an explicit witness point rather than a degree argument.

**The fix: slice the other way.** Fubini/Tonelli the joint `(X, s)` measure as `∫_X ∫_s`
instead of pointwise — i.e. **fix the entire dataset `X : Fin n → Fin d → ℝ`ᵢarbitrarily
and vary only the shift `s`**. Then `crossFactorAvg (X i)` (the *unshifted* term) is a
genuine real *constant*, not a competing degree-`2d` polynomial, so subtracting it from
`crossFactorAvgLine off` (the *shifted* term, restricted to the synthetic line
`s k = Z - off k`) cannot cancel the leading term: `crossShiftLine`'s degree stays
exactly `2d` (`crossShiftLine_natDegree`). Summing over `n` points (`crossSumShiftLine`)
keeps the same leading coefficient `n · (-1)^d / 2^d ≠ 0`, since all `n` copies share
the *same* sign (no offset-dependence in the leading coefficient at all — this reuses
`crossFactorAvgLine_leadingCoeff` unchanged). The analogous `pairFactorAvg`-side sum
over the (at most) `n(n-1)/2` pairs stays degree `≤ d < 2d`
(`pairSumShiftLine_natDegree_le`), so it can never cancel the dominant cross term.
`totalShiftLine_ne_zero` assembles both into the full `omegaBarSqD`-difference
polynomial (in the single synthetic variable `Z`) and shows it is degree `2d ≠ 0` for
`n ≥ 1`, `d ≥ 1`, ANY fixed `X`, and ANY region combo — no witness search needed, since
degree domination now holds uniformly.

**What this file does NOT establish.** The geometric faithfulness bridge (that the
*real* `omegaBarSqD (toroidalShiftDataset X s) - omegaBarSqD X`, restricted to a genuine
wrap/comparison region and to the synthetic line, actually equals `totalShiftLine`), the
null-set / Tonelli composition recovering nullity in the full `(X, s)` space, and the
final `hAtomless` wiring — all still open, scoped as explicit follow-up. -/
import SteinGate.Spatial.GeneralNDegreeLemma
import SteinGate.CvM.GeneralDCvMOmegaBarComputingFormula

open MeasureTheory MvPolynomial SteinGate Polynomial

namespace SteinGate

/-! ### One point's shifted-minus-unshifted contribution -/

/-- One point's contribution: `crossFactorAvgLine off` (shifted, along the synthetic
line `s k = Z - off k`) minus the FIXED constant `crossFactorAvg xVal` (unshifted,
genuinely independent of `Z` since `xVal` is a fixed data point, not a variable). -/
noncomputable def crossShiftLine {d : ℕ} (off : Fin d → ℝ) (xVal : Fin d → ℝ) : Polynomial ℝ :=
  crossFactorAvgLine off - Polynomial.C (crossFactorAvg xVal)

/-- Subtracting a genuine constant does not change degree, since `crossFactorAvgLine`'s
degree `2d` is positive for `d ≥ 1`. -/
theorem crossShiftLine_natDegree {d : ℕ} (hd : 0 < d) (off xVal : Fin d → ℝ) :
    (crossShiftLine off xVal).natDegree = 2 * d := by
  unfold crossShiftLine
  rw [sub_eq_add_neg]
  have hlt : (-(Polynomial.C (crossFactorAvg xVal)) : Polynomial ℝ).natDegree
      < (crossFactorAvgLine off).natDegree := by
    rw [natDegree_neg, natDegree_C, crossFactorAvgLine_natDegree]; omega
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, crossFactorAvgLine_natDegree]

theorem crossShiftLine_leadingCoeff {d : ℕ} (hd : 0 < d) (off xVal : Fin d → ℝ) :
    (crossShiftLine off xVal).leadingCoeff = (-1 : ℝ) ^ d / 2 ^ d := by
  unfold crossShiftLine
  rw [sub_eq_add_neg]
  have hdeg : (Polynomial.C (crossFactorAvg xVal) : Polynomial ℝ).degree
      < (crossFactorAvgLine off).degree := by
    rw [degree_eq_natDegree (crossFactorAvgLine_ne_zero off), crossFactorAvgLine_natDegree]
    calc (Polynomial.C (crossFactorAvg xVal) : Polynomial ℝ).degree ≤ 0 := degree_C_le
      _ < (2 * d : ℕ) := by exact_mod_cast (by omega : (0:ℕ) < 2 * d)
  rw [leadingCoeff_add_of_degree_lt']
  · exact crossFactorAvgLine_leadingCoeff off
  · rwa [degree_neg]

theorem crossShiftLine_ne_zero {d : ℕ} (hd : 0 < d) (off xVal : Fin d → ℝ) :
    crossShiftLine off xVal ≠ 0 := by
  intro h
  have := crossShiftLine_natDegree hd off xVal
  rw [h] at this; simp at this; omega

/-- Analogous constant-subtracted `pairFactorAvgLine` term; the crude degree bound is
unaffected by subtracting a constant. -/
noncomputable def pairShiftLine {d : ℕ} (w : Fin d → Bool) (offA offB xVal yVal : Fin d → ℝ) :
    Polynomial ℝ :=
  pairFactorAvgLine w offA offB - Polynomial.C (pairFactorAvg xVal yVal)

theorem pairShiftLine_natDegree_le {d : ℕ} (w : Fin d → Bool) (offA offB xVal yVal : Fin d → ℝ) :
    (pairShiftLine w offA offB xVal yVal).natDegree ≤ d := by
  unfold pairShiftLine
  calc (pairFactorAvgLine w offA offB - Polynomial.C (pairFactorAvg xVal yVal)).natDegree
      ≤ max (pairFactorAvgLine w offA offB).natDegree
          (Polynomial.C (pairFactorAvg xVal yVal) : Polynomial ℝ).natDegree :=
        natDegree_sub_le _ _
    _ ≤ d := by
        apply max_le (pairFactorAvgLine_natDegree_le w offA offB)
        rw [natDegree_C]; omega

/-! ### The `n`-point sums -/

/-- `crossSum` accumulates `n` copies of `crossShiftLine`, each of IDENTICAL degree
`2d` and leading coefficient `(-1)^d/2^d` (regardless of the point's own data or
region), so the sum's top-degree coefficient is `n · (-1)^d/2^d ≠ 0`. -/
noncomputable def crossSumShiftLine {n d : ℕ} (off : Fin n → Fin d → ℝ)
    (X : Fin n → Fin d → ℝ) : Polynomial ℝ :=
  ∑ i : Fin n, crossShiftLine (off i) (X i)

theorem crossSumShiftLine_coeff_top {n d : ℕ} (hd : 0 < d) (off : Fin n → Fin d → ℝ)
    (X : Fin n → Fin d → ℝ) :
    (crossSumShiftLine off X).coeff (2 * d) = (n : ℝ) * ((-1 : ℝ) ^ d / 2 ^ d) := by
  unfold crossSumShiftLine
  rw [finsetSum_coeff]
  have : ∀ i : Fin n, (crossShiftLine (off i) (X i)).coeff (2 * d)
      = (crossShiftLine (off i) (X i)).leadingCoeff := by
    intro i; unfold leadingCoeff; rw [crossShiftLine_natDegree hd]
  simp_rw [this, crossShiftLine_leadingCoeff hd]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem crossSumShiftLine_natDegree {n d : ℕ} (hd : 0 < d) (hn : 0 < n)
    (off : Fin n → Fin d → ℝ) (X : Fin n → Fin d → ℝ) :
    (crossSumShiftLine off X).natDegree = 2 * d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold crossSumShiftLine
    apply natDegree_sum_le_of_forall_le
    intro i _
    rw [crossShiftLine_natDegree hd]
  · rw [crossSumShiftLine_coeff_top hd]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h2 : ((-1:ℝ)^d / 2^d) ≠ 0 := by positivity
    exact mul_ne_zero hn' h2

/-- `pairSum` accumulates finitely many `pairShiftLine` terms (one per ordered pair
`i < j`), each of degree `≤ d`, so the sum stays `≤ d`. -/
noncomputable def pairSumShiftLine {n d : ℕ} (w : Fin n → Fin n → Fin d → Bool)
    (offA offB : Fin n → Fin n → Fin d → ℝ) (X : Fin n → Fin d → ℝ) : Polynomial ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j then pairShiftLine (w i j) (offA i j) (offB i j) (X i) (X j) else 0

theorem pairSumShiftLine_natDegree_le {n d : ℕ} (w : Fin n → Fin n → Fin d → Bool)
    (offA offB : Fin n → Fin n → Fin d → ℝ) (X : Fin n → Fin d → ℝ) :
    (pairSumShiftLine w offA offB X).natDegree ≤ d := by
  unfold pairSumShiftLine
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  by_cases hij : i < j
  · rw [ite_eq_left hij]; exact pairShiftLine_natDegree_le (w i j) (offA i j) (offB i j) (X i) (X j)
  · rw [ite_eq_right hij]; simp

/-! ### The total slice-in-`Z` difference polynomial -/

/-- **The `n`-point, fixed-`X`, line-restricted `omegaBarSqD` difference.** Combines
`crossSumShiftLine` (degree `2d`, dominant) with `pairSumShiftLine` (degree `≤ d`,
subdominant), weighted by `omegaBarSqD_computing_formula`'s exact coefficients
`2/n` and `2/n²`. -/
noncomputable def totalShiftLine {n d : ℕ} (off : Fin n → Fin d → ℝ)
    (w : Fin n → Fin n → Fin d → Bool) (offA offB : Fin n → Fin n → Fin d → ℝ)
    (X : Fin n → Fin d → ℝ) : Polynomial ℝ :=
  Polynomial.C (2 / (n : ℝ) ^ 2) * pairSumShiftLine w offA offB X
    - Polynomial.C (2 / (n : ℝ)) * crossSumShiftLine off X

/-- **The total slice-in-`Z` difference polynomial has degree exactly `2d`, hence is
nonzero, for `n ≥ 1`, `d ≥ 1`, ANY fixed data `X`, and ANY region combo
(`off`/`w`/`offA`/`offB`).** The `crossSumShiftLine` term is never cancelled by
`pairSumShiftLine`, since `d < 2 * d` for `d ≥ 1`. -/
theorem totalShiftLine_natDegree {n d : ℕ} (hd : 0 < d) (hn : 0 < n)
    (off : Fin n → Fin d → ℝ) (w : Fin n → Fin n → Fin d → Bool)
    (offA offB : Fin n → Fin n → Fin d → ℝ) (X : Fin n → Fin d → ℝ) :
    (totalShiftLine off w offA offB X).natDegree = 2 * d := by
  unfold totalShiftLine
  have hn2 : (2 / (n : ℝ) ≠ 0) := by positivity
  rw [sub_eq_add_neg]
  have hlt : (Polynomial.C (2 / (n:ℝ)^2) * pairSumShiftLine w offA offB X).natDegree
      < (-(Polynomial.C (2 / (n:ℝ)) * crossSumShiftLine off X)).natDegree := by
    rw [natDegree_neg, natDegree_C_mul hn2, crossSumShiftLine_natDegree hd hn]
    have hn2' : (2 / (n : ℝ) ^ 2 ≠ 0) := by positivity
    calc (Polynomial.C (2 / (n:ℝ)^2) * pairSumShiftLine w offA offB X).natDegree
        ≤ (pairSumShiftLine w offA offB X).natDegree := by rw [natDegree_C_mul hn2']
      _ ≤ d := pairSumShiftLine_natDegree_le w offA offB X
      _ < 2 * d := by omega
  rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_neg, natDegree_C_mul hn2,
    crossSumShiftLine_natDegree hd hn]

theorem totalShiftLine_ne_zero {n d : ℕ} (hd : 0 < d) (hn : 0 < n)
    (off : Fin n → Fin d → ℝ) (w : Fin n → Fin n → Fin d → Bool)
    (offA offB : Fin n → Fin n → Fin d → ℝ) (X : Fin n → Fin d → ℝ) :
    totalShiftLine off w offA offB X ≠ 0 := by
  intro h
  have := totalShiftLine_natDegree hd hn off w offA offB X
  rw [h] at this; simp at this; omega

end SteinGate
