/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The `crossFactorAvg`/`pairFactorAvg` degree/leading-coefficient lemma, general `n ≥ 3`

Plan-id: SB-SAC-B8 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** First standalone, `n`-independent step toward closing `hAtomless` for
`omegaBarSqD`'s toroidal-shift bootstrap at general `n ≥ 3` (`n = 1, 2` already closed
in `ToroidalShiftBootstrap.lean`/`ToroidalShiftN2RegionDecomposition.lean`). Restricts
`crossFactorAvgPoly d` / `pairFactorAvgPoly w` (`CrossFactorAvgPolynomial.lean`,
`PairFactorAvgPolynomial.lean`) to a shared additive-shift *line* — the substitution
`X k = Y - off k` (`crossFactorAvg` side) resp. `a k = Y - offA k`, `b k = Y - offB k`
(`pairFactorAvg` side), for a single shared univariate variable `Y` — and shows this
line-restriction has strictly higher degree on the `crossFactorAvg` side than on the
`pairFactorAvg` side, for every corner/wrap-pattern/offset choice.

**The reflection-symmetry mechanism.** `reflectCoordPoly c k = if c k then 1 - X k else
X k` has slope `±1` depending on the corner bit `c k`. `pairFactorGenPoly`'s factors use
`reflectCoordPolyPair` (via `max`, region-conditioned on the wrap pattern `w`) *linearly*
— so each factor stays degree ≤ 1 after line-restriction, with **no cancellation
argument needed** for a degree-`≤ d` bound (`pairFactorAvgLine_natDegree_le`).
`crossFactorGenPoly`'s factors instead use `reflectCoordPoly` **squared**
(`1 - (reflectCoordPoly c k)^2`); since `(±1)^2 = 1` regardless of `c k`, the
sign-cancellation that would otherwise reduce degree is destroyed, and the corner-sum's
degree-`2d` leading term survives intact (`crossFactorAvgLine_natDegree`,
`crossFactorAvgLine_leadingCoeff`). This is exactly the reflection/symmetry mechanism
behind the two-shift `n = 2` failure (a *difference* of same-sign cross terms cancels)
versus the general-`n` single-shift approach (a *sum* of same-sign cross terms across
`n` points does not cancel and dominates the bounded-degree `pairFactorAvg` contribution).

**What this file does NOT establish.** The `Fin n`-indexed generalization of the
bootstrap construction, the region-decomposition/measure-theoretic-nullity wiring, and
the final `hAtomless` closure for `n ≥ 3` — all still open, scoped as explicit follow-up. -/
import SteinGate.Spatial.CrossFactorAvgPolynomial
import SteinGate.Spatial.PairFactorAvgPolynomial

open MeasureTheory MvPolynomial SteinGate Polynomial

namespace SteinGate

/-! ### The `crossFactorAvg`-side line restriction -/

/-- The shared-shift-line restriction of `reflectCoordPoly`: substitute `X k = Y - off k`
for a single shared variable `Y`. -/
noncomputable def reflectCoordLine {d : ℕ} (c : Corner d) (off : Fin d → ℝ) (k : Fin d) :
    Polynomial ℝ :=
  if c k then Polynomial.C (1 + off k) - Polynomial.X else Polynomial.X - Polynomial.C (off k)

theorem reflectCoordLine_natDegree {d : ℕ} (c : Corner d) (off : Fin d → ℝ) (k : Fin d) :
    (reflectCoordLine c off k).natDegree = 1 := by
  unfold reflectCoordLine
  by_cases hc : c k
  · rw [ite_eq_left hc, show Polynomial.C (1 + off k) - Polynomial.X
      = -(Polynomial.X - Polynomial.C (1 + off k)) from by ring, natDegree_neg, natDegree_X_sub_C]
  · rw [ite_eq_right hc, natDegree_X_sub_C]

theorem reflectCoordLine_leadingCoeff {d : ℕ} (c : Corner d) (off : Fin d → ℝ) (k : Fin d) :
    (reflectCoordLine c off k).leadingCoeff = if c k then -1 else 1 := by
  unfold reflectCoordLine
  by_cases hc : c k
  · rw [ite_eq_left hc, ite_eq_left hc, show Polynomial.C (1 + off k) - Polynomial.X
      = -(Polynomial.X - Polynomial.C (1 + off k)) from by ring, leadingCoeff_neg,
      (monic_X_sub_C (1 + off k)).leadingCoeff]
  · rw [ite_eq_right hc, ite_eq_right hc, (monic_X_sub_C (off k)).leadingCoeff]

theorem reflectCoordLine_ne_zero {d : ℕ} (c : Corner d) (off : Fin d → ℝ) (k : Fin d) :
    reflectCoordLine c off k ≠ 0 := by
  intro h
  have := reflectCoordLine_natDegree c off k
  rw [h] at this; simp at this

theorem reflectCoordLineSq_natDegree {d : ℕ} (c : Corner d) (off : Fin d → ℝ) (k : Fin d) :
    ((reflectCoordLine c off k) ^ 2).natDegree = 2 := by
  have hlc : (reflectCoordLine c off k).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (reflectCoordLine_ne_zero c off k)
  rw [natDegree_pow' (by rw [pow_two]; exact mul_ne_zero hlc hlc), reflectCoordLine_natDegree]

theorem reflectCoordLineSq_leadingCoeff {d : ℕ} (c : Corner d) (off : Fin d → ℝ) (k : Fin d) :
    ((reflectCoordLine c off k) ^ 2).leadingCoeff = 1 := by
  have hlc : (reflectCoordLine c off k).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (reflectCoordLine_ne_zero c off k)
  rw [leadingCoeff_pow' (by rw [pow_two]; exact mul_ne_zero hlc hlc), reflectCoordLine_leadingCoeff]
  by_cases hc : c k <;> simp [hc]

/-- `1 - reflectCoordLine²` has degree 2 and leading coefficient `-1`, for ANY corner `c`
— the sign-cancellation available for the unsquared `reflectCoordLine` (its leading
coefficient depends on `c k`) is destroyed by squaring. -/
theorem oneSubSq_natDegree {d : ℕ} (c : Corner d) (off : Fin d → ℝ) (k : Fin d) :
    (1 - (reflectCoordLine c off k) ^ 2).natDegree = 2 := by
  rw [show (1 : Polynomial ℝ) - (reflectCoordLine c off k) ^ 2
      = -((reflectCoordLine c off k) ^ 2 - 1) from by ring, natDegree_neg]
  rw [natDegree_sub_eq_left_of_natDegree_lt]
  · exact reflectCoordLineSq_natDegree c off k
  · rw [reflectCoordLineSq_natDegree]; simp

theorem oneSubSq_leadingCoeff {d : ℕ} (c : Corner d) (off : Fin d → ℝ) (k : Fin d) :
    (1 - (reflectCoordLine c off k) ^ 2).leadingCoeff = -1 := by
  rw [show (1 : Polynomial ℝ) - (reflectCoordLine c off k) ^ 2
      = -((reflectCoordLine c off k) ^ 2 - 1) from by ring, leadingCoeff_neg]
  rw [show (reflectCoordLine c off k) ^ 2 - 1
      = (reflectCoordLine c off k) ^ 2 + (-1 : Polynomial ℝ) from by ring]
  have hsqne : (reflectCoordLine c off k) ^ 2 ≠ 0 := pow_ne_zero 2 (reflectCoordLine_ne_zero c off k)
  have hdeg2 : (reflectCoordLine c off k ^ 2).degree = 2 := by
    rw [degree_eq_natDegree hsqne, reflectCoordLineSq_natDegree]
    rfl
  rw [leadingCoeff_add_of_degree_lt']
  · rw [reflectCoordLineSq_leadingCoeff]
  · rw [hdeg2]
    simp

/-- The shared-shift-line restriction of `crossFactorGenPoly`. -/
noncomputable def crossFactorGenLine {d : ℕ} (c : Corner d) (off : Fin d → ℝ) : Polynomial ℝ :=
  ∏ k : Fin d, (Polynomial.C (1 / 2 : ℝ) * (1 - (reflectCoordLine c off k) ^ 2))

theorem crossFactorGenLine_factor_ne_zero {d : ℕ} (c : Corner d) (off : Fin d → ℝ) (k : Fin d) :
    (Polynomial.C (1 / 2 : ℝ) * (1 - (reflectCoordLine c off k) ^ 2)) ≠ 0 := by
  apply mul_ne_zero
  · simp
  · intro h
    have := oneSubSq_natDegree c off k
    rw [h] at this
    simp at this

theorem crossFactorGenLine_natDegree {d : ℕ} (c : Corner d) (off : Fin d → ℝ) :
    (crossFactorGenLine c off).natDegree = 2 * d := by
  unfold crossFactorGenLine
  rw [natDegree_prod _ _ (fun k _ => crossFactorGenLine_factor_ne_zero c off k)]
  have : ∀ k : Fin d, (Polynomial.C (1 / 2 : ℝ) * (1 - (reflectCoordLine c off k) ^ 2)).natDegree
      = 2 := by
    intro k
    rw [natDegree_C_mul (by norm_num : (1 / 2 : ℝ) ≠ 0), oneSubSq_natDegree]
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem crossFactorGenLine_leadingCoeff {d : ℕ} (c : Corner d) (off : Fin d → ℝ) :
    (crossFactorGenLine c off).leadingCoeff = (-1 / 2 : ℝ) ^ d := by
  unfold crossFactorGenLine
  rw [leadingCoeff_prod]
  have : ∀ k : Fin d, (Polynomial.C (1 / 2 : ℝ) * (1 - (reflectCoordLine c off k) ^ 2)).leadingCoeff
      = (-1 / 2 : ℝ) := by
    intro k
    rw [leadingCoeff_mul, leadingCoeff_C, oneSubSq_leadingCoeff]
    ring
  simp_rw [this]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem crossFactorGenLine_ne_zero {d : ℕ} (c : Corner d) (off : Fin d → ℝ) :
    crossFactorGenLine c off ≠ 0 := by
  unfold crossFactorGenLine
  rw [Finset.prod_ne_zero_iff]
  intro k _
  exact crossFactorGenLine_factor_ne_zero c off k

/-- The corner-sum of `crossFactorGenLine`, i.e. the (un-normalized) line restriction
of `crossFactorAvgPoly`. -/
noncomputable def crossFactorSumLine (d : ℕ) (off : Fin d → ℝ) : Polynomial ℝ :=
  ∑ c : Corner d, crossFactorGenLine c off

/-- **Corner-averaging does not cancel the top-degree term.** Every corner `c` contributes
the same leading coefficient `(-1/2)^d` at degree `2d`; summing over all `2^d` corners
multiplies this by `2^d`, giving a nonzero coefficient `(-1)^d` at degree `2d`. -/
theorem crossFactorSumLine_coeff_top (d : ℕ) (off : Fin d → ℝ) :
    (crossFactorSumLine d off).coeff (2 * d) = (-1 : ℝ) ^ d := by
  unfold crossFactorSumLine
  rw [finsetSum_coeff]
  have : ∀ c : Corner d, (crossFactorGenLine c off).coeff (2 * d)
      = (crossFactorGenLine c off).leadingCoeff := by
    intro c; unfold leadingCoeff; rw [crossFactorGenLine_natDegree]
  simp_rw [this, crossFactorGenLine_leadingCoeff]
  have hcard : Fintype.card (Corner d) = 2 ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  push_cast
  rw [show (-1 / 2 : ℝ) = (-1) * (1 / 2) from by ring, mul_pow, ← mul_assoc,
    show (2 : ℝ) ^ d * (-1 : ℝ) ^ d = (-1 : ℝ) ^ d * (2 : ℝ) ^ d from by ring, mul_assoc,
    show (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d = 1 from by rw [← mul_pow]; norm_num]
  ring

theorem crossFactorSumLine_natDegree (d : ℕ) (off : Fin d → ℝ) :
    (crossFactorSumLine d off).natDegree = 2 * d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold crossFactorSumLine
    apply natDegree_sum_le_of_forall_le
    intro c _
    rw [crossFactorGenLine_natDegree]
  · rw [crossFactorSumLine_coeff_top]
    exact pow_ne_zero d (by norm_num)

theorem crossFactorSumLine_leadingCoeff (d : ℕ) (off : Fin d → ℝ) :
    (crossFactorSumLine d off).leadingCoeff = (-1 : ℝ) ^ d := by
  unfold leadingCoeff
  rw [crossFactorSumLine_natDegree, crossFactorSumLine_coeff_top]

/-- The shared-shift-line restriction of the real `crossFactorAvgPoly`, via `aeval`. -/
noncomputable def crossFactorAvgLine {d : ℕ} (off : Fin d → ℝ) : Polynomial ℝ :=
  MvPolynomial.aeval (fun k : Fin d => Polynomial.X - Polynomial.C (off k)) (crossFactorAvgPoly d)

theorem aeval_reflectCoordPoly_eq_line {d : ℕ} (c : Corner d) (off : Fin d → ℝ) (k : Fin d) :
    MvPolynomial.aeval (fun k : Fin d => Polynomial.X - Polynomial.C (off k)) (reflectCoordPoly c k)
      = reflectCoordLine c off k := by
  unfold reflectCoordPoly reflectCoordLine
  by_cases hc : c k
  · rw [ite_eq_left hc, ite_eq_left hc, map_sub, map_one, MvPolynomial.aeval_X, map_add, map_one]
    ring
  · rw [ite_eq_right hc, ite_eq_right hc, MvPolynomial.aeval_X]

theorem aeval_crossFactorGenPoly_eq_line {d : ℕ} (c : Corner d) (off : Fin d → ℝ) :
    MvPolynomial.aeval (fun k : Fin d => Polynomial.X - Polynomial.C (off k)) (crossFactorGenPoly c)
      = crossFactorGenLine c off := by
  unfold crossFactorGenPoly crossFactorGenLine
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro k _
  rw [map_mul, map_sub, map_one, map_pow, aeval_reflectCoordPoly_eq_line, MvPolynomial.aeval_C,
    Polynomial.algebraMap_eq]

/-- **Faithfulness**: `crossFactorAvgLine` really is `crossFactorAvgPoly` restricted to
the shared-shift line, expressed via the hand-built `crossFactorSumLine`. -/
theorem crossFactorAvgLine_eq {d : ℕ} (off : Fin d → ℝ) :
    crossFactorAvgLine off = Polynomial.C (1 / (2 : ℝ) ^ d) * crossFactorSumLine d off := by
  unfold crossFactorAvgLine crossFactorAvgPoly crossFactorSumLine
  rw [map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  exact aeval_crossFactorGenPoly_eq_line c off

/-- `crossFactorAvgLine off` has degree exactly `2 * d`, for ANY offset pattern `off`. -/
theorem crossFactorAvgLine_natDegree {d : ℕ} (off : Fin d → ℝ) :
    (crossFactorAvgLine off).natDegree = 2 * d := by
  rw [crossFactorAvgLine_eq, natDegree_C_mul (by positivity : (1 / (2 : ℝ) ^ d) ≠ 0),
    crossFactorSumLine_natDegree]

theorem crossFactorAvgLine_leadingCoeff {d : ℕ} (off : Fin d → ℝ) :
    (crossFactorAvgLine off).leadingCoeff = (-1 : ℝ) ^ d / 2 ^ d := by
  rw [crossFactorAvgLine_eq, leadingCoeff_mul, leadingCoeff_C, crossFactorSumLine_leadingCoeff]
  ring

theorem crossFactorAvgLine_ne_zero {d : ℕ} (off : Fin d → ℝ) : crossFactorAvgLine off ≠ 0 := by
  intro h
  have := crossFactorAvgLine_leadingCoeff (d := d) off
  rw [h] at this
  simp at this
  exact absurd this (by positivity)

/-! ### The `pairFactorAvg`-side line restriction -/

/-- The shared-shift-line restriction of `reflectCoordPolyPair`: substitute
`a k = Y - offA k`, `b k = Y - offB k` for a single shared variable `Y`. -/
noncomputable def pairReflectLine {d : ℕ} (c : Corner d) (w : Fin d → Bool)
    (offA offB : Fin d → ℝ) (k : Fin d) : Polynomial ℝ :=
  if (w k) = (c k)
  then (if c k then 1 - (Polynomial.X - Polynomial.C (offB k))
      else Polynomial.X - Polynomial.C (offB k))
  else (if c k then 1 - (Polynomial.X - Polynomial.C (offA k))
      else Polynomial.X - Polynomial.C (offA k))

/-- Each of `pairFactorGenPoly`'s factors uses `reflectCoordPolyPair` linearly (never
squared, unlike `crossFactorGenPoly`), so it stays degree ≤ 1 after line-restriction —
no cancellation argument needed. -/
theorem pairReflectLine_natDegree_le {d : ℕ} (c : Corner d) (w : Fin d → Bool)
    (offA offB : Fin d → ℝ) (k : Fin d) :
    (pairReflectLine c w offA offB k).natDegree ≤ 1 := by
  unfold pairReflectLine
  by_cases hcw : w k = c k
  · by_cases hc : c k
    · rw [ite_eq_left hcw, ite_eq_left hc,
        show (1 : Polynomial ℝ) - (Polynomial.X - Polynomial.C (offB k))
          = -(Polynomial.X - Polynomial.C (1 + offB k)) from by
            rw [map_add, map_one]; ring, natDegree_neg]
      exact (natDegree_X_sub_C _).le
    · rw [ite_eq_left hcw, ite_eq_right hc]
      exact (natDegree_X_sub_C _).le
  · by_cases hc : c k
    · rw [ite_eq_right hcw, ite_eq_left hc,
        show (1 : Polynomial ℝ) - (Polynomial.X - Polynomial.C (offA k))
          = -(Polynomial.X - Polynomial.C (1 + offA k)) from by
            rw [map_add, map_one]; ring, natDegree_neg]
      exact (natDegree_X_sub_C _).le
    · rw [ite_eq_right hcw, ite_eq_right hc]
      exact (natDegree_X_sub_C _).le

/-- The shared-shift-line restriction of `pairFactorGenPoly`. -/
noncomputable def pairFactorGenLine {d : ℕ} (c : Corner d) (w : Fin d → Bool)
    (offA offB : Fin d → ℝ) : Polynomial ℝ :=
  ∏ k : Fin d, (1 - pairReflectLine c w offA offB k)

/-- **Crude degree bound.** `pairFactorGenLine`'s degree is at most `d`, for ANY corner `c`
and ANY wrap pattern `w`. -/
theorem pairFactorGenLine_natDegree_le {d : ℕ} (c : Corner d) (w : Fin d → Bool)
    (offA offB : Fin d → ℝ) :
    (pairFactorGenLine c w offA offB).natDegree ≤ d := by
  unfold pairFactorGenLine
  calc (∏ k : Fin d, (1 - pairReflectLine c w offA offB k)).natDegree
      ≤ ∑ k : Fin d, (1 - pairReflectLine c w offA offB k).natDegree :=
        natDegree_prod_le _ _
    _ ≤ ∑ _k : Fin d, 1 := by
        apply Finset.sum_le_sum
        intro k _
        calc (1 - pairReflectLine c w offA offB k).natDegree
            ≤ max (1 : Polynomial ℝ).natDegree (pairReflectLine c w offA offB k).natDegree :=
              natDegree_sub_le _ _
          _ ≤ 1 := by
              rw [natDegree_one]
              exact max_le (by norm_num) (pairReflectLine_natDegree_le c w offA offB k)
    _ = d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- The shared-shift-line restriction of the real `pairFactorAvgPoly`, via `aeval`. -/
noncomputable def pairFactorAvgLine {d : ℕ} (w : Fin d → Bool)
    (offA offB : Fin d → ℝ) : Polynomial ℝ :=
  MvPolynomial.aeval
    (Sum.elim (fun k : Fin d => Polynomial.X - Polynomial.C (offA k))
      (fun k : Fin d => Polynomial.X - Polynomial.C (offB k))) (pairFactorAvgPoly w)

theorem aeval_reflectCoordPolyPair_eq_line {d : ℕ} (c : Corner d) (w : Fin d → Bool)
    (offA offB : Fin d → ℝ) (k : Fin d) :
    MvPolynomial.aeval
      (Sum.elim (fun k : Fin d => Polynomial.X - Polynomial.C (offA k))
        (fun k : Fin d => Polynomial.X - Polynomial.C (offB k))) (reflectCoordPolyPair c w k)
      = pairReflectLine c w offA offB k := by
  unfold reflectCoordPolyPair pairReflectLine
  by_cases hcw : w k = c k
  · by_cases hc : c k
    · rw [ite_eq_left hcw, ite_eq_left hcw, ite_eq_left hc, ite_eq_left hc, map_sub, map_one, MvPolynomial.aeval_X]
      rfl
    · rw [ite_eq_left hcw, ite_eq_left hcw, ite_eq_right hc, ite_eq_right hc, MvPolynomial.aeval_X]
      rfl
  · by_cases hc : c k
    · rw [ite_eq_right hcw, ite_eq_right hcw, ite_eq_left hc, ite_eq_left hc, map_sub, map_one, MvPolynomial.aeval_X]
      rfl
    · rw [ite_eq_right hcw, ite_eq_right hcw, ite_eq_right hc, ite_eq_right hc, MvPolynomial.aeval_X]
      rfl

theorem aeval_pairFactorGenPoly_eq_line {d : ℕ} (c : Corner d) (w : Fin d → Bool)
    (offA offB : Fin d → ℝ) :
    MvPolynomial.aeval
      (Sum.elim (fun k : Fin d => Polynomial.X - Polynomial.C (offA k))
        (fun k : Fin d => Polynomial.X - Polynomial.C (offB k))) (pairFactorGenPoly c w)
      = pairFactorGenLine c w offA offB := by
  unfold pairFactorGenPoly pairFactorGenLine
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro k _
  rw [map_sub, map_one, aeval_reflectCoordPolyPair_eq_line]

/-- **Faithfulness**: `pairFactorAvgLine` really is `pairFactorAvgPoly` restricted to the
shared-shift line, expressed via the hand-built `pairFactorGenLine`. -/
theorem pairFactorAvgLine_eq {d : ℕ} (w : Fin d → Bool) (offA offB : Fin d → ℝ) :
    pairFactorAvgLine w offA offB
      = Polynomial.C (1 / 2 ^ d : ℝ) * ∑ c : Corner d, pairFactorGenLine c w offA offB := by
  unfold pairFactorAvgLine pairFactorAvgPoly
  rw [map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  exact aeval_pairFactorGenPoly_eq_line c w offA offB

/-- **The `pairFactorAvg`-side half of the degree/leading-coefficient lemma.**
`pairFactorAvgLine`'s degree is at most `d`, for ANY wrap pattern `w` and ANY offset
pair `(offA, offB)`. Combined with `crossFactorAvgLine_natDegree` (degree exactly `2d`),
`crossFactorAvgLine` strictly dominates `pairFactorAvgLine` in degree whenever `d ≥ 1`. -/
theorem pairFactorAvgLine_natDegree_le {d : ℕ} (w : Fin d → Bool) (offA offB : Fin d → ℝ) :
    (pairFactorAvgLine w offA offB).natDegree ≤ d := by
  rw [pairFactorAvgLine_eq]
  calc (Polynomial.C (1 / 2 ^ d : ℝ) * ∑ c : Corner d, pairFactorGenLine c w offA offB).natDegree
      ≤ (∑ c : Corner d, pairFactorGenLine c w offA offB).natDegree := by
        rcases eq_or_ne (1 / (2 : ℝ) ^ d) 0 with h | h
        · rw [h]; simp
        · rw [natDegree_C_mul h]
    _ ≤ d := by
        apply natDegree_sum_le_of_forall_le
        intro c _
        exact pairFactorGenLine_natDegree_le c w offA offB

end SteinGate
