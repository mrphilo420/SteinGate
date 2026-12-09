/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The general-`n` fixed-data, formal-region difference polynomial is a.e. nonzero in `s`

Plan-id: SB-SAC-B10 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** Third step toward closing `hAtomless` for `omegaBarSqD`'s toroidal-shift
bootstrap at general `n ≥ 3`. `GeneralNSliceDegreeLemma.lean` showed the `s`-difference
polynomial is nonzero *after restriction to a synthetic univariate line*
(`totalShiftLine`). This file lifts that fact to the REAL multivariate object: for fixed
data `X` and a formal region combo (per-point own-wrap `off`, per-pair comparison-wrap
`w`), the genuine `MvPolynomial (Fin d) ℝ`-in-`s` difference polynomial `totalMv` is
itself nonzero — **no synthetic line-reduction or measure-preserving change of variables
is needed**, because `mvPolynomial_ae_ne_zero_of_ne_zero_measure_fintype`
(`MvPolynomialMeasureZero.lean`) already handles the full `d`-dimensional zero-set
directly, once nonzero-ness of the `MvPolynomial` itself is known.

**The bridge.** Substituting `s = (Y,...,Y)` (every one of `totalMv`'s `d` variables
replaced by the *same* scalar `Y`) exactly recovers `totalShiftLine` (via the
"diagonal" `aeval` composition, `aeval_diag_totalMv`). Since a substitution of the zero
polynomial is always zero, `totalShiftLine ≠ 0` forces `totalMv ≠ 0`
(`totalMv_ne_zero`) — a direct contrapositive, with no new degree theory needed.
`totalMv_ae_null` then applies `mvPolynomial_ae_ne_zero_of_ne_zero_measure_fintype`
directly to conclude the formal-region zero-set `{s : eval s totalMv = 0}` is null.

**Correction from the first draft of this file.** `pairFactorAvgPolyShiftedPt`
originally omitted each point's own toroidal-wrap correction on both sides of the
substitution, so it could not actually represent `pairFactorAvg (shift(X_i,s),
shift(X_j,s))` (it modeled the *un-wrapped* `X_i + s`, `X_j + s` instead). Fixed by
threading the SAME per-point wrap `off` already used by `crossMvSum` into
`pairMvSum`/`pairFactorAvgPolyShiftedPt` (as `wI`/`wJ`), alongside the pre-existing
`w` needed internally by `pairFactorAvgPoly`'s own `max`-selection
(`reflectCoordPolyPair`) — these are genuinely different wrap patterns: `off i` is
point `i`'s own wrap relative to `s`, while `w i j` is the *pairwise comparison* wrap
between the two shifted points. `GeneralNSliceDegreeLemma.lean` needed no change, since
`pairFactorAvgLine`/`totalShiftLine` were already fully generic in the offsets.

**What this file does NOT establish.** The geometric faithfulness bridge (that the REAL
`omegaBarSqD (toroidalShiftDataset X s) - omegaBarSqD X`, on the TRUE region determined
by `X` and `s`, actually equals `eval s (totalMv off w X)` for the matching combo — this
reuses `toroidalShift_eq_on_region`/`eval_pairFactorAvgPoly`, assembled pointwise over
`n` points and `n(n-1)/2` pairs), the finite-union-of-regions argument recovering
nullity of the TRUE event `{s : omegaBarSqD (shift X s) = omegaBarSqD X}` for fixed `X`,
the Fubini/Tonelli step lifting this to the joint `(X, s)` measure, and the final
`hAtomless` wiring — all still open, scoped as explicit follow-up. -/
import SteinGate.Spatial.GeneralNSliceDegreeLemma
import SteinGate.Spatial.MvPolynomialMeasureZero

open MeasureTheory MvPolynomial SteinGate Polynomial

namespace SteinGate

/-! ### The real `MvPolynomial`-in-`s` shifted terms (`X` fixed as coefficients) -/

/-- `crossFactorAvg (shift(xVal, s))` on region `w`, as a genuine `MvPolynomial (Fin d) ℝ`
in the shift variable `s` (unlike `crossFactorAvgPolyShifted`, `xVal` is baked in as a
fixed coefficient, not a free `Fin d ⊕ Fin d` variable). -/
noncomputable def crossFactorAvgPolyShiftedPt {d : ℕ} (w : Fin d → Bool) (xVal : Fin d → ℝ) :
    MvPolynomial (Fin d) ℝ :=
  MvPolynomial.bind₁
    (fun k => X k + MvPolynomial.C (xVal k) - MvPolynomial.C (if w k then (1:ℝ) else 0))
    (crossFactorAvgPoly d)

/-- Substituting `s = (Y,...,Y)` (all coordinates the same scalar `Y`) into
`crossFactorAvgPolyShiftedPt` recovers `crossFactorAvgLine`, with the offset
`off k = [w k] - xVal k` matching `crossShiftLine`'s convention exactly. -/
theorem aeval_diag_crossFactorAvgPolyShiftedPt {d : ℕ} (w : Fin d → Bool) (xVal : Fin d → ℝ) :
    MvPolynomial.aeval (fun _ : Fin d => (Polynomial.X : Polynomial ℝ))
      (crossFactorAvgPolyShiftedPt w xVal)
      = crossFactorAvgLine (fun k => (if w k then (1:ℝ) else 0) - xVal k) := by
  unfold crossFactorAvgPolyShiftedPt crossFactorAvgLine
  rw [aeval_bind₁]
  have hfun : (fun k => (MvPolynomial.aeval (fun _ : Fin d => (Polynomial.X : Polynomial ℝ)))
        (X k + MvPolynomial.C (xVal k) - MvPolynomial.C (if w k then (1:ℝ) else 0)))
      = (fun k => Polynomial.X - Polynomial.C ((if w k then (1:ℝ) else 0) - xVal k)) := by
    funext k
    simp only [map_sub, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Polynomial.algebraMap_eq]
    ring
  rw [hfun]

/-- The unshifted `crossFactorAvg xVal`, as a constant `MvPolynomial (Fin d) ℝ`. -/
noncomputable def crossMvDiff {d : ℕ} (w : Fin d → Bool) (xVal : Fin d → ℝ) :
    MvPolynomial (Fin d) ℝ :=
  crossFactorAvgPolyShiftedPt w xVal - MvPolynomial.C (crossFactorAvg xVal)

theorem aeval_diag_crossMvDiff {d : ℕ} (w : Fin d → Bool) (xVal : Fin d → ℝ) :
    MvPolynomial.aeval (fun _ : Fin d => (Polynomial.X : Polynomial ℝ)) (crossMvDiff w xVal)
      = crossShiftLine (fun k => (if w k then (1:ℝ) else 0) - xVal k) xVal := by
  unfold crossMvDiff crossShiftLine
  rw [map_sub, aeval_diag_crossFactorAvgPolyShiftedPt, MvPolynomial.aeval_C,
    Polynomial.algebraMap_eq]

noncomputable def crossMvSum {n d : ℕ} (off : Fin n → Fin d → Bool) (X : Fin n → Fin d → ℝ) :
    MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin n, crossMvDiff (off i) (X i)

theorem aeval_diag_crossMvSum {n d : ℕ} (off : Fin n → Fin d → Bool) (X : Fin n → Fin d → ℝ) :
    MvPolynomial.aeval (fun _ : Fin d => (Polynomial.X : Polynomial ℝ)) (crossMvSum off X)
      = crossSumShiftLine (fun i k => (if off i k then (1:ℝ) else 0) - X i k) X := by
  unfold crossMvSum crossSumShiftLine
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact aeval_diag_crossMvDiff (off i) (X i)

/-! ### The pairwise shifted terms

Includes each point's own toroidal-wrap correction (`wI` for the `a`-side, `wJ` for the
`b`-side), so it correctly represents `shift(xVal, s) = xVal + s - [wI]` and
`shift(yVal, s) = yVal + s - [wJ]`, matching `crossFactorAvgPolyShiftedPt`'s convention.
`w` remains the SEPARATE wrap needed internally by `pairFactorAvgPoly`'s own
`max`-selection (`reflectCoordPolyPair`). -/

noncomputable def pairFactorAvgPolyShiftedPt {d : ℕ} (w wI wJ : Fin d → Bool)
    (xVal yVal : Fin d → ℝ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.bind₁
    (Sum.elim
      (fun k => X k + MvPolynomial.C (xVal k) - MvPolynomial.C (if wI k then (1:ℝ) else 0))
      (fun k => X k + MvPolynomial.C (yVal k) - MvPolynomial.C (if wJ k then (1:ℝ) else 0)))
    (pairFactorAvgPoly w)

theorem aeval_diag_pairFactorAvgPolyShiftedPt {d : ℕ} (w wI wJ : Fin d → Bool)
    (xVal yVal : Fin d → ℝ) :
    MvPolynomial.aeval (fun _ : Fin d => (Polynomial.X : Polynomial ℝ))
      (pairFactorAvgPolyShiftedPt w wI wJ xVal yVal)
      = pairFactorAvgLine w (fun k => (if wI k then (1:ℝ) else 0) - xVal k)
          (fun k => (if wJ k then (1:ℝ) else 0) - yVal k) := by
  unfold pairFactorAvgPolyShiftedPt pairFactorAvgLine
  rw [aeval_bind₁]
  have hfun : (fun v : Fin d ⊕ Fin d =>
        (MvPolynomial.aeval (fun _ : Fin d => (Polynomial.X : Polynomial ℝ)))
          (Sum.elim
            (fun k => X k + MvPolynomial.C (xVal k) - MvPolynomial.C (if wI k then (1:ℝ) else 0))
            (fun k => X k + MvPolynomial.C (yVal k) - MvPolynomial.C (if wJ k then (1:ℝ) else 0))
            v))
      = Sum.elim (fun k => Polynomial.X - Polynomial.C ((if wI k then (1:ℝ) else 0) - xVal k))
          (fun k => Polynomial.X - Polynomial.C ((if wJ k then (1:ℝ) else 0) - yVal k)) := by
    funext v
    cases v with
    | inl k =>
      simp only [Sum.elim_inl, map_sub, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Polynomial.algebraMap_eq]
      ring
    | inr k =>
      simp only [Sum.elim_inr, map_sub, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Polynomial.algebraMap_eq]
      ring
  rw [hfun]

noncomputable def pairMvDiff {d : ℕ} (w wI wJ : Fin d → Bool) (xVal yVal : Fin d → ℝ) :
    MvPolynomial (Fin d) ℝ :=
  pairFactorAvgPolyShiftedPt w wI wJ xVal yVal - MvPolynomial.C (pairFactorAvg xVal yVal)

theorem aeval_diag_pairMvDiff {d : ℕ} (w wI wJ : Fin d → Bool) (xVal yVal : Fin d → ℝ) :
    MvPolynomial.aeval (fun _ : Fin d => (Polynomial.X : Polynomial ℝ))
      (pairMvDiff w wI wJ xVal yVal)
      = pairShiftLine w (fun k => (if wI k then (1:ℝ) else 0) - xVal k)
          (fun k => (if wJ k then (1:ℝ) else 0) - yVal k) xVal yVal := by
  unfold pairMvDiff pairShiftLine
  rw [map_sub, aeval_diag_pairFactorAvgPolyShiftedPt, MvPolynomial.aeval_C,
    Polynomial.algebraMap_eq]

/-- Sum over ordered pairs `i < j`, using the SAME per-point wrap `off` as `crossMvSum`
(point `i`'s own toroidal wrap doesn't depend on which term it appears in). -/
noncomputable def pairMvSum {n d : ℕ} (off : Fin n → Fin d → Bool)
    (w : Fin n → Fin n → Fin d → Bool) (X : Fin n → Fin d → ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j then pairMvDiff (w i j) (off i) (off j) (X i) (X j) else 0

theorem aeval_diag_pairMvSum {n d : ℕ} (off : Fin n → Fin d → Bool)
    (w : Fin n → Fin n → Fin d → Bool) (X : Fin n → Fin d → ℝ) :
    MvPolynomial.aeval (fun _ : Fin d => (Polynomial.X : Polynomial ℝ)) (pairMvSum off w X)
      = pairSumShiftLine w
          (fun i _j k => (if off i k then (1:ℝ) else 0) - X i k)
          (fun _i j k => (if off j k then (1:ℝ) else 0) - X j k) X := by
  unfold pairMvSum pairSumShiftLine
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · rw [ite_eq_left hij, ite_eq_left hij]; exact aeval_diag_pairMvDiff (w i j) (off i) (off j) (X i) (X j)
  · rw [ite_eq_right hij, ite_eq_right hij]; simp

/-! ### The total real difference polynomial and its nonzero-ness -/

/-- The real `omegaBarSqD` shift-difference on a formal region combo `(off, w)`, as a
genuine `MvPolynomial (Fin d) ℝ` in the shift `s`. -/
noncomputable def totalMv {n d : ℕ} (off : Fin n → Fin d → Bool)
    (w : Fin n → Fin n → Fin d → Bool) (X : Fin n → Fin d → ℝ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (2 / (n : ℝ) ^ 2) * pairMvSum off w X
    - MvPolynomial.C (2 / (n : ℝ)) * crossMvSum off X

theorem aeval_diag_totalMv {n d : ℕ} (off : Fin n → Fin d → Bool)
    (w : Fin n → Fin n → Fin d → Bool) (X : Fin n → Fin d → ℝ) :
    MvPolynomial.aeval (fun _ : Fin d => (Polynomial.X : Polynomial ℝ)) (totalMv off w X)
      = totalShiftLine (fun i k => (if off i k then (1:ℝ) else 0) - X i k) w
          (fun i _j k => (if off i k then (1:ℝ) else 0) - X i k)
          (fun _i j k => (if off j k then (1:ℝ) else 0) - X j k) X := by
  unfold totalMv totalShiftLine
  rw [map_sub, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
    Polynomial.algebraMap_eq, aeval_diag_pairMvSum, aeval_diag_crossMvSum]

/-- **The real `n`-point difference polynomial, in the shift variable `s` alone, is
nonzero for `d ≥ 1`, `n ≥ 1`, ANY fixed data `X`, and ANY region combo.** Substituting
`s = (Y,...,Y)` recovers `totalShiftLine`, already known nonzero
(`totalShiftLine_ne_zero`); a zero `MvPolynomial` would substitute to `0` everywhere,
so this is a direct contrapositive — no new degree theory needed. -/
theorem totalMv_ne_zero {n d : ℕ} (hd : 0 < d) (hn : 0 < n) (off : Fin n → Fin d → Bool)
    (w : Fin n → Fin n → Fin d → Bool) (X : Fin n → Fin d → ℝ) :
    totalMv off w X ≠ 0 := by
  intro h
  apply totalShiftLine_ne_zero hd hn (fun i k => (if off i k then (1:ℝ) else 0) - X i k) w
    (fun i _j k => (if off i k then (1:ℝ) else 0) - X i k)
    (fun _i j k => (if off j k then (1:ℝ) else 0) - X j k) X
  rw [← aeval_diag_totalMv, h, map_zero]

/-- **Null zero-set of the real formal-region difference polynomial, in the shift `s`.**
Direct consequence of `totalMv_ne_zero` and
`mvPolynomial_ae_ne_zero_of_ne_zero_measure_fintype`. -/
theorem totalMv_ae_null {n d : ℕ} (hd : 0 < d) (hn : 0 < n) (off : Fin n → Fin d → Bool)
    (w : Fin n → Fin n → Fin d → Bool) (X : Fin n → Fin d → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    (Measure.pi fun _ : Fin d => μ) {s : Fin d → ℝ | MvPolynomial.eval s (totalMv off w X) = 0}
      = 0 :=
  mvPolynomial_ae_ne_zero_of_ne_zero_measure_fintype μ (Fin d) (totalMv off w X)
    (totalMv_ne_zero hd hn off w X)

end SteinGate
