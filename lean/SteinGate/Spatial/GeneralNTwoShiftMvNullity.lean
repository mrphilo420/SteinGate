/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The general-`n` two-shift difference polynomial, algebraic core

Plan-id: SB-SAC-B14 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** First step toward closing `hAtomless` for the `(c₁.succ, c₂.succ)` pair
family (`c₁ ≠ c₂`, comparing two DIFFERENT shifted replicates against each other,
neither the base) at general `n ≥ 3` — the remaining half of the general-`n`
`hAtomless` obligation not covered by `GeneralNHAtomlessWiring.lean`'s `(0, c.succ)`
family. At `n = 1`, this pairing required an entire separate 700-line file
(`ToroidalShiftTwoShiftRegionDecomposition.lean`) with its own witness-based argument,
since the naive two-shift witness technique doesn't scale (documented there).

**Why this generalizes almost for free.** `crossShiftLine off xVal :=
crossFactorAvgLine off - C (crossFactorAvg xVal)` (`GeneralNSliceDegreeLemma.lean`) was
ALREADY fully general in `xVal` — the degree-domination argument
(`totalShiftLine_ne_zero`) never assumed `xVal` was the SAME point being formally
shifted by `off`; it only needed `xVal` to be SOME fixed real vector. This means the
"fix the whole dataset, vary the shift" trick that solved the `(0, c.succ)` case
generalizes directly to the two-shift case: fix `X` and `s₂`, and compare
`omegaBarSqD (shift X s₁)` against `omegaBarSqD (shift X s₂)` by treating
`Y i := toroidalShift (X i) s₂` (a genuine CONSTANT once `X, s₂` are fixed) as the base
— exactly the role `X i` played in `GeneralNMvNullity.lean`'s `totalMv`. The `Diff2`
family below is the corresponding generalization: `crossMvDiff2 w xVal baseVal`
separates the "point being formally shifted by `s₁`" role (`xVal`, still `X i`) from
the "subtracted base constant" role (`baseVal`, now `Y i` instead of `X i`) — and its
`aeval`-diagonal connecting theorem lands EXACTLY on the unmodified `crossShiftLine`,
so `GeneralNSliceDegreeLemma.lean` needs zero changes.

**What this file does NOT establish.** The geometric faithfulness bridge for the
two-shift comparison, the double-Tonelli lift to the joint `(X, s₁, s₂)` measure, and
the final `hAtomless` wiring for `(c₁.succ, c₂.succ)` — all still open, scoped as
explicit follow-up. -/
import SteinGate.Spatial.GeneralNMvNullity

open MeasureTheory MvPolynomial SteinGate Polynomial

namespace SteinGate

/-! ### Two-shift `Diff2` family: separates "point being shifted by `s₁`" (`xVal`) from
"base constant" (`baseVal`, e.g. `shift(X_i, s₂)` for a FIXED `s₂`). -/

noncomputable def crossMvDiff2 {d : ℕ} (w : Fin d → Bool) (xVal baseVal : Fin d → ℝ) :
    MvPolynomial (Fin d) ℝ :=
  crossFactorAvgPolyShiftedPt w xVal - MvPolynomial.C (crossFactorAvg baseVal)

theorem aeval_diag_crossMvDiff2 {d : ℕ} (w : Fin d → Bool) (xVal baseVal : Fin d → ℝ) :
    MvPolynomial.aeval (fun _ : Fin d => (Polynomial.X : Polynomial ℝ))
      (crossMvDiff2 w xVal baseVal)
      = crossShiftLine (fun k => (if w k then (1:ℝ) else 0) - xVal k) baseVal := by
  unfold crossMvDiff2 crossShiftLine
  rw [map_sub, aeval_diag_crossFactorAvgPolyShiftedPt, MvPolynomial.aeval_C,
    Polynomial.algebraMap_eq]

noncomputable def crossMvSum2 {n d : ℕ} (off : Fin n → Fin d → Bool)
    (X base : Fin n → Fin d → ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin n, crossMvDiff2 (off i) (X i) (base i)

theorem aeval_diag_crossMvSum2 {n d : ℕ} (off : Fin n → Fin d → Bool)
    (X base : Fin n → Fin d → ℝ) :
    MvPolynomial.aeval (fun _ : Fin d => (Polynomial.X : Polynomial ℝ)) (crossMvSum2 off X base)
      = crossSumShiftLine (fun i k => (if off i k then (1:ℝ) else 0) - X i k) base := by
  unfold crossMvSum2 crossSumShiftLine
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact aeval_diag_crossMvDiff2 (off i) (X i) (base i)

noncomputable def pairMvDiff2 {d : ℕ} (w wI wJ : Fin d → Bool)
    (xVal yVal baseX baseY : Fin d → ℝ) : MvPolynomial (Fin d) ℝ :=
  pairFactorAvgPolyShiftedPt w wI wJ xVal yVal - MvPolynomial.C (pairFactorAvg baseX baseY)

theorem aeval_diag_pairMvDiff2 {d : ℕ} (w wI wJ : Fin d → Bool)
    (xVal yVal baseX baseY : Fin d → ℝ) :
    MvPolynomial.aeval (fun _ : Fin d => (Polynomial.X : Polynomial ℝ))
      (pairMvDiff2 w wI wJ xVal yVal baseX baseY)
      = pairShiftLine w (fun k => (if wI k then (1:ℝ) else 0) - xVal k)
          (fun k => (if wJ k then (1:ℝ) else 0) - yVal k) baseX baseY := by
  unfold pairMvDiff2 pairShiftLine
  rw [map_sub, aeval_diag_pairFactorAvgPolyShiftedPt, MvPolynomial.aeval_C,
    Polynomial.algebraMap_eq]

/-- Sum over ordered pairs `i < j`. -/
noncomputable def pairMvSum2 {n d : ℕ} (off : Fin n → Fin d → Bool)
    (w : Fin n → Fin n → Fin d → Bool) (X base : Fin n → Fin d → ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j then pairMvDiff2 (w i j) (off i) (off j) (X i) (X j) (base i) (base j) else 0

theorem aeval_diag_pairMvSum2 {n d : ℕ} (off : Fin n → Fin d → Bool)
    (w : Fin n → Fin n → Fin d → Bool) (X base : Fin n → Fin d → ℝ) :
    MvPolynomial.aeval (fun _ : Fin d => (Polynomial.X : Polynomial ℝ)) (pairMvSum2 off w X base)
      = pairSumShiftLine w
          (fun i _j k => (if off i k then (1:ℝ) else 0) - X i k)
          (fun _i j k => (if off j k then (1:ℝ) else 0) - X j k) base := by
  unfold pairMvSum2 pairSumShiftLine
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · rw [ite_eq_left hij, ite_eq_left hij]
    exact aeval_diag_pairMvDiff2 (w i j) (off i) (off j) (X i) (X j) (base i) (base j)
  · rw [ite_eq_right hij, ite_eq_right hij]; simp

/-! ### The total two-shift difference polynomial and its nonzero-ness -/

/-- The real `omegaBarSqD` two-shift difference on a formal region combo `(off, w)`, as
a genuine `MvPolynomial (Fin d) ℝ` in the `s₁`-shift, with `base` (e.g.
`fun i => toroidalShift (X i) s₂`) as the fixed constant subtracted. -/
noncomputable def totalMv2 {n d : ℕ} (off : Fin n → Fin d → Bool)
    (w : Fin n → Fin n → Fin d → Bool) (X base : Fin n → Fin d → ℝ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (2 / (n : ℝ) ^ 2) * pairMvSum2 off w X base
    - MvPolynomial.C (2 / (n : ℝ)) * crossMvSum2 off X base

theorem aeval_diag_totalMv2 {n d : ℕ} (off : Fin n → Fin d → Bool)
    (w : Fin n → Fin n → Fin d → Bool) (X base : Fin n → Fin d → ℝ) :
    MvPolynomial.aeval (fun _ : Fin d => (Polynomial.X : Polynomial ℝ)) (totalMv2 off w X base)
      = totalShiftLine (fun i k => (if off i k then (1:ℝ) else 0) - X i k) w
          (fun i _j k => (if off i k then (1:ℝ) else 0) - X i k)
          (fun _i j k => (if off j k then (1:ℝ) else 0) - X j k) base := by
  unfold totalMv2 totalShiftLine
  rw [map_sub, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
    Polynomial.algebraMap_eq, aeval_diag_pairMvSum2, aeval_diag_crossMvSum2]

/-- **The real two-shift difference polynomial, in the shift variable `s₁` alone, is
nonzero for `d ≥ 1`, `n ≥ 1`, ANY fixed data `X`, ANY fixed base `base`, and ANY
region combo.** Substituting `s₁ = (Y,...,Y)` recovers `totalShiftLine`, already known
nonzero (`totalShiftLine_ne_zero`) — no new degree theory needed, since `base` plays
exactly the role `X` (the un-shifted dataset) played in `GeneralNMvNullity.lean`'s
`totalMv`. -/
theorem totalMv2_ne_zero {n d : ℕ} (hd : 0 < d) (hn : 0 < n) (off : Fin n → Fin d → Bool)
    (w : Fin n → Fin n → Fin d → Bool) (X base : Fin n → Fin d → ℝ) :
    totalMv2 off w X base ≠ 0 := by
  intro h
  apply totalShiftLine_ne_zero hd hn (fun i k => (if off i k then (1:ℝ) else 0) - X i k) w
    (fun i _j k => (if off i k then (1:ℝ) else 0) - X i k)
    (fun _i j k => (if off j k then (1:ℝ) else 0) - X j k) base
  rw [← aeval_diag_totalMv2, h, map_zero]

theorem totalMv2_ae_null {n d : ℕ} (hd : 0 < d) (hn : 0 < n) (off : Fin n → Fin d → Bool)
    (w : Fin n → Fin n → Fin d → Bool) (X base : Fin n → Fin d → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    (Measure.pi fun _ : Fin d => μ)
      {s : Fin d → ℝ | MvPolynomial.eval s (totalMv2 off w X base) = 0} = 0 :=
  mvPolynomial_ae_ne_zero_of_ne_zero_measure_fintype μ (Fin d) (totalMv2 off w X base)
    (totalMv2_ne_zero hd hn off w X base)

end SteinGate
