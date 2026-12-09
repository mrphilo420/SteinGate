/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-CVM-COP: copula goodness-of-fit Cramér–von Mises functional (candidate)

**Purpose.** `docs/cvm_test_family_scope.md` lists "copula goodness-of-fit CvM"
(null: a parametric copula fits; missing: estimated-parameter CvM limit,
parametric bootstrap, boundary behaviour; size L) as a candidate test family.
This file formalizes the first, purely *functional* slice of that family: the
squared `L²` distance between the empirical CDF of a sample in the unit cube
and a candidate copula CDF, integrated over the cube.

**Positioning.** It consumes `CvM/GeneralDCvM.lean` (`Corner`, `edf`, `unitCube`,
`zimmermanAvg`, `cvmAtCorner`) and nothing else. The lower-corner instance
`copulaCvm` is the honest slice: it compares `edf (lowerCorner d) X`, the
ordinary joint empirical CDF `x ↦ n⁻¹ #{i : X i ≤ x}`, with an arbitrary
candidate `C : (Fin d → ℝ) → ℝ`, and it *specializes* to the existing
`cvmAtCorner` at the independence copula `cornerCdf (lowerCorner d)` (the
uniform-product null), which is recorded as `copulaCvm_uniform` /
`copulaCvmAtCorner_cornerCdf`. Downstream this gives a named objective for a
simulation study and a target for a future limit theory.

**What this file does NOT claim.**

* No asymptotic null law under estimated parameters. The classical copula GOF
  limit theory (parametric bootstrap, empirical-copula process, boundary
  behaviour near the corners) is open; passim `docs/cvm_test_family_scope.md`.
* No parametric bootstrap and no calibration.
* No corner-oriented copula. `copulaCvmAtCorner` is defined for every corner
  `c`, but the *theoretical* argument `C` is not transformed: the corner
  functional compares a corner-oriented `edf c X` with the plain `C`. The
  survival/inclusion–exclusion transform `C_c` that would make the `2^d`-corner
  average a genuine copula statistic is not formalized here, so `omegaBarSqDCopula`
  is a symmetrized discrepancy, not the corner-oriented copula statistic.
* No rank transform / empirical copula: `edf` is the raw CDF of the sample, not
  the pseudo-observation CDF used when the margins are estimated.
* No computing formula, no consistency, no power statement.

## Roadmap

- ✔ `lowerCorner` — the all-`false` corner (the ordinary lower-left corner)
- ✔ `copulaCvmAtCorner` — per-corner squared `L²` discrepancy against `C`
- ✔ `copulaCvm` — the lower-corner functional (the honest GOF slice)
- ✔ `omegaBarSqDCopula` — the `2^d`-corner average (see the corner caveat above)
- ✔ `copulaCvmAtCorner_nonneg` — nonnegative
- ✔ `copulaCvm_nonneg` — nonnegative
- ✔ `omegaBarSqDCopula_nonneg` — nonnegative
- ✔ `copulaCvmAtCorner_cornerCdf` — at `C = cornerCdf c` it is `cvmAtCorner c`
- ✔ `copulaCvm_uniform` — at the uniform-product copula it is the lower-corner
  `cvmAtCorner`
- ✔ `cornerCdf_lowerCorner` — the uniform-product copula is `x ↦ ∏ k, x k`
- ✔ `copulaCvm_zero` — agreement with the EDF on the cube gives zero
- ✔ `copulaCvm_congr` — the functional only sees `C` restricted to the cube
- ⏳ `copulaCornerTransform` — inclusion–exclusion corner transform of `C`
  (needed for a genuine corner-oriented copula statistic)
- ⏳ estimated-parameter CvM limit, parametric bootstrap, calibration — separate
  modelling/proof work, not owned by this file
- ✗ asymptotic null law and rank-transform empirical-copula process — not
  formalized here

Status markers: `✔` formalized and building clean, `✗` deliberately not
formalized, `⏳` pending (a downstream file owns it).
-/
import Mathlib
import SteinGate.CvM.GeneralDCvM

open MeasureTheory

namespace SteinGate

/-- The all-`false` corner of `[0,1]^d`: the ordinary lower-left origin, where
    `cornerLe (lowerCorner d) a x` reduces to `a ≤ x` coordinatewise. -/
def lowerCorner (d : ℕ) : Corner d := fun _ => false

@[simp] theorem lowerCorner_apply (d : ℕ) (k : Fin d) : lowerCorner d k = false := rfl

/-- The corner-`c`-oriented copula goodness-of-fit functional: the squared `L²`
    distance between the corner-`c` empirical CDF and a candidate copula CDF
    `C`, integrated over the unit cube.

    `C` is an arbitrary function `(Fin d → ℝ) → ℝ`; the copula axioms
    (groundedness, uniform margins, monotonicity, continuity) are *not* enforced
    by the definition and are not used by any theorem in this file. -/
noncomputable def copulaCvmAtCorner {d n : ℕ} (c : Corner d)
    (C : (Fin d → ℝ) → ℝ) (X : Fin n → Fin d → ℝ) : ℝ :=
  ∫ x in unitCube d, (edf c X x - C x) ^ 2

/-- The lower-corner copula goodness-of-fit CvM functional: the honest slice.
    It compares the ordinary joint empirical CDF with the candidate `C`. -/
noncomputable def copulaCvm {d n : ℕ} (C : (Fin d → ℝ) → ℝ)
    (X : Fin n → Fin d → ℝ) : ℝ :=
  copulaCvmAtCorner (lowerCorner d) C X

/-- The naive `2^d`-corner average of the copula functional, mirroring
    `omegaBarSqD`.

    **Caveat.** This averages `copulaCvmAtCorner c C X` over the corners but
    keeps the *same* `C` in every term. A genuine corner-oriented copula
    statistic would replace `C` by its corner transform `C_c` (an
    inclusion–exclusion/survival transform of `C`), which is not defined here.
    Hence this is a symmetrized discrepancy, not the corner-oriented copula
    statistic; `copulaCvm` is the honest lower-corner slice. -/
noncomputable def omegaBarSqDCopula {d n : ℕ} (C : (Fin d → ℝ) → ℝ)
    (X : Fin n → Fin d → ℝ) : ℝ :=
  zimmermanAvg (fun c => copulaCvmAtCorner c C X)

/-- The per-corner copula functional is nonnegative. -/
theorem copulaCvmAtCorner_nonneg {d n : ℕ} (c : Corner d)
    (C : (Fin d → ℝ) → ℝ) (X : Fin n → Fin d → ℝ) :
    0 ≤ copulaCvmAtCorner c C X := by
  unfold copulaCvmAtCorner
  exact MeasureTheory.integral_nonneg (fun x => sq_nonneg _)

/-- The lower-corner copula functional is nonnegative. -/
theorem copulaCvm_nonneg {d n : ℕ} (C : (Fin d → ℝ) → ℝ)
    (X : Fin n → Fin d → ℝ) :
    0 ≤ copulaCvm C X :=
  copulaCvmAtCorner_nonneg (lowerCorner d) C X

/-- The corner-averaged copula functional is nonnegative. -/
theorem omegaBarSqDCopula_nonneg {d n : ℕ} (C : (Fin d → ℝ) → ℝ)
    (X : Fin n → Fin d → ℝ) :
    0 ≤ omegaBarSqDCopula C X := by
  unfold omegaBarSqDCopula zimmermanAvg
  apply div_nonneg
  · exact Finset.sum_nonneg (fun c _ => copulaCvmAtCorner_nonneg c C X)
  · positivity

/-- At the uniform-product CDF `cornerCdf c`, the corner-`c` copula functional
    is exactly the existing general-d corner functional `cvmAtCorner c X`.
    This is the bridge to `CvM/GeneralDCvM.lean`. -/
theorem copulaCvmAtCorner_cornerCdf {d n : ℕ} (c : Corner d)
    (X : Fin n → Fin d → ℝ) :
    copulaCvmAtCorner c (cornerCdf c) X = cvmAtCorner c X := rfl

/-- At the uniform-product copula, the lower-corner copula functional is the
    lower-corner general-d functional. In particular the whole machinery built
    around `cvmAtCorner (lowerCorner d)` applies to this null. -/
theorem copulaCvm_uniform {d n : ℕ} (X : Fin n → Fin d → ℝ) :
    copulaCvm (cornerCdf (lowerCorner d)) X = cvmAtCorner (lowerCorner d) X :=
  copulaCvmAtCorner_cornerCdf (lowerCorner d) X

/-- The uniform-product copula at the lower corner is `x ↦ ∏ k, x k`: the
    independence copula with Uniform([0,1]) margins. -/
theorem cornerCdf_lowerCorner {d : ℕ} (x : Fin d → ℝ) :
    cornerCdf (lowerCorner d) x = ∏ k : Fin d, x k := by
  simp [cornerCdf]

/-- If the candidate `C` agrees with the empirical CDF on the unit cube, the
    lower-corner functional vanishes. -/
theorem copulaCvm_zero {d n : ℕ} (C : (Fin d → ℝ) → ℝ)
    (X : Fin n → Fin d → ℝ)
    (h : ∀ x ∈ unitCube d, C x = edf (lowerCorner d) X x) :
    copulaCvm C X = 0 := by
  unfold copulaCvm copulaCvmAtCorner
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero ?_
  intro x hx
  rw [h x hx]
  ring

/-- The unit cube is measurable. -/
theorem measurableSet_unitCube (d : ℕ) : MeasurableSet (unitCube d) := by
  unfold unitCube
  exact MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)

/-- The lower-corner copula functional only sees `C` restricted to the unit
    cube: two candidates that agree there give the same statistic. -/
theorem copulaCvm_congr {d n : ℕ} {C C' : (Fin d → ℝ) → ℝ}
    (X : Fin n → Fin d → ℝ) (h : ∀ x ∈ unitCube d, C x = C' x) :
    copulaCvm C X = copulaCvm C' X := by
  unfold copulaCvm copulaCvmAtCorner
  apply MeasureTheory.setIntegral_congr_fun (measurableSet_unitCube d)
  intro x hx
  change (edf (lowerCorner d) X x - C x) ^ 2
      = (edf (lowerCorner d) X x - C' x) ^ 2
  rw [h x hx]

end SteinGate
