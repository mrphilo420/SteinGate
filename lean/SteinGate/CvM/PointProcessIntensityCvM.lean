/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-CVM-PP: point-process intensity Cramér–von Mises statistic via the PIT (candidate)

**Purpose.** A first formal slice of a Cramér–von Mises goodness-of-fit test for the
intensity of a one-dimensional point process, built on the probability-integral-transform
(PIT) reduction: if `Λ` is the cumulative intensity (compensator) of the process along the
observation window, the transformed points `Λ (X i)` should look like a uniform sample on
`[0,1]`. Composing that transform with the corner-oriented CvM functional of
`CvM/GeneralDCvM.lean` gives a statistic that reuses the entire verified CvM chain instead of
requiring a new residual-process construction.

**Positioning.** This is the "Point-process intensity CvM" candidate row of the table in
`docs/cvm_test_family_scope.md`, where the missing pieces are listed as "residual/PIT
transform for point processes; CvM limit for the residual process; calibration". This file
supplies only the first, purely definitional layer of that list: the PIT map, the transformed
sample, the per-corner functional, the corner average, and the two structural sanity facts
(nonnegativity, and agreement with `cvmAtCorner`/`omegaBarSqD` when `Λ = id`, i.e. the
unit-rate uniform case).

**What this file explicitly does NOT claim.** This is the PIT statistic only.

* No Poisson-process null law. `Λ` is an arbitrary `ℝ → ℝ` here; nothing assumes it is
  nondecreasing, continuous, or a compensator with `Λ (-∞) = 0`, `Λ ∞ = 1`. The statement
  "the PIT values of a Poisson process with compensator `Λ` are iid `Uniform (0,1)`" is a
  theorem about a measure on configurations, and it is not proved here.
* No fitted-intensity estimation. In practice `Λ` is estimated from the same points, and the
  estimated-parameter CvM limit is a different (and harder) object than the fixed-`Λ` one.
* No calibration: no null distribution, no critical value, no size or power statement, and
  no consistent-test claim. Even with `Λ` known, the sampling law of
  `omegaBarSqDIntensity Λ X` under the Poisson null is not computed here.
* No point-process / empirical-process bridge: the PIT map is applied to a `Fin n`-indexed
  tuple of real coordinates; the passage from a random configuration (a `Sigma`-type of
  counts and points, as in `CvM/PoissonPointProcess.lean`) to such a tuple is not part of
  this file.

## Roadmap

- ✔ `intensityPit` — the PIT value `Λ t` of a point at `t` (definition; no hypotheses on `Λ`)
- ✔ `pitPointSample` — coordinatewise PIT of a one-dimensional point sample
- ✔ `intensityCvmAtCorner` — per-corner CvM functional of the PIT sample against the
  uniform corner CDF
- ✔ `omegaBarSqDIntensity` — corner-averaged (`zimmermanAvg`) PIT statistic
- ✔ `intensityCvmAtCorner_nonneg` — the per-corner PIT functional is nonnegative
- ✔ `omegaBarSqDIntensity_nonneg` — the averaged PIT statistic is nonnegative
- ✔ `pitPointSample_id` — with `Λ = id` the PIT sample is the original sample
- ✔ `intensityCvmAtCorner_id` — with `Λ = id` the functional is `cvmAtCorner`
- ✔ `omegaBarSqDIntensity_id` — with `Λ = id` the statistic is `omegaBarSqD`
- ⏳ PIT correctness under a Poisson null (compensator hypotheses, transformed points iid
  uniform) — owned by the point-process side, not by this file
- ⏳ residual/PIT transform for a genuinely random configuration of unknown count — same
- ⏳ estimated-intensity (`Λ` fitted) version and its CvM limit — open
- ⏳ null law, critical value, and calibration of `omegaBarSqDIntensity` — open
- ✗ asymptotic null law, consistency, and power — deliberately not claimed here; each needs
  its own covariance kernel and empirical-process argument, as noted in
  `docs/cvm_test_family_scope.md`
-/
import Mathlib
import SteinGate.CvM.GeneralDCvM

open MeasureTheory

namespace SteinGate

/-- The probability-integral-transform value of a point at time `t`, for a cumulative
    intensity (compensator) `Λ`: literally `Λ t`. `Λ` is the *cumulative* intensity, not the
    intensity density; under a Poisson null with compensator `Λ` normalized to `1` on the
    observation window, the values `Λ (X i)` should be uniform on `[0,1]`.

    No monotonicity, continuity or normalization hypothesis is imposed here: this is the
    raw transform, and the hypotheses that make it a PIT belong to the null-law work. -/
def intensityPit (Λ : ℝ → ℝ) (t : ℝ) : ℝ := Λ t

/-- The PIT-transformed one-dimensional point sample: apply `intensityPit Λ` to the single
    coordinate of every point. The `Fin 1` coordinate is kept so that the result has the
    same shape as the input expected by `edf` and `cvmAtCorner`. -/
def pitPointSample {n : ℕ} (Λ : ℝ → ℝ) (X : Fin n → Fin 1 → ℝ) : Fin n → Fin 1 → ℝ :=
  fun i _ => Λ (X i 0)

/-- The per-corner Cramér–von Mises functional of the PIT-transformed sample: the squared
    `L²` distance, over the unit interval, between the corner-oriented empirical CDF of the
    transformed points and the uniform corner CDF. -/
noncomputable def intensityCvmAtCorner {n : ℕ} (c : Corner 1) (Λ : ℝ → ℝ)
    (X : Fin n → Fin 1 → ℝ) : ℝ :=
  ∫ x in unitCube 1, (edf c (pitPointSample Λ X) x - cornerCdf c x) ^ 2

/-- The origin-invariant PIT CvM statistic: the average of `intensityCvmAtCorner` over the
    `2^1` corners of the unit interval, i.e. `zimmermanAvg` applied to the per-corner PIT
    functional. -/
noncomputable def omegaBarSqDIntensity {n : ℕ} (Λ : ℝ → ℝ)
    (X : Fin n → Fin 1 → ℝ) : ℝ :=
  zimmermanAvg (fun c => intensityCvmAtCorner c Λ X)

/-- The per-corner PIT functional is nonnegative: it is the integral of a square. -/
theorem intensityCvmAtCorner_nonneg {n : ℕ} (c : Corner 1) (Λ : ℝ → ℝ)
    (X : Fin n → Fin 1 → ℝ) :
    0 ≤ intensityCvmAtCorner c Λ X := by
  unfold intensityCvmAtCorner
  exact integral_nonneg (fun x => sq_nonneg _)

/-- The averaged PIT statistic is nonnegative: an average of nonnegative corner
    functionals. -/
theorem omegaBarSqDIntensity_nonneg {n : ℕ} (Λ : ℝ → ℝ) (X : Fin n → Fin 1 → ℝ) :
    0 ≤ omegaBarSqDIntensity Λ X := by
  unfold omegaBarSqDIntensity zimmermanAvg
  apply div_nonneg
  · exact Finset.sum_nonneg (fun c _ => intensityCvmAtCorner_nonneg c Λ X)
  · positivity

/-- With `Λ = id` the PIT transform is the identity on a one-dimensional sample: the only
    index of `Fin 1` is `0`, so `fun _ => id (X i 0)` is `X i`. -/
theorem pitPointSample_id {n : ℕ} (X : Fin n → Fin 1 → ℝ) :
    pitPointSample id X = X := by
  funext i j
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  rfl

/-- With `Λ = id` the per-corner PIT functional is the ordinary corner CvM functional: the
    unit-rate uniform case, where the PIT does nothing. -/
theorem intensityCvmAtCorner_id {n : ℕ} (c : Corner 1) (X : Fin n → Fin 1 → ℝ) :
    intensityCvmAtCorner c id X = cvmAtCorner c X := by
  unfold intensityCvmAtCorner cvmAtCorner
  rw [pitPointSample_id]

/-- With `Λ = id` the corner-averaged PIT statistic is the ordinary origin-invariant CvM
    statistic `omegaBarSqD`. This is the sanity check tying the PIT construction to the
    verified CSR statistic in the no-transformation case. -/
theorem omegaBarSqDIntensity_id {n : ℕ} (X : Fin n → Fin 1 → ℝ) :
    omegaBarSqDIntensity id X = omegaBarSqD X := by
  unfold omegaBarSqDIntensity omegaBarSqD zimmermanAvg
  rw [funext (fun c => intensityCvmAtCorner_id c X)]

end SteinGate
