/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The Two-Corner Karhunen–Loève Building Block (d = 1)

This file formalizes the explicit eigenpair of the *two-corner-averaged* covariance kernel
`CvMCov` restricted to a single coordinate — the building block that Limitation 2
("exact Karhunen–Loève eigen-basis closed forms for `d ≥ 3`") needs.

Reuses the classical single-corner Brownian-bridge eigen-identity
`SteinGate.brownianBridge_eigen_eq` from `lean/SteinGate/Bootstrap/ClassicalSpectrum.lean`
as the diagonal-term ingredient (located via the `yuanhezhang/lean4-stat-learning-theory-corpus`
reference database pointer, which in turn led back to this already-proved, in-repo lemma), and
derives the two additional cross-corner integral identities (`maxLeft_integral_eq`,
`maxRight_integral_eq`) by the identical split-and-antiderivative method already used there.

## The result

On the two-corner space `Bool × [0,1]` with the corner-uniform-average kernel
```
cvmCov1 c c' t s = crossFactorPair c c' t s - cornerCdf1 c t * cornerCdf1 c' s
```
(the literal `d = 1` specialization of `CvMCov`, using the *same* `crossFactorPair` the
general-`d` file already defines directly on `Bool` — no `Fin 1` wrapping needed for this
building block), the antisymmetric-across-corners function
```
cvmEig1 c j x = (if c then -1 else 1) * √2 * sin(jπx)
```
is a genuine eigenfunction with eigenvalue `1/(π²j²)`, matching `tensorEigenval 1 (fun _ => j)`
in `CvMEigenvalueBounds.lean` exactly (`cvmEig1_eigenvalue_eq_tensorEigenval`):
```
(1/2) * (∫ s, cvmCov1 c false t s * cvmEig1 false j s + ∫ s, cvmCov1 c true t s * cvmEig1 true j s)
  = (1/(π²j²)) * cvmEig1 c j t
```
for every corner `c` and every `t ∈ [0,1]` (`cvmEig1_eigen_eq`).

## What this does *not* yet close

This is the `d = 1` building block only. Connecting it to `cvmIntegralOperator (cvmIndexMeasure 1)`
requires a `Fin 1 ≃ᵐ Bool × Set.Icc 0 1`-type measure identification (mechanical bookkeeping, not
attempted here). Generalizing to `d ≥ 2` via tensor products of this building block is *not* a
routine extension: direct computation shows the naive tensor ansatz
`e_k(c,x) = ∏ᵢ cvmEig1(cᵢ, kᵢ, xᵢ)` is a genuine eigenfunction of the full `d`-dimensional operator
only when *every* `kᵢ` is odd — the cross-moment `m_k = ∫ cornerCdf1(c',x') · cvmEig1(c',k,x') dν₁`
vanishes for odd `k` but is strictly nonzero for even `k` (e.g. `m_2 = -√2/(2π) ≠ 0`, computed via
`oneSub_integral_eq`/`id_integral_eq` below), causing inclusion-exclusion cross-terms between
coordinates to leak for any even index. **The general-`d` odd-multi-index tensor eigenfunction
theorem is now fully formalized** in `CvMEigenTensorGeneralD.lean` (`cvmEigTensor_eigen_eq`): for
every `k : Fin d → ℕ+` with all `(k i : ℕ)` odd, `cvmEigTensor k` is a genuine eigenfunction of the
full `d`-dimensional covariance operator with eigenvalue `tensorEigenval d k`. That file assembles
the `Fin d` Fubini/product-measure decoupling for `cvmIndexMeasure d` (combining the discrete
corner-decoupling identity from `CvMCornerMeasureFubini.lean` with Mathlib's continuous Pi-measure
Fubini theorem `integral_fintype_prod_volume_eq_prod`) with an inclusion-exclusion expansion of the
covariance kernel over `Finset (Fin d)` (via Mathlib's `Fintype.prod_add`), using the vanishing
cross-moment to kill every subset term other than the full index set. What remains open for a
complete `d ≥ 3` basis is the even-index sectors — the naive tensor ansatz provably fails there,
and no construction for those modes exists yet.
-/
import Mathlib
import SteinGate.Bootstrap.ClassicalSpectrum
import SteinGate.CvM.GeneralDCvMGaussianLimitAllCorners
import SteinGate.CvM.CvMEigenvalueBounds

namespace SteinGate

open Real intervalIntegral

/-- `cornerCdf1 c x` is the `d = 1` specialization of `cornerCdf`, evaluated directly on `Bool`. -/
def cornerCdf1 (c : Bool) (x : ℝ) : ℝ := if c then 1 - x else x

/-- `cvmCov1 c c' t s` is the `d = 1` specialization of `CvMCov`, evaluated directly on `Bool`. -/
def cvmCov1 (c c' : Bool) (t s : ℝ) : ℝ :=
  crossFactorPair c c' t s - cornerCdf1 c t * cornerCdf1 c' s

/-- The antisymmetric-across-corners candidate eigenfunction for mode `j`. -/
noncomputable def cvmEig1 (c : Bool) (j : ℕ) (x : ℝ) : ℝ :=
  (if c then (-1 : ℝ) else 1) * Real.sqrt 2 * sin ((j : ℝ) * π * x)

lemma cvmCov1_ff (t s : ℝ) : cvmCov1 false false t s = min t s - t * s := by
  unfold cvmCov1 crossFactorPair cornerCdf1
  norm_num

/-- The "same corner true" diagonal reduces algebraically to the classical Brownian-bridge
kernel, via `max t s + min t s = t + s`. -/
lemma cvmCov1_tt (t s : ℝ) : cvmCov1 true true t s = min t s - t * s := by
  unfold cvmCov1 crossFactorPair cornerCdf1
  norm_num
  have h := max_add_min t s
  nlinarith [h]

lemma cvmCov1_ft (t s : ℝ) : cvmCov1 false true t s = max 0 (t - s) - t * (1 - s) := by
  unfold cvmCov1 crossFactorPair cornerCdf1
  norm_num

lemma cvmCov1_tf (t s : ℝ) : cvmCov1 true false t s = max 0 (s - t) - (1 - t) * s := by
  unfold cvmCov1 crossFactorPair cornerCdf1
  norm_num

/-- `∫_0^1 max(0, t - s) sin(jπs) ds = t/(jπ) - sin(jπt)/(jπ)²`, for `t ∈ [0,1]`. Proved by the
same split-at-`t` and reuse-antiderivatives method as `brownianBridge_eigen_eq`. -/
lemma maxLeft_integral_eq (j : ℕ) (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, max 0 (t - s) * sin ((j : ℝ) * π * s) =
      t / ((j : ℝ) * π) - sin ((j : ℝ) * π * t) / ((j : ℝ) * π) ^ 2 := by
  obtain ⟨ht0, ht1⟩ := ht
  set a : ℝ := (j : ℝ) * π with ha_def
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha : a ≠ 0 := mul_ne_zero hj0 Real.pi_ne_zero
  have hcont : Continuous fun s => max 0 (t - s) * sin (a * s) := by fun_prop
  have hsplit :
      (∫ s in (0 : ℝ)..t, max 0 (t - s) * sin (a * s)) +
        (∫ s in t..1, max 0 (t - s) * sin (a * s)) =
      ∫ s in (0 : ℝ)..1, max 0 (t - s) * sin (a * s) :=
    integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t 1)
  have hleft : (∫ s in (0 : ℝ)..t, max 0 (t - s) * sin (a * s)) =
      t * (∫ s in (0 : ℝ)..t, sin (a * s)) - ∫ s in (0 : ℝ)..t, s * sin (a * s) := by
    rw [← integral_const_mul, ← integral_sub]
    · apply integral_congr
      intro s hs
      rw [Set.uIcc_of_le ht0] at hs
      have hmax : max 0 (t - s) = t - s := max_eq_right (by linarith [hs.2])
      dsimp only
      rw [hmax]; ring
    · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).const_mul t)
        |>.intervalIntegrable 0 t
    · exact (continuous_id.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  have hright : (∫ s in t..1, max 0 (t - s) * sin (a * s)) = 0 := by
    have hz : ∀ s ∈ Set.uIcc t 1, max 0 (t - s) * sin (a * s) = 0 := by
      intro s hs
      rw [Set.uIcc_of_le ht1] at hs
      have hmax : max 0 (t - s) = 0 := max_eq_left (by linarith [hs.1])
      rw [hmax]; ring
    rw [integral_congr hz]; simp
  rw [← hsplit, hleft, hright, add_zero, integral_sin_mul ha, integral_id_mul_sin ha]
  have hsin0 : sin (a * 0) = 0 := by rw [mul_zero, Real.sin_zero]
  have hcos0 : cos (a * 0) = 1 := by rw [mul_zero, Real.cos_zero]
  rw [hsin0, hcos0]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- `∫_0^1 max(0, s - t) sin(jπs) ds = (-1)^j (t-1)/(jπ) - sin(jπt)/(jπ)²`, for `t ∈ [0,1]`. -/
lemma maxRight_integral_eq (j : ℕ) (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, max 0 (s - t) * sin ((j : ℝ) * π * s) =
      (-1 : ℝ) ^ j * (t - 1) / ((j : ℝ) * π) -
        sin ((j : ℝ) * π * t) / ((j : ℝ) * π) ^ 2 := by
  obtain ⟨ht0, ht1⟩ := ht
  set a : ℝ := (j : ℝ) * π with ha_def
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha : a ≠ 0 := mul_ne_zero hj0 Real.pi_ne_zero
  have hcont : Continuous fun s => max 0 (s - t) * sin (a * s) := by fun_prop
  have hsplit :
      (∫ s in (0 : ℝ)..t, max 0 (s - t) * sin (a * s)) +
        (∫ s in t..1, max 0 (s - t) * sin (a * s)) =
      ∫ s in (0 : ℝ)..1, max 0 (s - t) * sin (a * s) :=
    integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t 1)
  have hleft : (∫ s in (0 : ℝ)..t, max 0 (s - t) * sin (a * s)) = 0 := by
    have hz : ∀ s ∈ Set.uIcc (0 : ℝ) t, max 0 (s - t) * sin (a * s) = 0 := by
      intro s hs
      rw [Set.uIcc_of_le ht0] at hs
      have hmax : max 0 (s - t) = 0 := max_eq_left (by linarith [hs.2])
      rw [hmax]; ring
    rw [integral_congr hz]; simp
  have hright : (∫ s in t..1, max 0 (s - t) * sin (a * s)) =
      (∫ s in t..1, s * sin (a * s)) - t * ∫ s in t..1, sin (a * s) := by
    rw [← integral_const_mul, ← integral_sub]
    · apply integral_congr
      intro s hs
      rw [Set.uIcc_of_le ht1] at hs
      have hmax : max 0 (s - t) = s - t := max_eq_right (by linarith [hs.1])
      dsimp only
      rw [hmax]; ring
    · exact (continuous_id.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).intervalIntegrable t 1
    · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).const_mul t)
        |>.intervalIntegrable t 1
  rw [← hsplit, hleft, zero_add, hright, integral_id_mul_sin ha, integral_sin_mul ha]
  have hsin1 : sin (a * 1) = 0 := by rw [mul_one, ha_def, Real.sin_nat_mul_pi]
  have hcos1 : cos (a * 1) = (-1 : ℝ) ^ j := by rw [mul_one, ha_def, Real.cos_nat_mul_pi]
  rw [hsin1, hcos1]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- `∫_0^1 (1 - s) sin(jπs) ds = 1/(jπ)`. Used both for the `d = 1` eigen-identity assembly and
to compute the cross-moment `m_j` that gates the general-`d` tensor construction (see the module
docstring): `m_j` is a signed combination of this and `id_integral_eq`, zero exactly for odd `j`. -/
lemma oneSub_integral_eq (j : ℕ) (hj : 1 ≤ j) :
    ∫ s in (0 : ℝ)..1, (1 - s) * sin ((j : ℝ) * π * s) = 1 / ((j : ℝ) * π) := by
  set a : ℝ := (j : ℝ) * π with ha_def
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha : a ≠ 0 := mul_ne_zero hj0 Real.pi_ne_zero
  have heq : (∫ s in (0 : ℝ)..1, (1 - s) * sin (a * s)) =
      (∫ s in (0 : ℝ)..1, sin (a * s)) - ∫ s in (0 : ℝ)..1, s * sin (a * s) := by
    rw [← integral_sub]
    · apply integral_congr; intro s _; ring
    · exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    · exact (continuous_id.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [heq, integral_sin_mul ha, integral_id_mul_sin ha]
  have hsin1 : sin (a * 1) = 0 := by rw [mul_one, ha_def, Real.sin_nat_mul_pi]
  have hcos1 : cos (a * 1) = (-1 : ℝ) ^ j := by rw [mul_one, ha_def, Real.cos_nat_mul_pi]
  have hsin0 : sin (a * 0) = 0 := by rw [mul_zero, Real.sin_zero]
  have hcos0 : cos (a * 0) = 1 := by rw [mul_zero, Real.cos_zero]
  rw [hsin1, hcos1, hsin0, hcos0]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- `∫_0^1 s sin(jπs) ds = (-1)^(j+1)/(jπ)`. -/
lemma id_integral_eq (j : ℕ) (hj : 1 ≤ j) :
    ∫ s in (0 : ℝ)..1, s * sin ((j : ℝ) * π * s) = (-1 : ℝ) ^ (j + 1) / ((j : ℝ) * π) := by
  set a : ℝ := (j : ℝ) * π with ha_def
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha : a ≠ 0 := mul_ne_zero hj0 Real.pi_ne_zero
  rw [integral_id_mul_sin ha]
  have hsin1 : sin (a * 1) = 0 := by rw [mul_one, ha_def, Real.sin_nat_mul_pi]
  have hcos1 : cos (a * 1) = (-1 : ℝ) ^ j := by rw [mul_one, ha_def, Real.cos_nat_mul_pi]
  have hsin0 : sin (a * 0) = 0 := by rw [mul_zero, Real.sin_zero]
  rw [hsin1, hcos1, hsin0]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

lemma term_ff (j : ℕ) (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, cvmCov1 false false t s * cvmEig1 false j s =
      Real.sqrt 2 * (1 / (π ^ 2 * (j : ℝ) ^ 2) * sin ((j : ℝ) * π * t)) := by
  have hrw : ∀ s : ℝ, cvmCov1 false false t s * cvmEig1 false j s =
      Real.sqrt 2 * ((min s t - s * t) * sin ((j : ℝ) * π * s)) := by
    intro s
    rw [cvmCov1_ff]
    simp only [cvmEig1, ite_eq_right (Bool.false_ne_true)]
    rw [min_comm]
    ring
  rw [integral_congr (fun s _ => hrw s), integral_const_mul, brownianBridge_eigen_eq j hj ht]

lemma term_ft (j : ℕ) (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, cvmCov1 false true t s * cvmEig1 true j s =
      Real.sqrt 2 * (1 / (π ^ 2 * (j : ℝ) ^ 2) * sin ((j : ℝ) * π * t)) := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hcL : IntervalIntegrable (fun s => max 0 (t - s) * sin ((j : ℝ) * π * s))
      MeasureTheory.volume 0 1 := by
    have hc : Continuous fun s => max 0 (t - s) * sin ((j : ℝ) * π * s) := by fun_prop
    exact hc.intervalIntegrable 0 1
  have hcR : IntervalIntegrable (fun s => (t * (1 - s)) * sin ((j : ℝ) * π * s))
      MeasureTheory.volume 0 1 := by
    have hc : Continuous fun s => (t * (1 - s)) * sin ((j : ℝ) * π * s) := by fun_prop
    exact hc.intervalIntegrable 0 1
  have hrw : ∀ s : ℝ, cvmCov1 false true t s * cvmEig1 true j s =
      Real.sqrt 2 * ((t * (1 - s)) * sin ((j : ℝ) * π * s) -
        max 0 (t - s) * sin ((j : ℝ) * π * s)) := by
    intro s
    rw [cvmCov1_ft]
    simp only [cvmEig1, ite_eq_left]
    ring
  rw [integral_congr (fun s _ => hrw s), integral_const_mul, integral_sub hcR hcL,
    maxLeft_integral_eq j hj ht]
  have honesub : (∫ s in (0 : ℝ)..1, (t * (1 - s)) * sin ((j : ℝ) * π * s)) =
      t * ∫ s in (0 : ℝ)..1, (1 - s) * sin ((j : ℝ) * π * s) := by
    rw [← integral_const_mul]
    apply integral_congr
    intro s _
    ring
  rw [honesub, oneSub_integral_eq j hj]
  field_simp
  ring

lemma term_tt (j : ℕ) (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, cvmCov1 true true t s * cvmEig1 true j s =
      -Real.sqrt 2 * (1 / (π ^ 2 * (j : ℝ) ^ 2) * sin ((j : ℝ) * π * t)) := by
  have hrw : ∀ s : ℝ, cvmCov1 true true t s * cvmEig1 true j s =
      -Real.sqrt 2 * ((min s t - s * t) * sin ((j : ℝ) * π * s)) := by
    intro s
    rw [cvmCov1_tt]
    simp only [cvmEig1, ite_eq_left]
    rw [min_comm]
    ring
  rw [integral_congr (fun s _ => hrw s), integral_const_mul, brownianBridge_eigen_eq j hj ht]

lemma term_tf (j : ℕ) (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, cvmCov1 true false t s * cvmEig1 false j s =
      -Real.sqrt 2 * (1 / (π ^ 2 * (j : ℝ) ^ 2) * sin ((j : ℝ) * π * t)) := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have hcR : IntervalIntegrable (fun s => max 0 (s - t) * sin ((j : ℝ) * π * s))
      MeasureTheory.volume 0 1 := by
    have hc : Continuous fun s => max 0 (s - t) * sin ((j : ℝ) * π * s) := by fun_prop
    exact hc.intervalIntegrable 0 1
  have hcL : IntervalIntegrable (fun s => ((1 - t) * s) * sin ((j : ℝ) * π * s))
      MeasureTheory.volume 0 1 := by
    have hc : Continuous fun s => ((1 - t) * s) * sin ((j : ℝ) * π * s) := by fun_prop
    exact hc.intervalIntegrable 0 1
  have hrw : ∀ s : ℝ, cvmCov1 true false t s * cvmEig1 false j s =
      Real.sqrt 2 * (max 0 (s - t) * sin ((j : ℝ) * π * s) -
        ((1 - t) * s) * sin ((j : ℝ) * π * s)) := by
    intro s
    rw [cvmCov1_tf]
    simp only [cvmEig1, ite_eq_right (Bool.false_ne_true)]
    ring
  rw [integral_congr (fun s _ => hrw s), integral_const_mul, integral_sub hcR hcL,
    maxRight_integral_eq j hj ht]
  have hidsub : (∫ s in (0 : ℝ)..1, ((1 - t) * s) * sin ((j : ℝ) * π * s)) =
      (1 - t) * ∫ s in (0 : ℝ)..1, s * sin ((j : ℝ) * π * s) := by
    rw [← integral_const_mul]
    apply integral_congr
    intro s _
    ring
  rw [hidsub, id_integral_eq j hj]
  have hpow : (-1 : ℝ) ^ (j + 1) = (-1 : ℝ) ^ j * (-1) := by rw [pow_succ]
  rw [hpow]
  field_simp
  ring

/-- **The `d = 1` two-corner Karhunen–Loève eigenpair.** For every corner `c`, mode `j ≥ 1`, and
evaluation point `t ∈ [0,1]`, the orbit-averaged action of `cvmCov1` on the antisymmetric
function `cvmEig1 · j ·` returns exactly `(1/(π²j²)) · cvmEig1 c j t`. -/
theorem cvmEig1_eigen_eq (j : ℕ) (hj : 1 ≤ j) (c : Bool) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * ((∫ s in (0 : ℝ)..1, cvmCov1 c false t s * cvmEig1 false j s) +
        (∫ s in (0 : ℝ)..1, cvmCov1 c true t s * cvmEig1 true j s)) =
      (1 / (π ^ 2 * (j : ℝ) ^ 2)) * cvmEig1 c j t := by
  cases c
  · rw [term_ff j hj ht, term_ft j hj ht]
    simp only [cvmEig1, ite_eq_right (Bool.false_ne_true)]
    ring
  · rw [term_tf j hj ht, term_tt j hj ht]
    simp only [cvmEig1, ite_eq_left]
    ring

/-- The eigenvalue matches `tensorEigenval 1` exactly, tying this file to the existing
general-`d` eigenvalue formula in `CvMEigenvalueBounds.lean`. -/
theorem cvmEig1_eigenvalue_eq_tensorEigenval (j : ℕ) (hj : 1 ≤ j) :
    (1 / (π ^ 2 * (j : ℝ) ^ 2)) = tensorEigenval 1 (fun _ => ⟨j, hj⟩) := by
  unfold tensorEigenval
  simp only [Fin.prod_univ_one]
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  exact (div_self (pow_ne_zero 2 hj0)).symm

end SteinGate
