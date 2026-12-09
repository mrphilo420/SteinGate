/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Investigation Report: Even-Index Karhunen–Loève Eigenfunctions

This file records the (negative) result of attempting to construct closed-form
even-index eigenfunctions of the `d`-dimensional CvM covariance operator via a
2‑parameter (corrected mode / null mode) tensor ansatz.

## Attempted construction

For each even coordinate `k_i`, consider the 2‑dimensional subspace of
`L²(ν₁)` spanned by `{e^{(1)}_{k_i}, cornerCdf1}`.  The hypothesis was that this
subspace is invariant under the per‑coordinate operator `T₁`, reducing the
`d`-dimensional spectral problem to a `2^{#even} × 2^{#even}` diagonalisation.

## Why it fails

Direct computation of `T₁(cornerCdf1)` shows:

```
T₁(cornerCdf1)(false, x) = x·(2x‑1)(1‑x)/12
```

which is a cubic polynomial in `x`, *not* a scalar multiple of
`cornerCdf1(false,x) = x`.  Consequently `T₁` maps `cornerCdf1` outside the
2‑dimensional span `{e^{(1)}_{k_i}, cornerCdf1}` — the invariant subspace
is infinite‑dimensional.

The root cause: the kernel `cvmCov1(c,c',x,x')` is a piecewise‑bilinear
function (min, max, products), and applying it to the linear function
`cornerCdf1` generates higher‑degree polynomials.  This contrasts with the
odd‑index case, where `e^{(1)}_j(c,x) = (c?‑1:1)·√2·sin(jπx)` is an
eigenfunction because the sine basis diagonalises the Brownian‑bridge
covariance kernel — a special property that fails for the linear `cornerCdf1`.

## Implications for the spectral problem

The even‑index eigenfunctions of the full `d`-dimensional CvM covariance
operator do **not** admit closed‑form expressions as elementary functions
of `(c,x)`.  The eigenfunctions exist by the spectral theorem (compact
self‑adjoint operator on a separable Hilbert space), but constructing them
explicitly for `d ≥ 2` with even coordinates requires:

1. **Legendre‑type polynomials** on `[0,1]` that diagonalise the
   cvm‑covariance kernel restricted to the subspace orthogonal to the
   Brownian‑bridge eigenfunctions — analogous to how the Legendre
   polynomials diagonalise the covariance kernel of integrated Brownian
   motion.

2. **A Gram–Schmidt procedure** on the sequence
   `{cornerCdf1, T₁(cornerCdf1), T₁²(cornerCdf1), …}`, which generates
   a basis of polynomials of increasing degree that must be orthogonalised
   against the (already known) sine eigenfunctions.

3. **Numerical approximation** for practical computation — the spectral
   decay bound `λ_m(d) ≤ π⁻²ᵈ·m⁻²/ᵈ` (`cvm_eigenvalue_decay_bound`) is
   already formalised and guarantees that a truncated KL expansion converges
   rapidly.

## Status

The odd‑index sector is fully formalised (`cvmEigTensor_eigen_eq`,
`CvMEigenTensorGeneralD.lean`).  The even‑index sector is recognised as a
genuinely harder problem — constructing the eigenfunctions requires
solving a non‑trivial Sturm–Liouville‑type problem on the space orthogonal
to the sine basis.

## Roadmap

* `cornerCdf1_integral_false` — the `false`-corner interval integral `(x - x³)/6` — ✔
* `cornerCdf1_integral_true` — the `true`-corner interval integral `x²/2 - x³/6 - x/3` — ✔
* `T1_cornerCdf1_computation` — the cubic `T₁(cornerCdf1)` formula that refutes the ansatz — ✔
* Even‑index eigenfunctions in closed form — ✗ (this file documents why the elementary route
  is unavailable; the Gram–Schmidt / Legendre‑type route is not pursued here)

The refutation is a theorem, not a comment: `T1_cornerCdf1_computation` is proved sorry‑free
via the two‑corner Fubini decoupling (`cvmIndexMeasure_integral_prod_eq_prod`) plus the two
split‑at‑`x` interval integrals above.
-/
import Mathlib
import SteinGate.CvM.CvMEigenbasisD1
import SteinGate.CvM.CvMEigenTensorGeneralD
import SteinGate.CvM.GeneralDCvMMixingTraceClass

namespace SteinGate

open MeasureTheory Real intervalIntegral SteinGate

/-! ## The two per-corner interval integrals

`T₁(cornerCdf1)(false, ·)` is, by the two-corner Fubini decoupling, the average of the
`false`-corner and `true`-corner interval integrals.  Each is a piecewise polynomial: the
kernel's `min` / `max` splits the domain at `x`.  These two lemmas evaluate them. -/

/-- The `false`-corner integral: `∫_0^1 (min x y - x y) y dy = (x - x³)/6`. -/
private lemma cornerCdf1_integral_false {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∫ y in (0:ℝ)..1, (min x y - x * y) * y) = (x - x ^ 3) / 6 := by
  have hcont : Continuous (fun y : ℝ => (min x y - x * y) * y) := by fun_prop
  have hsplit :
      (∫ y in (0:ℝ)..x, (min x y - x * y) * y) + (∫ y in x..1, (min x y - x * y) * y) =
        ∫ y in (0:ℝ)..1, (min x y - x * y) * y :=
    integral_add_adjacent_intervals (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x 1)
  -- On `[0, x]`: `min x y = y`, integrand `= (1 - x) y²`.
  have hleft : (∫ y in (0:ℝ)..x, (min x y - x * y) * y) = (1 - x) * (x ^ 3 / 3) := by
    have h1 : (∫ y in (0:ℝ)..x, (min x y - x * y) * y) = ∫ y in (0:ℝ)..x, (1 - x) * y ^ 2 := by
      apply integral_congr
      intro y hy
      rw [Set.uIcc_of_le hx0] at hy
      have hm : min x y = y := min_eq_right hy.2
      dsimp only
      rw [hm]; ring
    rw [h1, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  -- On `[x, 1]`: `min x y = x`, integrand `= x y - x y²`.
  have hright : (∫ y in x..1, (min x y - x * y) * y) =
      x * ((1 - x ^ 2) / 2) - x * ((1 - x ^ 3) / 3) := by
    have hi1 : IntervalIntegrable (fun y : ℝ => x * y) volume x 1 :=
      (by fun_prop : Continuous fun y : ℝ => x * y).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun y : ℝ => x * y ^ 2) volume x 1 :=
      (by fun_prop : Continuous fun y : ℝ => x * y ^ 2).intervalIntegrable _ _
    have h1 : (∫ y in x..1, (min x y - x * y) * y) = ∫ y in x..1, (x * y - x * y ^ 2) := by
      apply integral_congr
      intro y hy
      rw [Set.uIcc_of_le hx1] at hy
      have hm : min x y = x := min_eq_left hy.1
      dsimp only
      rw [hm]; ring
    rw [h1, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
  rw [← hsplit, hleft, hright]; ring

/-- The `true`-corner integral:
`∫_0^1 (max 0 (x - y) - x(1 - y))(1 - y) dy = x²/2 - x³/6 - x/3`. -/
private lemma cornerCdf1_integral_true {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∫ y in (0:ℝ)..1, (max 0 (x - y) - x * (1 - y)) * (1 - y)) =
      x ^ 2 / 2 - x ^ 3 / 6 - x / 3 := by
  have hcont : Continuous (fun y : ℝ => (max 0 (x - y) - x * (1 - y)) * (1 - y)) := by fun_prop
  have hsplit :
      (∫ y in (0:ℝ)..x, (max 0 (x - y) - x * (1 - y)) * (1 - y)) +
          (∫ y in x..1, (max 0 (x - y) - x * (1 - y)) * (1 - y)) =
        ∫ y in (0:ℝ)..1, (max 0 (x - y) - x * (1 - y)) * (1 - y) :=
    integral_add_adjacent_intervals (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x 1)
  -- On `[0, x]`: `max 0 (x - y) = x - y`, integrand `= -(1 - x) y + (1 - x) y²`.
  have hleft : (∫ y in (0:ℝ)..x, (max 0 (x - y) - x * (1 - y)) * (1 - y)) =
      (-(1 - x)) * (x ^ 2 / 2) + (1 - x) * (x ^ 3 / 3) := by
    have hi1 : IntervalIntegrable (fun y : ℝ => (-(1 - x)) * y) volume 0 x :=
      (by fun_prop : Continuous fun y : ℝ => (-(1 - x)) * y).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun y : ℝ => (1 - x) * y ^ 2) volume 0 x :=
      (by fun_prop : Continuous fun y : ℝ => (1 - x) * y ^ 2).intervalIntegrable _ _
    have h1 : (∫ y in (0:ℝ)..x, (max 0 (x - y) - x * (1 - y)) * (1 - y)) =
        ∫ y in (0:ℝ)..x, ((-(1 - x)) * y + (1 - x) * y ^ 2) := by
      apply integral_congr
      intro y hy
      rw [Set.uIcc_of_le hx0] at hy
      have hm : max 0 (x - y) = x - y := max_eq_right (by linarith [hy.2])
      dsimp only
      rw [hm]; ring
    rw [h1, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
  -- On `[x, 1]`: `max 0 (x - y) = 0`, integrand `= -x(1 - y)² = -x + 2x y - x y²`.
  have hright : (∫ y in x..1, (max 0 (x - y) - x * (1 - y)) * (1 - y)) =
      (-x) * (1 - x) + ((2 * x) * ((1 - x ^ 2) / 2) + (-x) * ((1 - x ^ 3) / 3)) := by
    have hi1 : IntervalIntegrable (fun y : ℝ => (-x) * (1 : ℝ)) volume x 1 :=
      (by fun_prop : Continuous fun _ : ℝ => (-x) * (1 : ℝ)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun y : ℝ => (2 * x) * y) volume x 1 :=
      (by fun_prop : Continuous fun y : ℝ => (2 * x) * y).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun y : ℝ => (-x) * y ^ 2) volume x 1 :=
      (by fun_prop : Continuous fun y : ℝ => (-x) * y ^ 2).intervalIntegrable _ _
    have h1 : (∫ y in x..1, (max 0 (x - y) - x * (1 - y)) * (1 - y)) =
        ∫ y in x..1, ((-x) * 1 + ((2 * x) * y + (-x) * y ^ 2)) := by
      apply integral_congr
      intro y hy
      rw [Set.uIcc_of_le hx1] at hy
      have hm : max 0 (x - y) = 0 := max_eq_left (by linarith [hy.1])
      dsimp only
      rw [hm]; ring
    rw [h1, intervalIntegral.integral_add hi1 (hi2.add hi3),
      intervalIntegral.integral_add hi2 hi3, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_one, integral_id, integral_pow]
    norm_num
  rw [← hsplit, hleft, hright]; ring

/-- **Explicit computation**: `T₁(cornerCdf1)(false, x) = x·(2x-1)(1-x)/12`.

Since the right-hand side is a cubic in `x` while `cornerCdf1 false x = x` is linear, this
demonstrates that `cornerCdf1` is **not** an eigenfunction of `T₁` — the 2-dimensional ansatz
subspace `{e^{(1)}_k, cornerCdf1}` is not `T₁`-invariant.  See the module docstring. -/
theorem T1_cornerCdf1_computation (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ l : CvMIndex 1, cvmCov1 false (l.1 0) x (l.pt 0) * cornerCdf1 (l.1 0) (l.pt 0)
        ∂cvmIndexMeasure 1) =
      x * (2 * x - 1) * (1 - x) / 12 := by
  obtain ⟨hx0, hx1⟩ := hx
  -- The integrand is a one-factor product, so the general-`d` Fubini decoupling applies.
  have hgcont : ∀ (_ : Fin 1) (c : Bool),
      Continuous (fun y : ℝ => cvmCov1 false c x y * cornerCdf1 c y) := by
    intro _ c
    cases c with
    | false => simp only [cvmCov1_ff, cornerCdf1, Bool.false_eq_true, ite_false]; fun_prop
    | true => simp only [cvmCov1_ft, cornerCdf1, ite_true]; fun_prop
  have key := cvmIndexMeasure_integral_prod_eq_prod
    (d := 1) (fun _ c y => cvmCov1 false c x y * cornerCdf1 c y) hgcont
  simp only [Fin.prod_univ_one] at key
  rw [key]
  -- Evaluate the two corner integrals.
  have hfalse : (∫ y in (0:ℝ)..1, cvmCov1 false false x y * cornerCdf1 false y)
      = (x - x ^ 3) / 6 := by
    have h : ∀ y : ℝ, cvmCov1 false false x y * cornerCdf1 false y = (min x y - x * y) * y := by
      intro y; simp only [cvmCov1_ff, cornerCdf1, Bool.false_eq_true, ite_false]
    simp_rw [h]
    exact cornerCdf1_integral_false hx0 hx1
  have htrue : (∫ y in (0:ℝ)..1, cvmCov1 false true x y * cornerCdf1 true y)
      = x ^ 2 / 2 - x ^ 3 / 6 - x / 3 := by
    have h : ∀ y : ℝ, cvmCov1 false true x y * cornerCdf1 true y
        = (max 0 (x - y) - x * (1 - y)) * (1 - y) := by
      intro y; simp only [cvmCov1_ft, cornerCdf1, ite_true]
    simp_rw [h]
    exact cornerCdf1_integral_true hx0 hx1
  rw [hfalse, htrue]
  ring

end SteinGate