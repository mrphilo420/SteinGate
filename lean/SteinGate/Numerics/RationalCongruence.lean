/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The rational congruence certificate: executable checker and soundness (numerics item 2)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12, numerical
certification layer, `RationalCongruence` design item 2. `HermitianInertiaSpike.lean`
validated the mathematics — congruence invariance of sign counts, proved via mathlib's
already-existing uniqueness half of Sylvester's law of inertia. This file packages it into
an actual certificate object: an executable `Bool` checker over `ℚ` (the only thing an
external generator's output ever needs to satisfy) and a `verify = true → …` soundness
theorem connecting it back to the real-valued sign-count facts.

## The certificate

```
structure RationalCongruenceCertificate (n : ℕ) where
  basis basisInv : Matrix (Fin n) (Fin n) ℚ
  diag : Fin n → ℚ
```

`verify cert M` checks exactly four things, all decidable exact-rational-equality tests:
`basis * basisInv = 1`, `basisInv * basis = 1`, `M = basisᵀ · diagonal diag · basis`, and
every entry of `diag` is nonzero. No pivot-elimination shape is assumed or checked — the
external generator may call itself an `LDLᵀ` generator, a Bunch–Kaufman generator, or a
rational quadratic-form eliminator; the checker only ever verifies the resulting exact
congruence equations, so it accepts a certificate for `[[0,1],[1,0]]` (the matrix a narrow
diagonal-`LDLᵀ` checker would reject outright, per `HermitianInertiaSpike.lean`'s worked
example) just as readily as any other.

## Soundness

`RationalCongruenceCertificate.verify_sound` casts the four verified rational equations to
`ℝ` (`Matrix.map_mul`, `Matrix.map_one` against the ring hom `Rat.castHom ℝ`, plus direct
`ext`-level cast lemmas for `Matrix.transpose`/`Matrix.diagonal`) and applies
`HermitianInertiaSpike.sigPos_of_congr`/`sigNeg_of_congr` to conclude: whenever `verify`
returns `true`, `M`'s (real, cast) quadratic form's `sigPos`/`sigNeg` — hence, by
`sigPos_eq_card_pos_eigenvalues`/`sigNeg_eq_card_neg_eigenvalues`, `M`'s actual
eigenvalue sign counts, when `M` is symmetric — equal the sign counts of `cert.diag`
directly, in exact rational arithmetic. The trusted base for this fact is exactly: the
`ℚ`-arithmetic the `Bool` checker performs (verified by `native_decide`, so the *kernel*
never needs to certify the arithmetic itself — only that `native_decide`'s answer, once
computed, matches) plus this file's own soundness proof. The external generator's
algorithm, whatever it is, is trusted for nothing.

## What this closes

* `RationalCongruenceCertificate` — the certificate structure.
* **`RationalCongruenceCertificate.verify`** — the executable `Bool` checker.
* **`RationalCongruenceCertificate.verify_sound`** — the soundness theorem.
* A worked example: the checker computes `true` (via `native_decide`) on a concrete
  certificate for `[[0,1],[1,0]]` — the checker doesn't just soundly *state* something, it
  actually *accepts* a real instance.

## What remains open

`CvMGalerkinRationalHead.lean` (design item 3: verifying an externally-supplied rational
orthonormal head basis `V`, defining `S = Vᵀ·B_K·V`, and certifying the residual trace) is
the next file, not started here — the inertia certificate is meant to be applied only to
that small head matrix `S - t·I`, never to the full `N×N` Galerkin matrix.
-/
import Mathlib
import SteinGate.Numerics.HermitianInertiaSpike

namespace SteinGate

open Matrix

/-- **A general rational congruence certificate**: a basis, its two-sided inverse, and the
target diagonal. Deliberately not restricted to any pivot-elimination shape (`LDLᵀ`,
Bunch–Kaufman, ...): the checker only ever verifies the resulting exact rational equations. -/
structure RationalCongruenceCertificate (n : ℕ) where
  basis : Matrix (Fin n) (Fin n) ℚ
  basisInv : Matrix (Fin n) (Fin n) ℚ
  diag : Fin n → ℚ

/-- **The executable Boolean checker.** Verifies exactly: `basis * basisInv = 1` and
conversely, `M = basisᵀ * diagonal diag * basis`, and every diagonal entry is nonzero. -/
def RationalCongruenceCertificate.verify {n : ℕ} (cert : RationalCongruenceCertificate n)
    (M : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  decide (cert.basis * cert.basisInv = 1) &&
  decide (cert.basisInv * cert.basis = 1) &&
  decide (M = cert.basisᵀ * Matrix.diagonal cert.diag * cert.basis) &&
  decide (∀ i, cert.diag i ≠ 0)

/-- **Soundness.** Whenever `verify` returns `true`, `M`'s (real-cast) quadratic form has
exactly the sign counts `cert.diag` claims — the well-definedness fact
`sigPos_of_congr`/`sigNeg_of_congr` (via `sign_counts_congr_invariant`) supplies, applied to
the specific congruence the certificate exhibits. -/
theorem RationalCongruenceCertificate.verify_sound {n : ℕ}
    (cert : RationalCongruenceCertificate n) (M : Matrix (Fin n) (Fin n) ℚ)
    (h : cert.verify M = true) :
    sigPos ((M.map (Rat.castHom ℝ : ℚ →+* ℝ)).toQuadraticForm')
        = {i | 0 < cert.diag i}.ncard ∧
      sigNeg ((M.map (Rat.castHom ℝ : ℚ →+* ℝ)).toQuadraticForm')
        = {i | cert.diag i < 0}.ncard := by
  unfold RationalCongruenceCertificate.verify at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hBB', hB'B⟩, hM⟩, _⟩ := h
  set B : Matrix (Fin n) (Fin n) ℝ := cert.basis.map (Rat.castHom ℝ : ℚ →+* ℝ) with hBdef
  set B' : Matrix (Fin n) (Fin n) ℝ := cert.basisInv.map (Rat.castHom ℝ : ℚ →+* ℝ) with hB'def
  have hBB'r : B * B' = 1 := by
    rw [hBdef, hB'def, ← Matrix.map_mul (f := (Rat.castHom ℝ : ℚ →+* ℝ)), hBB',
      Matrix.map_one _ (by simp) (by simp)]
  have hB'Br : B' * B = 1 := by
    rw [hBdef, hB'def, ← Matrix.map_mul (f := (Rat.castHom ℝ : ℚ →+* ℝ)), hB'B,
      Matrix.map_one _ (by simp) (by simp)]
  have hMr : (M.map (Rat.castHom ℝ : ℚ →+* ℝ))
      = Bᵀ * Matrix.diagonal (fun i => (cert.diag i : ℝ)) * B := by
    rw [hM]
    rw [hBdef]
    have hT : (cert.basisᵀ).map (Rat.castHom ℝ : ℚ →+* ℝ)
        = (cert.basis.map (Rat.castHom ℝ : ℚ →+* ℝ))ᵀ := by
      ext i j; simp [Matrix.transpose_apply, Matrix.map_apply]
    have hD : (Matrix.diagonal cert.diag).map (Rat.castHom ℝ : ℚ →+* ℝ)
        = Matrix.diagonal (fun i => (cert.diag i : ℝ)) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.map_apply]; split_ifs <;> simp
    rw [Matrix.map_mul (f := (Rat.castHom ℝ : ℚ →+* ℝ)),
      Matrix.map_mul (f := (Rat.castHom ℝ : ℚ →+* ℝ)), hT, hD]
  constructor
  · rw [hMr]
    rw [sigPos_of_congr B B' (fun i => (cert.diag i : ℝ)) hBB'r hB'Br]
    congr 1
    ext i
    simp only [Set.mem_ofPred_eq]
    exact_mod_cast Iff.rfl
  · rw [hMr]
    rw [sigNeg_of_congr B B' (fun i => (cert.diag i : ℝ)) hBB'r hB'Br]
    congr 1
    ext i
    simp only [Set.mem_ofPred_eq]
    exact_mod_cast Iff.rfl

/-- **Worked example: the checker actually accepts a certificate for `[[0,1],[1,0]]`.**
Confirms `verify` is not merely soundly stated but computes `true` on a concrete instance a
generator could emit — kernel-checked with standard axioms only, keeping the external generator's
arithmetic out of the trusted base. -/
example :
    (RationalCongruenceCertificate.mk
        !![1, 1; 1, -1] !![(1:ℚ)/2, 1/2; 1/2, -1/2] ![(1:ℚ)/2, -1/2]).verify
      !![0, 1; 1, 0] = true := by
  unfold RationalCongruenceCertificate.verify
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num

end SteinGate
