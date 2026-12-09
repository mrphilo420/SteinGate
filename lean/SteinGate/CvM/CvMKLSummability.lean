/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# WP6 part II: summability of the tensor eigenvalue family

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6 (CLT for
the CvM test statistic; the `prop:hilbert-clt` gap in
`preprints/13_dependence_robust_cvm/lean_support_index.md`). This file supplies the
summability half of the WP6 eigenvalue-enumeration item: the tensor-product eigenvalue
family `k ↦ tensorEigenval d k` (`CvMEigenvalueBounds.lean`) is summable over the
countable index set `(ℕ+)^d = Fin d → ℕ+`, i.e. `Σ_k λ_k(d) < ∞` in every dimension.

The family `tensorEigenval d k` is the eigenvalue of the CvM covariance operator
`cvmIntegralOperator (cvmIndexMeasure d)` on the odd-multi-index sector, by
`cvmEigTensor_eigen_eq` (`CvMEigenTensorGeneralD.lean`); summability here holds over
all multi-indices `k : Fin d → ℕ+`, hence in particular over the formalized odd-index
eigenvalues. **Honesty note:** this is summability of the *candidate* tensor family —
it does **not** by itself establish trace-class of `cvmCovOperator`, which additionally
requires the even/mixed-index completeness and multiplicity connection to the operator — that
route is not needed: `CvMKLSummabilityFull.lean` proves `Summable (eigVal μ)` by Bessel, and
`CvMTraceDiagonal.lean` evaluates the trace exactly as `2^{-d} − 3^{-d}`. The proof here is by
hand: induction on `d` with
`Real.summable_one_div_nat_pow` for the single-coordinate bridge family and
`Summable.mul_of_nonneg` / `Summable.comp_injective` for the tensor step. (Mathlib's
`Trace.lean` is finite-dimensional only, so a trace-class route cannot be reused.)

Deliberately out of scope, as elsewhere in WP6: the actual eigenbasis enumeration
`(λ_m, e_m)` from the eigenspace decomposition (`cvmCovOperator_eigenspaces_span`), the
Gaussian KL coordinates `Z_m := ⟨G, e_m⟩`, the capstone identity `‖G‖₂² = Σ_m λ_m Z_m²`,
and the explicit trace formula `2⁻ᵈ − 3⁻ᵈ` / WP7 spectrum.

## Roadmap
* `bridgeEigenval_summable` — ✔ summability of the single-coordinate bridge family
  `n ↦ 1 / (π n)²` over `n ∈ ℕ+` (from `Real.summable_one_div_nat_pow`, transported to
  the subtype `ℕ+`, with the `π`-factor stripped by `Summable.mul_left`)
* `tensorEigenval_summable` — ✔ summability of the tensor family `Σ_k λ_k(d) < ∞` over
  `k ∈ (ℕ+)^d` (base case: finite support on `Fin 0 → ℕ+`; step: tensor split
  `k ↦ (k 0, k ∘ Fin.succ)` with `Fin.prod_univ_succ`)
* `tensorEigenval_tsum_nonneg` — ✔ nonnegativity of the trace-scale sum `Σ_k λ_k(d)`
* eigenvalue enumeration `(λ_m, e_m)` from the eigenspace decomposition — ✔ done in
  `CvMKLEnumeration.lean` (`CvMKLIndex`, `eigVec`, `eigVal`, `eigVec_orthonormal`,
  `eigVec_span_eq`). **Scope note:** this file's candidate-family summability
  (`tensorEigenval_summable`) is *not* what establishes summability of the complete
  flattened spectrum `eigVal` with multiplicities — the even/mixed-index connection
  between the two remains separate, open WP7 territory. `Summable eigVal` was instead
  established directly, and by an entirely different route (Bessel's inequality against
  WP5's `A*A` factorization, no explicit spectrum needed), in `CvMKLSummabilityFull.lean`
  (WP6 Part IV)
* Gaussian KL coordinates `Z_m := ⟨G, e_m⟩` — ✗ separate WP6 item
* `cvm_limitQuadratic_eq_weighted_chiSquare` (`‖G‖₂² = Σ_m λ_m Z_m²`) — ✗ capstone, now
  unblocked on the summability side (`CvMKLSummabilityFull.lean`)
-/
import Mathlib
import SteinGate.CvM.CvMEigenvalueBounds
import SteinGate.CvM.CvMEigenTensorGeneralD

set_option maxHeartbeats 500000

namespace SteinGate

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The single-coordinate bridge family `n ↦ 1 / (π n)²` is summable over `n ∈ ℕ+`. -/
theorem bridgeEigenval_summable : Summable (fun n : ℕ+ => (1 : ℝ) / (Real.pi * (n : ℝ))^2) := by
  have h_nsq_nat : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)^2) := by
    exact (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
  have h_nsq : Summable (fun n : ℕ+ => (1 : ℝ) / (n : ℝ)^2) := by
    exact h_nsq_nat.subtype (fun n : ℕ => 0 < n)
  have h_factor : ∀ n : ℕ+, (1 : ℝ) / (Real.pi * (n : ℝ))^2 = (1 / Real.pi^2) * (1 / (n : ℝ)^2) := by
    intro n
    field_simp [Real.pi_ne_zero]
  simpa [h_factor] using h_nsq.mul_left (Real.pi ^ 2)⁻¹

/-- **The summability step of WP6:** the *candidate* tensor-product eigenvalue family
`k ↦ tensorEigenval d k` is summable over the countable index set `(ℕ+)^d` — i.e.
`Σ_k λ_k(d) < ∞` — for every dimension `d`. (This is the candidate-family bound; the
operator-level trace-class statement additionally needs the even/mixed completeness and
multiplicity connection, which remains open.) -/
theorem tensorEigenval_summable (d : ℕ) : Summable (fun k : Fin d → ℕ+ => tensorEigenval d k) := by
  induction d with
  | zero =>
      refine summable_of_hasFiniteSupport ?_
      change (Function.support (fun _k : Fin 0 → ℕ+ => (1 : ℝ))).Finite
      simp [Function.support, one_ne_zero]
  | succ d ih =>
      have h1 : Summable (fun n : ℕ+ => (1 : ℝ) / (Real.pi * (n : ℝ))^2) :=
        bridgeEigenval_summable
      have h1_nonneg : 0 ≤ fun n : ℕ+ => (1 : ℝ) / (Real.pi * (n : ℝ))^2 := by
        intro n
        positivity
      have ih_nonneg : 0 ≤ fun k : Fin d → ℕ+ => tensorEigenval d k := by
        intro k
        exact (tensorEigenval_pos d k).le
      have hprod : Summable (fun p : ℕ+ × (Fin d → ℕ+) =>
          (1 / (Real.pi * (p.1 : ℝ))^2) * tensorEigenval d p.2) := by
        exact Summable.mul_of_nonneg
          (f := fun n : ℕ+ => (1 : ℝ) / (Real.pi * (n : ℝ))^2)
          (g := tensorEigenval d)
          h1 ih h1_nonneg ih_nonneg
      have htrans : Summable (fun k : Fin (d + 1) → ℕ+ =>
          (1 / (Real.pi * (k 0 : ℝ))^2) * tensorEigenval d (fun j : Fin d => k j.succ)) := by
        refine Summable.comp_injective hprod (i := fun k : Fin (d + 1) → ℕ+ => (k 0, fun j : Fin d => k j.succ)) ?_
        intro a b hab
        have h0 : a 0 = b 0 := congrArg Prod.fst hab
        have hs : ∀ j : Fin d, a j.succ = b j.succ :=
          fun j => congrArg (fun q : ℕ+ × (Fin d → ℕ+) => q.2 j) hab
        funext i
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact hs j
      have hsplit : ∀ k : Fin (d + 1) → ℕ+,
          tensorEigenval (d + 1) k =
            (1 / (Real.pi * (k 0 : ℝ))^2) * tensorEigenval d (fun j : Fin d => k j.succ) := by
        intro k
        dsimp [tensorEigenval]
        rw [Fin.prod_univ_succ]
      simpa [hsplit] using htrans

/-- The trace-scale sum of the tensor spectrum is nonnegative: `0 ≤ Σ_k λ_k(d)`. -/
theorem tensorEigenval_tsum_nonneg (d : ℕ) : 0 ≤ ∑' k : Fin d → ℕ+, tensorEigenval d k := by
  exact tsum_nonneg (fun k => (tensorEigenval_pos d k).le)

end SteinGate
