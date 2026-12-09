/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The rational head basis and its certified compression bound (numerics item 3)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12, numerical
certification layer, design item 3. `RationalCongruence.lean` closed the inertia
certificate; per the standing scoping instruction, that certificate is meant to be
applied only to a *small* head matrix, never the full `N×N` Galerkin matrix. This file
supplies the reduction: an externally supplied rational orthonormal head basis
`V : Matrix (Fin N) (Fin r) ℚ` (`VᵀV = 1`, `r ≪ N`) compresses the Galerkin quadratic
`Q_{d,K}` to a small head quadratic `Q_{d,K}^head`, and the residual — the piece the
compression throws away — is certified exactly in `ℚ` via a trace identity.

## What this file proves, and what it deliberately does not

Only two facts here are load-bearing, and both are *pure linear algebra*, not
probability:

1. **Pointwise contraction** (`dotProduct_transpose_mulVec_le`): for any `V` with
   `VᵀV = 1`, `‖Vᵀy‖² ≤ ‖y‖²` for every vector `y` — not just in expectation. Lifted to
   the Galerkin quadratic (`cvmGalerkinHeadQuadratic_le`), this gives
   `0 ≤ Q_{d,K}^head(ω) ≤ Q_{d,K}(ω)` for *every* sample path `ω`, no integrability or
   distributional argument needed.
2. **Exact rational residual trace** (`residualTraceRat`, `residualTraceRat_cast`): the
   quantity `τ_K = tr(B_K) − tr(VᵀB_KV)` a generator claims is computed exactly in `ℚ`
   and its real cast is proved to equal the honest real-valued trace residual
   `tr(B_K·(1 − VVᵀ))`.

**Left open, on purpose:** the *expectation* identity `E[Q_{d,K} − Q_{d,K}^head] = τ_K`
and the resulting tail-probability coupling
`P(Q_{d,K} > q) ≤ P(Q_{d,K}^head > q − s) + τ_K/s` are design item 7 ("head-tail
compression certificate"), a separate later file — they need the second-moment/trace
machinery for the limiting Gaussian law, which is a materially larger undertaking than
the two pure-algebra facts above and was never claimed to belong to item 3.

## Route

`cvmGalerkinQuadratic_eq_active_sum` (`CvMGalerkinActiveGrid.lean`) already rewrites
`Q_{d,K}(G)` as a constant `1/(2^d·m^d)` times the *unweighted* sum of squares
`Σ_p G(activeGridPoint m p.1 p.2)²` over the active grid `CvMGalerkinActiveIndex d m`
(`m = 4^K`) — i.e. exactly `y ⬝ᵥ y` for `y := fun p => G(activeGridPoint m p.1 p.2)`. So
the head quadratic is simply the same constant times `‖Vᵀy‖²`, and the pointwise bound
follows immediately from the linear-algebra fact once the two representations are lined
up (`Finset.sum_congr` turning `Σ (y i)^2` into `y ⬝ᵥ y`).

## What this closes

* `dotProduct_transpose_mulVec_le` — the pointwise contraction fact for any real
  orthonormal embedding.
* `trace_sub_head_trace_eq` — the algebraic trace-residual identity.
* `verifyOrthonormalRat`, `headCovarianceRat`, `residualTraceRat`,
  `residualTraceRat_cast` — the rational certificate layer and its correctness proof.
* **`cvmGalerkinHeadQuadratic`**, **`cvmGalerkinHeadQuadratic_le`** — the compressed
  quadratic and its pointwise sandwich `0 ≤ Q^head ≤ Q`.

## What remains open

Design item 7 (`CvMGalerkinHeadTailCompression.lean` or similar, not started here): the
expectation identity `E[Q_{d,K} − Q_{d,K}^head] = τ_K` and the tail-probability coupling
inequalities, over the limiting Gaussian law `cvmLimitProcess d`.
-/
import Mathlib
import SteinGate.CvM.CvMGalerkinActiveGrid
import SteinGate.CvM.CvMGalerkinRationalMatrix

namespace SteinGate

open Matrix

variable {d : ℕ}

section HeadCompressionAlgebra

variable {m r : Type*} [Fintype m] [Fintype r] [DecidableEq m] [DecidableEq r]

/-- **Pointwise norm contraction.** For any real matrix `V` with orthonormal columns
(`VᵀV = 1`), the compressed vector `Vᵀy` never has larger squared norm than `y` itself —
`VVᵀ` is an orthogonal projection, and `y ⬝ᵥ y − y ⬝ᵥ (VVᵀ *ᵥ y) = ‖(1−VVᵀ) *ᵥ y‖² ≥ 0`. -/
theorem dotProduct_transpose_mulVec_le (V : Matrix m r ℝ) (hV : Vᵀ * V = 1) (y : m → ℝ) :
    (Vᵀ *ᵥ y) ⬝ᵥ (Vᵀ *ᵥ y) ≤ y ⬝ᵥ y := by
  set P : Matrix m m ℝ := V * Vᵀ with hPdef
  have hPsymm : Pᵀ = P := by rw [hPdef, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPidem : P * P = P := by
    rw [hPdef, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V Vᵀ, hV, Matrix.one_mul]
  have hsymm : (1 - P)ᵀ = 1 - P := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hPsymm]
  have hvecMulQ : ∀ x : m → ℝ, x ᵥ* (1 - P) = (1 - P) *ᵥ x := by
    intro x; conv_lhs => rw [← hsymm]
    exact Matrix.vecMul_transpose (1 - P) x
  have h1 : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPidem]
    simp
  have hlhs : (Vᵀ *ᵥ y) ⬝ᵥ (Vᵀ *ᵥ y) = y ⬝ᵥ (P *ᵥ y) := by
    rw [Matrix.dotProduct_mulVec (Vᵀ *ᵥ y) Vᵀ y, Matrix.vecMul_transpose,
      Matrix.mulVec_mulVec y V Vᵀ, ← hPdef, dotProduct_comm]
  rw [hlhs]
  have hsub : y - P *ᵥ y = (1 - P) *ᵥ y := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have hexpand : (1 - P) *ᵥ y = (1 - P) *ᵥ ((1 - P) *ᵥ y) := by
    conv_lhs => rw [← h1]
    exact (Matrix.mulVec_mulVec y (1 - P) (1 - P)).symm
  have hstep : y ⬝ᵥ y - y ⬝ᵥ (P *ᵥ y) = ((1 - P) *ᵥ y) ⬝ᵥ ((1 - P) *ᵥ y) := by
    calc y ⬝ᵥ y - y ⬝ᵥ (P *ᵥ y)
        = y ⬝ᵥ ((1 - P) *ᵥ y) := by rw [← dotProduct_sub, hsub]
      _ = y ⬝ᵥ ((1 - P) *ᵥ ((1 - P) *ᵥ y)) := by conv_lhs => rw [hexpand]
      _ = ((1 - P) *ᵥ y) ⬝ᵥ ((1 - P) *ᵥ y) := by
          rw [Matrix.dotProduct_mulVec y (1 - P) ((1 - P) *ᵥ y), hvecMulQ y]
  have hnn : 0 ≤ ((1 - P) *ᵥ y) ⬝ᵥ ((1 - P) *ᵥ y) := by
    unfold dotProduct
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  linarith [hstep, hnn]

omit [DecidableEq r] in
/-- **The trace-residual algebraic identity.** `tr(C) − tr(VᵀCV) = tr(C·(1 − VVᵀ))`: the
piece of `C`'s trace a rank-`r` compression by `V` throws away is exactly the trace of `C`
weighted by the complementary projection `1 − VVᵀ`. Holds for any `C`, `V` — no
orthonormality of `V` is needed here (only for the pointwise bound above). -/
theorem trace_sub_head_trace_eq (V : Matrix m r ℝ) (C : Matrix m m ℝ) :
    C.trace - (Vᵀ * C * V).trace = (C * (1 - V * Vᵀ)).trace := by
  have hcyc : (Vᵀ * C * V).trace = (C * (V * Vᵀ)).trace := by
    rw [Matrix.trace_mul_comm (Vᵀ * C) V, ← Matrix.mul_assoc, Matrix.trace_mul_comm (V * Vᵀ) C]
  rw [hcyc, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]

end HeadCompressionAlgebra

/-- **Rational orthonormality check** for an externally supplied head basis: exactly
`VᵀV = 1`, checked by exact rational equality (`native_decide`-friendly). -/
def verifyOrthonormalRat {n rk : ℕ} (V : Matrix (Fin n) (Fin rk) ℚ) : Bool :=
  decide (Vᵀ * V = 1)

/-- **The rational head covariance** `S = VᵀCV`, computed exactly in `ℚ`. -/
def headCovarianceRat {n rk : ℕ} (V : Matrix (Fin n) (Fin rk) ℚ) (C : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin rk) (Fin rk) ℚ :=
  Vᵀ * C * V

/-- **The certified residual trace** `τ = tr(C) − tr(S)`, computed exactly in `ℚ` — the
quantity an external generator claims bounds the head compression's discarded mass. -/
def residualTraceRat {n rk : ℕ} (V : Matrix (Fin n) (Fin rk) ℚ) (C : Matrix (Fin n) (Fin n) ℚ) :
    ℚ :=
  C.trace - (headCovarianceRat V C).trace

/-- **Soundness of the rational residual trace**: its real cast equals the honest
real-valued trace residual `tr(C̃·(1 − ṼṼᵀ))` of the cast matrices. -/
theorem residualTraceRat_cast {n rk : ℕ} (V : Matrix (Fin n) (Fin rk) ℚ)
    (C : Matrix (Fin n) (Fin n) ℚ) :
    ((residualTraceRat V C : ℚ) : ℝ)
      = ((C.map (Rat.castHom ℝ : ℚ →+* ℝ))
          * (1 - (V.map (Rat.castHom ℝ : ℚ →+* ℝ)) * (V.map (Rat.castHom ℝ : ℚ →+* ℝ))ᵀ)).trace
        := by
  set Vr : Matrix (Fin n) (Fin rk) ℝ := V.map (Rat.castHom ℝ : ℚ →+* ℝ) with hVrdef
  set Cr : Matrix (Fin n) (Fin n) ℝ := C.map (Rat.castHom ℝ : ℚ →+* ℝ) with hCrdef
  rw [← trace_sub_head_trace_eq Vr Cr]
  unfold residualTraceRat headCovarianceRat
  have hT : (Vᵀ).map (Rat.castHom ℝ : ℚ →+* ℝ) = Vrᵀ := by
    ext i j; simp [Matrix.transpose_apply, Matrix.map_apply, hVrdef]
  have hS : (Vᵀ * C * V).map (Rat.castHom ℝ : ℚ →+* ℝ) = Vrᵀ * Cr * Vr := by
    rw [hVrdef, hCrdef, ← hT, Matrix.map_mul (f := (Rat.castHom ℝ : ℚ →+* ℝ)),
      Matrix.map_mul (f := (Rat.castHom ℝ : ℚ →+* ℝ))]
  have e1 : ((C.trace : ℚ) : ℝ) = Cr.trace := by
    rw [hCrdef, ← AddMonoidHom.map_trace (Rat.castHom ℝ : ℚ →+* ℝ) C]; rfl
  have e2 : (((Vᵀ * C * V).trace : ℚ) : ℝ) = (Vrᵀ * Cr * Vr).trace := by
    rw [← hS, ← AddMonoidHom.map_trace (Rat.castHom ℝ : ℚ →+* ℝ) (Vᵀ * C * V)]; rfl
  rw [Rat.cast_sub, e1, e2]

/-- **The compressed (head) Galerkin quadratic.** `cvmGalerkinQuadratic_eq_active_sum`
rewrites `Q_{d,K}(G)` as the constant `1/(2^d·m^d)` times the *unweighted* squared norm of
`y := fun p => G(activeGridPoint m p.1 p.2)` on the active grid (`m = 4^K`); the head
quadratic is the same constant times the squared norm of the compression `Vᵀy` by an
`r`-column basis `V` on that same active-grid index type. -/
noncomputable def cvmGalerkinHeadQuadratic {rk : ℕ} (K : ℕ)
    (V : Matrix (CvMGalerkinActiveIndex d (4 ^ K)) (Fin rk) ℝ) (G : CvMIndex d → ℝ) : ℝ :=
  (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) *
    ((Vᵀ *ᵥ (fun p => G (activeGridPoint (4 ^ K) p.1 p.2))) ⬝ᵥ
      (Vᵀ *ᵥ (fun p => G (activeGridPoint (4 ^ K) p.1 p.2))))

/-- **The pointwise compression sandwich**: for *every* sample path `G` (no integrability
or distributional hypothesis needed), `0 ≤ Q_{d,K}^head(G) ≤ Q_{d,K}(G)`, provided `V` has
orthonormal columns. This is the fact that lets an inertia certificate be applied only to
the small head matrix, never the full `N×N` Galerkin matrix: whatever spectral/tail
information is certified about `Q_{d,K}^head` transfers to a one-sided bound on
`Q_{d,K}` itself, pointwise, for free. -/
theorem cvmGalerkinHeadQuadratic_le {rk : ℕ} (K : ℕ)
    (V : Matrix (CvMGalerkinActiveIndex d (4 ^ K)) (Fin rk) ℝ) (hV : Vᵀ * V = 1)
    (G : CvMIndex d → ℝ) :
    0 ≤ cvmGalerkinHeadQuadratic K V G ∧
      cvmGalerkinHeadQuadratic K V G ≤ cvmGalerkinQuadratic (cvmIndexMeasure d) K G := by
  set y : CvMGalerkinActiveIndex d (4 ^ K) → ℝ := fun p => G (activeGridPoint (4 ^ K) p.1 p.2)
    with hydef
  set c : ℝ := 1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d) with hcdef
  have hc : 0 ≤ c := by
    rw [hcdef]
    positivity
  have hQ : cvmGalerkinQuadratic (cvmIndexMeasure d) K G = c * (y ⬝ᵥ y) := by
    rw [cvmGalerkinQuadratic_eq_active_sum, ← hcdef]
    congr 1
    unfold dotProduct
    exact Finset.sum_congr rfl (fun p _ => sq (y p) ▸ rfl)
  have hhead : cvmGalerkinHeadQuadratic K V G = c * ((Vᵀ *ᵥ y) ⬝ᵥ (Vᵀ *ᵥ y)) := by
    unfold cvmGalerkinHeadQuadratic
    rw [← hydef, ← hcdef]
  rw [hhead, hQ]
  refine ⟨mul_nonneg hc ?_, mul_le_mul_of_nonneg_left ?_ hc⟩
  · unfold dotProduct
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  · exact dotProduct_transpose_mulVec_le V hV y

end SteinGate
