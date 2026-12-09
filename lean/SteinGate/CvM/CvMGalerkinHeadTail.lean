/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The head-tail compression certificate (numerics item 7)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12, numerical
certification layer, design item 7. `CvMGalerkinRationalHead.lean` proved the *pointwise*
half of the head-compression story (`0 ≤ Q_{d,K}^head(ω) ≤ Q_{d,K}(ω)` for every sample
path, no probability needed) and deliberately left the *expectation* identity and the
resulting tail-probability coupling open. This file closes that gap.

## Route

1. **Cross-moment bridge** (`cvmLimitProcess_cross_moment_eval`): `E[ω(a)·ω(b)] = CvMCov
   a b`, from `covariance_eq_sub` (needs `MemLp 2` for both coordinates, already certified
   by `cvmLimitProcess_memLp_eval`) plus the already-proved zero-mean fact
   (`cvmLimitProcess_integral_eval`) and the covariance identification
   (`cvmLimitProcess_covariance_eval`).
2. **General quadratic-form expectation** (`integral_dotProduct_mulVec_eq_trace_mul_cov`,
   `integrable_dotProduct_mulVec`): for *any* finite index type `ι`, points `x : ι →
   CvMIndex d`, and matrix `A`, `y ⬝ᵥ (A *ᵥ y)` (`y p := ω (x p)`) is integrable and
   `E[y ⬝ᵥ (A *ᵥ y)] = tr(A · Cov)`, `Cov p q := CvMCov (x p) (x q)` — the textbook "trace
   trick" `E[YᵀAY] = tr(A·Cov(Y))` for a mean-zero vector, proved by direct double-sum
   expansion and swapping the (finite) sum with the integral, rather than assumed.
3. Specializing this to the active grid (`ι = CvMGalerkinActiveIndex d m`, `A = 1` and `A =
   V·Vᵀ` respectively) gives `E[Q_{d,K}] = tr(B_K)` and `E[Q_{d,K}^{head}] = tr(VᵀB_KV)`,
   where `B_K := c • cvmGalerkinActiveCovMatrix d m` is the active-grid-restricted weighted
   covariance matrix (`c = 1/(2^d·m^d)`, the constant active-grid weight established in
   `CvMGalerkinActiveGrid.lean`). Combined with `trace_sub_head_trace_eq`
   (`CvMGalerkinRationalHead.lean`) this gives the expectation identity
   `E[Q_{d,K} − Q_{d,K}^{head}] = τ_K`.
4. **Markov's inequality** (`mul_meas_ge_le_integral_of_nonneg`) turns step 3 into
   `P(Q_{d,K} − Q_{d,K}^{head} ≥ s) ≤ τ_K/s` for `s > 0`.
5. Combined with the *pointwise* sandwich from `CvMGalerkinRationalHead.lean`, this gives
   the final coupling: `P(Q_{d,K}^{head} > q) ≤ P(Q_{d,K} > q) ≤ P(Q_{d,K}^{head} > q − s) +
   τ_K/s`.

`RationalCongruenceCertificate` (`Numerics/RationalCongruence.lean`) stays completely
outside this module — per the standing scoping instruction it is applied only to the small
head matrix `S − t·I_r`, never here, never to the full `N×N` Galerkin matrix. This file
supplies the residual-tail correction that makes that scoping sound.

## What this closes

* `cvmLimitProcess_cross_moment_eval` — the cross-moment bridge.
* `integrable_dotProduct_mulVec`, `integral_dotProduct_mulVec_eq_trace_mul_cov` — the
  general trace-trick identity, with its own integrability certificate.
* `cvmGalerkinActiveCovMatrix`, `cvmGalerkinActiveWeightedCovMatrix` (`B_K`, restricted to
  the active grid) — real-valued matrices matching `cvmGalerkinRatMatrix`'s real cast.
* **`integral_cvmGalerkinQuadratic_eq_trace`**, **`integral_cvmGalerkinHeadQuadratic_eq_trace`**
  — `E[Q_{d,K}] = tr(B_K)`, `E[Q_{d,K}^{head}] = tr(VᵀB_KV)`.
* **`integral_cvmGalerkinQuadratic_sub_head_eq_residualTrace`** — the expectation identity
  `E[Q_{d,K} − Q_{d,K}^{head}] = τ_K`.
* **`cvmGalerkinQuadratic_sub_head_measure_ge_le`** — the Markov tail bound.
* **`cvmGalerkinQuadratic_tail_coupling`** — the final two-sided coupling inequality.
-/
import Mathlib
import SteinGate.CvM.CvMGalerkinRationalHead
import SteinGate.CvM.CvMLimitHatCoordinateModification

namespace SteinGate

open MeasureTheory ProbabilityTheory Matrix

variable {d : ℕ} [Nonempty (CvMIndex d)]

/-- **The cross-moment bridge.** Since `cvmLimitProcess d` is mean-zero at every
coordinate, the raw second moment `E[ω(a)·ω(b)]` equals the covariance `CvMCov a b`
directly (no centering correction needed). -/
theorem cvmLimitProcess_cross_moment_eval (a b : CvMIndex d) :
    ∫ ω : CvMIndex d → ℝ, ω a * ω b ∂(cvmLimitProcess d) = CvMCov a b := by
  have h := covariance_eq_sub (cvmLimitProcess_memLp_eval a) (cvmLimitProcess_memLp_eval b)
  rw [cvmLimitProcess_covariance_eval a b, cvmLimitProcess_integral_eval a,
    cvmLimitProcess_integral_eval b, mul_zero, sub_zero] at h
  exact h.symm

section TraceTrick

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → CvMIndex d) (A : Matrix ι ι ℝ)

omit [Nonempty (CvMIndex d)] [DecidableEq ι] in
private theorem dotProduct_mulVec_expand (ω : CvMIndex d → ℝ) :
    (fun p => ω (x p)) ⬝ᵥ (A *ᵥ (fun p => ω (x p)))
      = ∑ p, ∑ q, A p q * (ω (x p) * ω (x q)) := by
  simp only [dotProduct, Matrix.mulVec_apply, Matrix.row_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

omit [Nonempty (CvMIndex d)] [Fintype ι] [DecidableEq ι] in
private theorem dotProduct_mulVec_term_integrable (p q : ι) :
    Integrable (fun ω : CvMIndex d → ℝ => A p q * (ω (x p) * ω (x q))) (cvmLimitProcess d) :=
  ((cvmLimitProcess_memLp_eval (x p)).integrable_mul
    (cvmLimitProcess_memLp_eval (x q))).const_mul _

omit [Nonempty (CvMIndex d)] [DecidableEq ι] in
/-- **Integrability of the quadratic form** `y ⬝ᵥ (A *ᵥ y)`, `y p := ω (x p)`. -/
theorem integrable_dotProduct_mulVec :
    Integrable (fun ω : CvMIndex d → ℝ => (fun p => ω (x p)) ⬝ᵥ (A *ᵥ (fun p => ω (x p))))
      (cvmLimitProcess d) := by
  simp_rw [dotProduct_mulVec_expand x A]
  exact integrable_finsetSum Finset.univ
    (fun p _ => integrable_finsetSum Finset.univ (fun q _ => dotProduct_mulVec_term_integrable x A p q))

omit [DecidableEq ι] in
/-- **The trace trick.** `E[y ⬝ᵥ (A *ᵥ y)] = tr(A · Cov)`, `Cov p q := CvMCov (x p) (x q)`
— proved by expanding the quadratic form into a finite double sum, swapping the (finite)
sum with the integral via the cross-moment bridge, and folding the result back into a
trace using `CvMCov`'s symmetry. -/
theorem integral_dotProduct_mulVec_eq_trace_mul_cov :
    ∫ ω : CvMIndex d → ℝ,
        (fun p => ω (x p)) ⬝ᵥ (A *ᵥ (fun p => ω (x p))) ∂(cvmLimitProcess d)
      = (A * Matrix.of (fun p q => CvMCov (x p) (x q))).trace := by
  simp_rw [dotProduct_mulVec_expand x A]
  rw [integral_finsetSum Finset.univ
    (fun p _ => integrable_finsetSum Finset.univ (fun q _ => dotProduct_mulVec_term_integrable x A p q))]
  have hstep2 : ∀ p : ι, ∫ ω : CvMIndex d → ℝ, ∑ q, A p q * (ω (x p) * ω (x q))
      ∂(cvmLimitProcess d) = ∑ q, A p q * CvMCov (x p) (x q) := by
    intro p
    rw [integral_finsetSum Finset.univ (fun q _ => dotProduct_mulVec_term_integrable x A p q)]
    apply Finset.sum_congr rfl
    intro q _
    rw [integral_const_mul, cvmLimitProcess_cross_moment_eval]
  simp_rw [hstep2]
  unfold Matrix.trace Matrix.diag
  apply Finset.sum_congr rfl
  intro p _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro q _
  rw [Matrix.of_apply, cvmCov_symmetric (x q) (x p)]

end TraceTrick

/-- **The active-grid covariance matrix.** The real-valued covariance restricted to the
active grid `CvMGalerkinActiveIndex d m` — matches the real cast of `cvmGalerkinRatMatrix`
(`CvMGalerkinRationalMatrix.lean`), rebuilt directly here to avoid re-importing the
rational layer's `native_decide`-facing API into a probabilistic argument. -/
noncomputable def cvmGalerkinActiveCovMatrix (d m : ℕ) :
    Matrix (CvMGalerkinActiveIndex d m) (CvMGalerkinActiveIndex d m) ℝ :=
  Matrix.of (fun p q => CvMCov (activeGridPoint m p.1 p.2) (activeGridPoint m q.1 q.2))

/-- **`B_K`, restricted to the active grid.** Since every active-grid point carries the
same constant weight `c = 1/(2^d·m^d)` (`cvmGalerkinWeight_eq_active_constant`), the
weighted covariance matrix on the active grid is simply `c` times the plain covariance
matrix — no diagonal weight matrix needed, unlike the boundary-inclusive
`cvmGalerkinWeightedCovMatrix`. -/
noncomputable def cvmGalerkinActiveWeightedCovMatrix (d K : ℕ) :
    Matrix (CvMGalerkinActiveIndex d (4 ^ K)) (CvMGalerkinActiveIndex d (4 ^ K)) ℝ :=
  (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) • cvmGalerkinActiveCovMatrix d (4 ^ K)

/-- **`E[Q_{d,K}] = tr(B_K)`.** -/
theorem integral_cvmGalerkinQuadratic_eq_trace (K : ℕ) :
    ∫ ω : CvMIndex d → ℝ, cvmGalerkinQuadratic (cvmIndexMeasure d) K ω ∂(cvmLimitProcess d)
      = (cvmGalerkinActiveWeightedCovMatrix d K).trace := by
  set m := 4 ^ K with hmdef
  set c : ℝ := 1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d) with hcdef
  have hQ : ∀ ω : CvMIndex d → ℝ, cvmGalerkinQuadratic (cvmIndexMeasure d) K ω
      = c * ((fun p : CvMGalerkinActiveIndex d m => ω (activeGridPoint m p.1 p.2))
        ⬝ᵥ ((1 : Matrix (CvMGalerkinActiveIndex d m) (CvMGalerkinActiveIndex d m) ℝ) *ᵥ
          (fun p => ω (activeGridPoint m p.1 p.2)))) := by
    intro ω
    rw [cvmGalerkinQuadratic_eq_active_sum, Matrix.one_mulVec, ← hcdef]
    congr 1
    unfold dotProduct
    exact Finset.sum_congr rfl (fun p _ => sq (ω (activeGridPoint m p.1 p.2)) ▸ rfl)
  simp_rw [hQ]
  rw [integral_const_mul,
    integral_dotProduct_mulVec_eq_trace_mul_cov (fun p : CvMGalerkinActiveIndex d m =>
      activeGridPoint m p.1 p.2) 1,
    Matrix.one_mul]
  unfold cvmGalerkinActiveWeightedCovMatrix cvmGalerkinActiveCovMatrix
  rw [Matrix.trace_smul, hcdef, hmdef]
  rfl

/-- **`E[Q_{d,K}^{head}] = tr(VᵀB_KV)`.** -/
theorem integral_cvmGalerkinHeadQuadratic_eq_trace {rk : ℕ} (K : ℕ)
    (V : Matrix (CvMGalerkinActiveIndex d (4 ^ K)) (Fin rk) ℝ) :
    ∫ ω : CvMIndex d → ℝ, cvmGalerkinHeadQuadratic K V ω ∂(cvmLimitProcess d)
      = (Vᵀ * cvmGalerkinActiveWeightedCovMatrix d K * V).trace := by
  set c : ℝ := 1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d) with hcdef
  have hHead : ∀ ω : CvMIndex d → ℝ, cvmGalerkinHeadQuadratic K V ω
      = c * ((fun p : CvMGalerkinActiveIndex d (4 ^ K) => ω (activeGridPoint (4 ^ K) p.1 p.2))
        ⬝ᵥ ((V * Vᵀ) *ᵥ (fun p => ω (activeGridPoint (4 ^ K) p.1 p.2)))) := by
    intro ω
    unfold cvmGalerkinHeadQuadratic
    rw [← hcdef]
    congr 1
    rw [Matrix.dotProduct_mulVec (Vᵀ *ᵥ (fun p => ω (activeGridPoint (4 ^ K) p.1 p.2))) Vᵀ
        (fun p => ω (activeGridPoint (4 ^ K) p.1 p.2)),
      Matrix.vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  simp_rw [hHead]
  rw [integral_const_mul,
    integral_dotProduct_mulVec_eq_trace_mul_cov (fun p : CvMGalerkinActiveIndex d (4 ^ K) =>
      activeGridPoint (4 ^ K) p.1 p.2) (V * Vᵀ)]
  show c * (V * Vᵀ * cvmGalerkinActiveCovMatrix d (4 ^ K)).trace
      = (Vᵀ * cvmGalerkinActiveWeightedCovMatrix d K * V).trace
  unfold cvmGalerkinActiveWeightedCovMatrix
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← hcdef]
  congr 1
  have hd : (cvmGalerkinActiveCovMatrix d (4 ^ K) * (1 - V * Vᵀ)).trace
      = (cvmGalerkinActiveCovMatrix d (4 ^ K)).trace
        - (cvmGalerkinActiveCovMatrix d (4 ^ K) * (V * Vᵀ)).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
  have hcyc := trace_sub_head_trace_eq V (cvmGalerkinActiveCovMatrix d (4 ^ K))
  rw [hd] at hcyc
  rw [Matrix.trace_mul_comm (V * Vᵀ) (cvmGalerkinActiveCovMatrix d (4 ^ K))]
  linarith [hcyc]

omit [Nonempty (CvMIndex d)] in
/-- **Integrability of `Q_{d,K}^{head}`.** -/
theorem integrable_cvmGalerkinHeadQuadratic {rk : ℕ} (K : ℕ)
    (V : Matrix (CvMGalerkinActiveIndex d (4 ^ K)) (Fin rk) ℝ) :
    Integrable (cvmGalerkinHeadQuadratic K V) (cvmLimitProcess d) := by
  set c : ℝ := 1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d) with hcdef
  have hHead : ∀ ω : CvMIndex d → ℝ, cvmGalerkinHeadQuadratic K V ω
      = c * ((fun p : CvMGalerkinActiveIndex d (4 ^ K) => ω (activeGridPoint (4 ^ K) p.1 p.2))
        ⬝ᵥ ((V * Vᵀ) *ᵥ (fun p => ω (activeGridPoint (4 ^ K) p.1 p.2)))) := by
    intro ω
    unfold cvmGalerkinHeadQuadratic
    rw [← hcdef]
    congr 1
    rw [Matrix.dotProduct_mulVec (Vᵀ *ᵥ (fun p => ω (activeGridPoint (4 ^ K) p.1 p.2))) Vᵀ
        (fun p => ω (activeGridPoint (4 ^ K) p.1 p.2)),
      Matrix.vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
  rw [funext hHead]
  exact (integrable_dotProduct_mulVec (fun p : CvMGalerkinActiveIndex d (4 ^ K) =>
    activeGridPoint (4 ^ K) p.1 p.2) (V * Vᵀ)).const_mul _

/-- **The expectation identity `E[Q_{d,K} − Q_{d,K}^{head}] = τ_K`.** Combines the two
trace expectations with the algebraic residual-trace identity
(`trace_sub_head_trace_eq`), applied to the active-grid `B_K`. -/
theorem integral_cvmGalerkinQuadratic_sub_head_eq_residualTrace {rk : ℕ} (hd : 1 ≤ d) (K : ℕ)
    (V : Matrix (CvMGalerkinActiveIndex d (4 ^ K)) (Fin rk) ℝ) :
    ∫ ω : CvMIndex d → ℝ,
        (cvmGalerkinQuadratic (cvmIndexMeasure d) K ω - cvmGalerkinHeadQuadratic K V ω)
        ∂(cvmLimitProcess d)
      = (cvmGalerkinActiveWeightedCovMatrix d K).trace
          - (Vᵀ * cvmGalerkinActiveWeightedCovMatrix d K * V).trace := by
  rw [integral_sub (integrable_cvmGalerkinQuadratic (μ := cvmIndexMeasure d) (hd := hd) (K := K))
    (integrable_cvmGalerkinHeadQuadratic K V), integral_cvmGalerkinQuadratic_eq_trace,
    integral_cvmGalerkinHeadQuadratic_eq_trace]

omit [Nonempty (CvMIndex d)] in
/-- **Nonnegativity of the compression residual** `Q_{d,K} − Q_{d,K}^{head}`, pointwise —
immediate from `cvmGalerkinHeadQuadratic_le`. -/
theorem cvmGalerkinQuadratic_sub_head_nonneg {rk : ℕ} (K : ℕ)
    (V : Matrix (CvMGalerkinActiveIndex d (4 ^ K)) (Fin rk) ℝ) (hV : Vᵀ * V = 1)
    (ω : CvMIndex d → ℝ) :
    0 ≤ cvmGalerkinQuadratic (cvmIndexMeasure d) K ω - cvmGalerkinHeadQuadratic K V ω :=
  sub_nonneg.mpr (cvmGalerkinHeadQuadratic_le K V hV ω).2

/-- **The Markov tail bound**: `P(Q_{d,K} − Q_{d,K}^{head} ≥ s) ≤ τ_K/s` for `s > 0`, where
`τ_K = tr(B_K) − tr(VᵀB_KV)` is the residual trace. -/
theorem cvmGalerkinQuadratic_sub_head_measure_ge_le {rk : ℕ} (hd : 1 ≤ d) (K : ℕ)
    (V : Matrix (CvMGalerkinActiveIndex d (4 ^ K)) (Fin rk) ℝ) (hV : Vᵀ * V = 1) (s : ℝ)
    (hs : 0 < s) :
    (cvmLimitProcess d).real
        {ω | s ≤ cvmGalerkinQuadratic (cvmIndexMeasure d) K ω - cvmGalerkinHeadQuadratic K V ω}
      ≤ ((cvmGalerkinActiveWeightedCovMatrix d K).trace
          - (Vᵀ * cvmGalerkinActiveWeightedCovMatrix d K * V).trace) / s := by
  have hmono := mul_meas_ge_le_integral_of_nonneg
    (f := fun ω => cvmGalerkinQuadratic (cvmIndexMeasure d) K ω - cvmGalerkinHeadQuadratic K V ω)
    (ae_of_all _ (cvmGalerkinQuadratic_sub_head_nonneg K V hV))
    ((integrable_cvmGalerkinQuadratic (μ := cvmIndexMeasure d) (hd := hd) (K := K)).sub
      (integrable_cvmGalerkinHeadQuadratic K V)) s
  rw [integral_cvmGalerkinQuadratic_sub_head_eq_residualTrace hd K V] at hmono
  rwa [le_div_iff₀ hs, mul_comm]

/-- **The final two-sided tail-probability coupling.** For `s > 0`:
`P(Q_{d,K}^{head} > q) ≤ P(Q_{d,K} > q) ≤ P(Q_{d,K}^{head} > q − s) + τ_K/s`. The lower bound
is the pointwise sandwich (`cvmGalerkinHeadQuadratic_le`) alone; the upper bound combines it
with the Markov residual-tail bound: whenever `Q_{d,K} > q` but `Q_{d,K}^{head} ≤ q − s`, the
residual `Q_{d,K} − Q_{d,K}^{head}` exceeds `s`. -/
theorem cvmGalerkinQuadratic_tail_coupling {rk : ℕ} (hd : 1 ≤ d) (K : ℕ)
    (V : Matrix (CvMGalerkinActiveIndex d (4 ^ K)) (Fin rk) ℝ) (hV : Vᵀ * V = 1) (q s : ℝ)
    (hs : 0 < s) :
    (cvmLimitProcess d).real {ω | q < cvmGalerkinHeadQuadratic K V ω}
        ≤ (cvmLimitProcess d).real {ω | q < cvmGalerkinQuadratic (cvmIndexMeasure d) K ω}
      ∧ (cvmLimitProcess d).real {ω | q < cvmGalerkinQuadratic (cvmIndexMeasure d) K ω}
        ≤ (cvmLimitProcess d).real {ω | q - s < cvmGalerkinHeadQuadratic K V ω}
          + ((cvmGalerkinActiveWeightedCovMatrix d K).trace
              - (Vᵀ * cvmGalerkinActiveWeightedCovMatrix d K * V).trace) / s := by
  constructor
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    exact lt_of_lt_of_le hω (cvmGalerkinHeadQuadratic_le K V hV ω).2
  · have hset : {ω : CvMIndex d → ℝ | q < cvmGalerkinQuadratic (cvmIndexMeasure d) K ω}
        ⊆ {ω | q - s < cvmGalerkinHeadQuadratic K V ω}
          ∪ {ω | s ≤ cvmGalerkinQuadratic (cvmIndexMeasure d) K ω - cvmGalerkinHeadQuadratic K V ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      by_cases hcase : q - s < cvmGalerkinHeadQuadratic K V ω
      · exact Or.inl hcase
      · push Not at hcase
        exact Or.inr (by simp only [Set.mem_ofPred_eq]; linarith)
    calc (cvmLimitProcess d).real {ω | q < cvmGalerkinQuadratic (cvmIndexMeasure d) K ω}
        ≤ (cvmLimitProcess d).real
            ({ω | q - s < cvmGalerkinHeadQuadratic K V ω}
              ∪ {ω | s ≤ cvmGalerkinQuadratic (cvmIndexMeasure d) K ω
                  - cvmGalerkinHeadQuadratic K V ω}) := measureReal_mono hset (measure_ne_top _ _)
      _ ≤ (cvmLimitProcess d).real {ω | q - s < cvmGalerkinHeadQuadratic K V ω}
          + (cvmLimitProcess d).real
              {ω | s ≤ cvmGalerkinQuadratic (cvmIndexMeasure d) K ω
                - cvmGalerkinHeadQuadratic K V ω} := measureReal_union_le _ _
      _ ≤ _ := by
          gcongr
          exact cvmGalerkinQuadratic_sub_head_measure_ge_le hd K V hV s hs

end SteinGate
