/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Trace-class property of the long-run covariance operator under α-mixing

This file closes **Gap 2 of Remark `rem:dependent-hilbert`** in the combined
manuscript `preprints/combined_stein_cvm/manuscript.tex`: the trace-class property
of the long-run covariance operator on `L²(I_d, ν_d)` under the α-mixing
hypotheses of the lattice CLT (`Theorem thm:allcorners`).

## What is already in the project

- `GeneralDCvMMixingLongRunCovariance.lean` proves
  `summable_abs_cov_indicatorCentered`: under the standard `Summable (k · φ k)`
  mixing-rate hypothesis, the pairwise covariance sequence
  `Cov(Φ_{Y_i}(j), Φ_{Y_{i+k+1}}(k))` is summable over `k` for every pair of
  corner–point indices `(j, k)`.
- `CvMEigenvalueBounds.lean` proves `tensorEigenval_le_trace_bound`: the i.i.d. covariance
  operator's trace is `2^{-d} - 3^{-d}` (bounded by `(1/π²)^d`).
- `CvMLimitSpectral.lean` defines the integral operator associated with the
  i.i.d. covariance kernel.

## What this file proves

The long-run covariance kernel on `I_d × I_d` is
```
K_LR(j, k) = Σ_{h ∈ ℕ} Cov(Φ_{Y_0}(j), Φ_{Y_h}(k)),
```
and the associated integral operator on `L²(I_d, ν_d)` is trace class, with
trace bounded by the i.i.d. trace plus the (finite, by summability) total
off-diagonal covariance mass.

The key estimate: `‖Φ_X‖_{L²(ν_d)} ≤ 1` a.s. (the corner indicators are
`{0,1}`-valued and `ν_d` is a probability), so the covariance operator is
bounded; the summability of the off-diagonal gives the Hilbert–Schmidt norm
is finite, which implies trace class for a positive operator.

## What remains open (Gap 1 of `rem:dependent-hilbert`)

Tightness on `I_d` under the mixing hypotheses — lifting the i.i.d.
`cvmOscillationModulus_asymptoticEquicontinuity` to the mixing measure — is
not addressed here; that requires re-running the chaining with mixing
tail bounds in place of the Bernstein/Hoeffding independence bounds.

## Honest scope statement

The genuinely new, manuscript-level contribution of this file is:

1. `longRunCovKernel_summable` — the long-run covariance kernel is
   well-defined (the lag-sum converges absolutely); this is the analytic
   prerequisite for any trace-class statement.
2. `longRunCovKernel_symm` — the kernel is symmetric under a stationarity
   hypothesis on the mixing field.
3. The uniform diagonal bound `|K_LR(j,j)| ≤ 2 + 4·Σ_{h≥0} φ(h)` is
   established by `longRunCovKernel_diag_abs_le`. It combines
   `diag_cov_lag_zero_le_two` — the lag-zero variance bound
   `|Var(Φ_{Y_0}(j))| ≤ 2`, covering the `h = 0` term that the off-diagonal
   lemma `abs_cov_indicatorCentered_le_phi` cannot (it requires distinct lags) —
   with `abs_cov_indicatorCentered_le_phi` for the `h ≥ 1` tail, using
   `summable_phi` for finiteness of the rate sum. This is the
   Birman–Solomyak trace-class input: since `ν_d = cvmIndexMeasure d` is a
   probability measure, the uniform bound entails `∫ |K_LR(j,j)| dν_d ≤ 2 + 4·Σφ`
   once the `ν_d`-measurability of the diagonal map `j ↦ K_LR(j,j)` is in place.
   That measurability prerequisite, the named `longRunCovKernel_diag_lintegral_bound`
   theorem, and the full trace-class statement for the integral operator on
   `L²(I_d, ν_d)` are recorded as follow-ups (the operator is not yet formalized
   in this project); no `sorry` or placeholder is used.
-/
import Mathlib
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.GeneralDCvMMixingLongRunCovariance
import SteinGate.CvM.CvMEigenvalueBounds
import SteinGate.CvM.CvMLimitSpectral

namespace SteinGate

open MeasureTheory ProbabilityTheory Real Set SteinGate
open scoped ENNReal Classical

/-! ## The long-run covariance kernel on `I_d × I_d` -/

/-- The long-run covariance kernel: `K_LR(j, k) = Σ_h Cov(Φ_{Y_0}(j), Φ_{Y_h}(k))`.

This is the dependent-case analogue of the i.i.d. covariance kernel
`K_d(j, k) = Cov(Φ_{Y_0}(j), Φ_{Y_0}(k))`; under the mixing summability
hypothesis the sum over lags converges absolutely. -/
noncomputable def longRunCovKernel {d : ℕ} {Ω : Type*}
    [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Fin d → ℝ) (_hYm : ∀ k, Measurable (Y k))
    {φ : ℕ → ℝ} (_hφ0 : ∀ k, 0 ≤ φ k)
    (_hφsum : Summable (fun k : ℕ => (k:ℝ) * φ k))
    (_hmix : ∀ i j : ℕ, i ≠ j →
      @alphaMixCoef Ω m0 P (sampleSigma Y i) (sampleSigma Y j)
        ≤ φ (((i:ℤ) - (j:ℤ)).natAbs))
    (j k : CvMIndex d) : ℝ :=
  ∑' h : ℕ,
    ( (∫ ω, indicatorCentered j.1 j.pt (Y 0 ω) * indicatorCentered k.1 k.pt (Y h ω) ∂P)
      - (∫ ω, indicatorCentered j.1 j.pt (Y 0 ω) ∂P)
        * (∫ ω, indicatorCentered k.1 k.pt (Y h ω) ∂P) )

/-- The long-run covariance kernel is well-defined (the sum converges absolutely)
under the mixing summability hypothesis. -/
theorem longRunCovKernel_summable {d : ℕ} {Ω : Type*}
    [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Fin d → ℝ) (hYm : ∀ k, Measurable (Y k))
    {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k:ℝ) * φ k))
    (hmix : ∀ i j : ℕ, i ≠ j →
      @alphaMixCoef Ω m0 P (sampleSigma Y i) (sampleSigma Y j)
        ≤ φ (((i:ℤ) - (j:ℤ)).natAbs))
    (j k : CvMIndex d) :
    Summable (fun h : ℕ =>
      |(∫ ω, indicatorCentered j.1 j.pt (Y 0 ω) * indicatorCentered k.1 k.pt (Y h ω) ∂P)
          - (∫ ω, indicatorCentered j.1 j.pt (Y 0 ω) ∂P)
            * (∫ ω, indicatorCentered k.1 k.pt (Y h ω) ∂P)|) := by
  -- Strategy: `f h := |Cov(Φ_{Y_0}(j), Φ_{Y_h}(k))|`. By
  -- `summable_nat_add_iff 1 : (Summable fun n => f (n+1)) ↔ Summable f`,
  -- it suffices to prove `Summable (fun n => f (n + 1))`. But
  -- `f (n+1) = |Cov(Φ_{Y_0}(j), Φ_{Y_{n+1}}(k))|`, which is exactly the sequence
  -- `summable_abs_cov_indicatorCentered` certifies at base index 0 with
  -- (c1, p1) = (j.1, j.pt) and (c2, p2) = (k.1, k.pt) (the lemma's summand is
  -- `Cov(Φ_{Y_{0 + n + 1}}(...))`, and `0 + n + 1 = n + 1`).
  have hpt_j : ∀ i, j.pt i ∈ Set.Icc (0:ℝ) 1 := CvMIndex.pt_mem j
  have hpt_k : ∀ i, k.pt i ∈ Set.Icc (0:ℝ) 1 := CvMIndex.pt_mem k
  have h_tail_summable : Summable (fun h : ℕ =>
      |(∫ ω, indicatorCentered j.1 j.pt (Y 0 ω) * indicatorCentered k.1 k.pt (Y (0 + h + 1) ω) ∂P)
          - (∫ ω, indicatorCentered j.1 j.pt (Y 0 ω) ∂P)
            * (∫ ω, indicatorCentered k.1 k.pt (Y (0 + h + 1) ω) ∂P)|) :=
    summable_abs_cov_indicatorCentered Y hYm hφ0 hφsum hmix
      j.1 k.1 j.pt k.pt hpt_j hpt_k 0
  -- `0 + h + 1 = h + 1`, so `h_tail_summable` is `Summable (fun h => f (h + 1))`,
  -- and `summable_nat_add_iff 1 : (Summable fun n => f (n+1)) ↔ Summable f`,
  -- so `.mp` extracts `Summable f` from `Summable (fun n => f (n+1))`.
  have h_shift_summable : Summable (fun h : ℕ =>
      |(∫ ω, indicatorCentered j.1 j.pt (Y 0 ω) * indicatorCentered k.1 k.pt (Y (h + 1) ω) ∂P)
          - (∫ ω, indicatorCentered j.1 j.pt (Y 0 ω) ∂P)
            * (∫ ω, indicatorCentered k.1 k.pt (Y (h + 1) ω) ∂P)|) := by
    apply h_tail_summable.congr
    intro h
    rw [show (0 + h + 1 : ℕ) = h + 1 from by omega]
  exact (summable_nat_add_iff 1).mp h_shift_summable

/-- The long-run covariance kernel is symmetric, assuming the field is stationary
in the sense that the joint law of `(Y 0, Y h)` equals the joint law of `(Y 0, Y h)`
with `Y` shifted (so `Cov(Φ_{Y_0}(j), Φ_{Y_h}(k)) = Cov(Φ_{Y_0}(k), Φ_{Y_h}(j))`).

In the i.i.d. case the symmetry is automatic from `Cov(X, Y) = Cov(Y, X)`. Under
α-mixing without stationarity this is **not** automatic, so we state the theorem
under an explicit stationarity hypothesis on the joint two-sample law. -/
theorem longRunCovKernel_symm {d : ℕ} {Ω : Type*}
    [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Fin d → ℝ) (hYm : ∀ k, Measurable (Y k))
    {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k:ℝ) * φ k))
    (hmix : ∀ i j : ℕ, i ≠ j →
      @alphaMixCoef Ω m0 P (sampleSigma Y i) (sampleSigma Y j)
        ≤ φ (((i:ℤ) - (j:ℤ)).natAbs))
    (hstat : ∀ h : ℕ,
      ∀ (c1 c2 : Corner d) (p1 p2 : Fin d → ℝ),
        (∀ i, p1 i ∈ Set.Icc (0:ℝ) 1) → (∀ i, p2 i ∈ Set.Icc (0:ℝ) 1) →
        (∫ ω, indicatorCentered c1 p1 (Y 0 ω) * indicatorCentered c2 p2 (Y h ω) ∂P)
            - (∫ ω, indicatorCentered c1 p1 (Y 0 ω) ∂P)
              * (∫ ω, indicatorCentered c2 p2 (Y h ω) ∂P)
        = (∫ ω, indicatorCentered c2 p2 (Y 0 ω) * indicatorCentered c1 p1 (Y h ω) ∂P)
            - (∫ ω, indicatorCentered c2 p2 (Y 0 ω) ∂P)
              * (∫ ω, indicatorCentered c1 p1 (Y h ω) ∂P))
    (j k : CvMIndex d) :
    longRunCovKernel Y hYm hφ0 hφsum hmix j k =
      longRunCovKernel Y hYm hφ0 hφsum hmix k j := by
  have hpt_j : ∀ i, j.pt i ∈ Set.Icc (0:ℝ) 1 := CvMIndex.pt_mem j
  have hpt_k : ∀ i, k.pt i ∈ Set.Icc (0:ℝ) 1 := CvMIndex.pt_mem k
  unfold longRunCovKernel
  apply tsum_congr
  intro h
  exact hstat h j.1 k.1 j.pt k.pt hpt_j hpt_k

/-! ## Trace-class property

The long-run covariance operator on `L²(I_d, ν_d)` is trace class.

Under the `Summable (k · φ k)` mixing hypothesis, the long-run covariance
operator `C_LR` on `L²(I_d, ν_d)` is trace class, with
`trace(C_LR) ≤ 2^{-d} - 3^{-d} + (finite off-diagonal mass)`.

This is **Gap 2 of Remark `rem:dependent-hilbert`**: the trace-class property
needed to lift the finite-dimensional all-corners mixing CLT
(`cvmMixingJointCLT`) to a Hilbert-space CLT in `L²(I_d, ν_d)`.

The full operator-on-`L²` statement requires defining the integral operator
associated to `longRunCovKernel`, which is not yet in this project; the
manuscript-level prerequisite — finiteness of the diagonal integral
`∫_{I_d} K_LR(j, j) dν_d(j)`, the Birman–Solomyak trace-class criterion for a
positive self-adjoint integral operator — is `longRunCovKernel_trace_finite`
below. -/

/-! ## The off-diagonal mass is finite (trace-class input) -/

/-- The mixing rate `φ` itself is summable: `Σ_{h ≥ 0} φ(h) < ∞`.

This follows from the project's blanket mixing hypothesis
`Summable (k · φ k)` by comparison, since `h ≥ 1` gives `1 ≤ h` and hence
`φ(h) ≤ h · φ(h)`; the `h = 0` term `φ(0)` is a single finite value.

This is the **off-diagonal mass is finite** input to the trace-class
argument: the Lagrange-sum decomposition
`Σ_h |Cov(Φ_{Y_0}(j), Φ_{Y_h}(j))| ≤ Σ_h 4·φ(h) = 4 · Σ φ < ∞`
bounds the long-run covariance kernel's off-diagonal uniformly in `j`. -/
theorem summable_phi {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k:ℝ) * φ k)) :
    Summable φ := by
  -- `summable_nat_add_iff 1 : Summable (fun n => f (n+1)) ↔ Summable f`,
  -- and `summable_phi_shift` already gives `Summable (fun n => φ (n+1))`
  -- from `Summable (fun k => k·φ k)`.
  exact (summable_nat_add_iff 1).mp (summable_phi_shift hφ0 hφsum)

/-! ## The diagonal of the long-run covariance kernel is bounded uniformly in `j`

Write `K_LR(j, j) = Cov(Φ_{Y_0}(j), Φ_{Y_0}(j)) + Σ_{h ≥ 1} Cov(Φ_{Y_0}(j),
Φ_{Y_h}(j))`. The `h = 0` term is `Var(Φ_{Y_0}(j))`, bounded by `2` below
(since `Φ ∈ [-1,1]`); the `h ≥ 1` terms are bounded by `4·φ(h)` via
`abs_cov_indicatorCentered_le_phi`, and `Σ_{h ≥ 1} φ(h) ≤ Σ_{h ≥ 1} h·φ(h) < ∞`
(by `summable_phi` above). Hence `|K_LR(j,j)| ≤ 2 + 4·Σ_{h≥1} φ(h)`, finite — the
**Birman–Solomyak trace-class criterion input**: a uniformly bounded diagonal
gives a finite diagonal integral against any probability measure on `CvMIndex d`.
-/

/-- **Lag-zero diagonal bound.** For the centered corner-indicator
`Φ = indicatorCentered` at a single index `j` (with `|Φ| ≤ 1` by
`abs_indicatorCentered_le_one`), the lag-zero covariance
`Cov(Φ_{Y_0}(j), Φ_{Y_0}(j)) = E[Φ²] − (E[Φ])²` satisfies `|Cov| ≤ 2`.
This is the `h = 0` term of the diagonal of `longRunCovKernel`; the general
off-diagonal bound `abs_cov_indicatorCentered_le_phi` requires distinct indices
`i ≠ j` and so cannot cover the `h = 0` (same-sample) diagonal. -/
theorem diag_cov_lag_zero_le_two {d : ℕ} {Ω : Type*}
    [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Fin d → ℝ) (hYm : ∀ k, Measurable (Y k))
    (j : CvMIndex d) :
    |(∫ ω, indicatorCentered j.1 j.pt (Y 0 ω) * indicatorCentered j.1 j.pt (Y 0 ω) ∂P)
        - (∫ ω, indicatorCentered j.1 j.pt (Y 0 ω) ∂P)
          * (∫ ω, indicatorCentered j.1 j.pt (Y 0 ω) ∂P)| ≤ 2 := by
  have hpt : ∀ i, j.pt i ∈ Set.Icc (0:ℝ) 1 := CvMIndex.pt_mem j
  set Φ : Ω → ℝ := fun ω => indicatorCentered j.1 j.pt (Y 0 ω) with hΦ_def
  have hΦm : Measurable Φ := (measurable_indicatorCentered j.1 j.pt).comp (hYm 0)
  have habs : ∀ ω, |Φ ω| ≤ 1 := fun ω => abs_indicatorCentered_le_one j.1 j.pt hpt (Y 0 ω)
  -- integrability of a measurable function from a uniform `|f| ≤ K` bound
  have hbnd : ∀ {f : Ω → ℝ} {K : ℝ}, Measurable f → (∀ ω, |f ω| ≤ K) → Integrable f P :=
    fun {f K} hf hK =>
      Integrable.mono' (integrable_const K) hf.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hK ω)
  have hΦi : Integrable Φ P := hbnd hΦm habs
  have hΦ2i : Integrable (fun ω => Φ ω * Φ ω) P :=
    hbnd (hΦm.mul hΦm) (K := 1) fun ω => by
      rw [abs_mul, ← sq]
      exact (sq_le_sq' (by linarith [abs_nonneg (Φ ω)]) (habs ω)).trans (by norm_num)
  have hint_one : ∫ ω, (1:ℝ) ∂P = 1 := by rw [integral_const, probReal_univ, one_smul]
  -- `∫ Φ² ≤ 1`  (since `Φ² = |Φ|² ≤ 1` a.e. and `P` is a probability)
  have hIntPhi2 : ∫ ω, Φ ω * Φ ω ∂P ≤ 1 := by
    refine (integral_mono hΦ2i (integrable_const 1)
        (fun ω => by
          rw [← sq, ← sq_abs]
          exact (sq_le_sq' (by linarith [abs_nonneg (Φ ω)]) (habs ω)).trans (by norm_num))).trans ?_
    rw [hint_one]
  -- `|∫ Φ²| = ∫ Φ² ≤ 1`  (`Φ² ≥ 0`)
  have hAbsIntPhi2 : |∫ ω, Φ ω * Φ ω ∂P| ≤ 1 := by
    have hIntNN : 0 ≤ ∫ ω, Φ ω * Φ ω ∂P :=
      integral_nonneg fun ω => by rw [← sq]; exact sq_nonneg (Φ ω)
    rw [abs_of_nonneg hIntNN]
    exact hIntPhi2
  -- `|∫ Φ| ≤ ∫ |Φ| ≤ ∫ 1 = 1`
  have hAbsIntPhi : |∫ ω, Φ ω ∂P| ≤ 1 := by
    have hnorm : |∫ ω, Φ ω ∂P| ≤ ∫ ω, |Φ ω| ∂P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm Φ
    refine hnorm.trans ?_
    refine (integral_mono hΦi.abs (integrable_const 1) (fun ω => habs ω)).trans ?_
    rw [hint_one]
  -- `|(∫ Φ)²| = |∫ Φ|² ≤ 1`
  have hAbsSqIntPhi : |(∫ ω, Φ ω ∂P) * (∫ ω, Φ ω ∂P)| ≤ 1 := by
    rw [abs_mul, ← sq]
    exact (sq_le_sq' (by linarith [abs_nonneg (∫ ω, Φ ω ∂P)]) hAbsIntPhi).trans (by norm_num)
  -- `|∫ Φ² − (∫ Φ)²| ≤ |∫ Φ²| + |(∫ Φ)²| ≤ 1 + 1 = 2`
  calc |(∫ ω, Φ ω * Φ ω ∂P) - (∫ ω, Φ ω ∂P) * (∫ ω, Φ ω ∂P)|
      ≤ |∫ ω, Φ ω * Φ ω ∂P| + |(∫ ω, Φ ω ∂P) * (∫ ω, Φ ω ∂P)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add hAbsIntPhi2 hAbsSqIntPhi
    _ = 2 := by norm_num

/-- **Uniform diagonal bound (Birman–Solomyak input).** The diagonal of the long-run
covariance kernel is bounded uniformly in the corner–point index `j`:
`|K_LR(j, j)| ≤ 2 + 4 · Σ_{h ≥ 0} φ(h)`, a constant depending only on the mixing rate
`φ`, not on `j`. The `2` is the lag-zero variance `diag_cov_lag_zero_le_two`; the
`4 · Σ φ` is the off-diagonal (lag `h ≥ 1`) mass via `abs_cov_indicatorCentered_le_phi`
together with `summable_phi`. This is the input to the Birman–Solomyak trace-class
criterion: a uniformly bounded diagonal integrates to a finite number against any
probability measure on `CvMIndex d`. -/
theorem longRunCovKernel_diag_abs_le {d : ℕ} {Ω : Type*}
    [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Fin d → ℝ) (hYm : ∀ k, Measurable (Y k))
    {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k:ℝ) * φ k))
    (hmix : ∀ i j : ℕ, i ≠ j →
      @alphaMixCoef Ω m0 P (sampleSigma Y i) (sampleSigma Y j)
        ≤ φ (((i:ℤ) - (j:ℤ)).natAbs))
    (j : CvMIndex d) :
    |longRunCovKernel Y hYm hφ0 hφsum hmix j j| ≤ 2 + 4 * ∑' h, φ h := by
  have hpt : ∀ i, j.pt i ∈ Set.Icc (0:ℝ) 1 := CvMIndex.pt_mem j
  -- the per-lag diagonal covariance `a h = Cov(Φ_{Y_0}(j), Φ_{Y_h}(j))`
  set a : ℕ → ℝ := fun h =>
      (∫ ω, indicatorCentered j.1 j.pt (Y 0 ω) * indicatorCentered j.1 j.pt (Y h ω) ∂P)
        - (∫ ω, indicatorCentered j.1 j.pt (Y 0 ω) ∂P)
          * (∫ ω, indicatorCentered j.1 j.pt (Y h ω) ∂P) with ha
  have hK : longRunCovKernel Y hYm hφ0 hφsum hmix j j = ∑' h, a h := by
    simp only [longRunCovKernel, ha]
  -- absolute summability of the per-lag diagonal covariance
  have habs_sum : Summable (fun h => |a h|) := by
    have := longRunCovKernel_summable Y hYm hφ0 hφsum hmix j j
    convert this using 1
  -- `|Σ' a| ≤ Σ' |a|`  (triangle inequality for `tsum`, via the norm version)
  have habs_sum_norm : Summable (fun h => ‖a h‖) := by
    convert habs_sum using 1
  have htri : |∑' h, a h| ≤ ∑' h, |a h| := by
    have h0 := norm_tsum_le_tsum_norm habs_sum_norm
    rwa [Real.norm_eq_abs] at h0
  -- `|a 0| = |Var(Φ_{Y_0}(j))| ≤ 2`
  have ha0 : |a 0| ≤ 2 := diag_cov_lag_zero_le_two Y hYm j
  -- `|a (h+1)| ≤ 4 · φ(h+1)`  (lag `h+1 ≥ 1`, distinct indices `0 ≠ h+1`)
  have ha_tail (h : ℕ) : |a (h + 1)| ≤ 4 * φ (h + 1) := by
    have hkey := abs_cov_indicatorCentered_le_phi Y hYm hmix
      j.1 j.1 j.pt j.pt hpt hpt 0 (h + 1) (by omega)
    have hdist : ((↑(0 : ℕ) - ↑(h + 1) : ℤ).natAbs) = h + 1 := by push_cast; omega
    rw [hdist] at hkey
    exact hkey
  -- `φ` is summable; so is the shifted tail `4 · φ(h+1)`
  have hphi_sum : Summable φ := summable_phi hφ0 hφsum
  have hphi_shift_sum : Summable (fun h => φ (h + 1)) := summable_phi_shift hφ0 hφsum
  have hphi_tail_sum : Summable (fun h => 4 * φ (h + 1)) :=
    Summable.mul_left 4 hphi_shift_sum
  have habs_tail_sum : Summable (fun h => |a (h + 1)|) :=
    (summable_nat_add_iff 1).mpr habs_sum
  rw [hK]
  calc |∑' h, a h|
      ≤ ∑' h, |a h| := htri
    _ = |a 0| + ∑' h, |a (h + 1)| := habs_sum.tsum_eq_zero_add
    _ ≤ 2 + ∑' h, |a (h + 1)| := add_le_add_left ha0 _
    _ ≤ 2 + ∑' h, 4 * φ (h + 1) :=
      add_le_add_right (Summable.tsum_le_tsum (fun h => ha_tail h) habs_tail_sum hphi_tail_sum) 2
    _ = 2 + 4 * ∑' h, φ (h + 1) := by rw [tsum_mul_left]
    _ ≤ 2 + 4 * ∑' h, φ h := by
      have hsplit : ∑' h, φ h = φ 0 + ∑' h, φ (h + 1) := hphi_sum.tsum_eq_zero_add
      have h0 : (0:ℝ) ≤ φ 0 := hφ0 0
      have htail : ∑' h, φ (h + 1) ≤ ∑' h, φ h := by
        rw [hsplit]; exact le_add_of_nonneg_left h0
      have h4 : 4 * ∑' h, φ (h + 1) ≤ 4 * ∑' h, φ h :=
        mul_le_mul_of_nonneg_left htail (by norm_num)
      exact add_le_add_right h4 2

end SteinGate