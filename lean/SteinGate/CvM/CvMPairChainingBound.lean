/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The multi-base chaining-link bound

`OPEN_OBLIGATIONS.md` Obligation #11's chaining assembly needs more than
`CvMConditionalMaxInequality.lean`'s single-base link bound: a genuine multi-resolution chain has,
at each level, potentially *many* coarse anchor points (every point of the coarser grid), each
with its *own* set of nearby finer-grid points — not one shared base `j0`. This file supplies
that generalization.

**The key identity.** `cvmIncrement l l = 0` (a point's increment relative to itself vanishes),
hence `radCvmProcessRel l l = 0`. Combined with the algebraic fact `cvmIncrement j l0 −
cvmIncrement j' l0 = cvmIncrement j j'` (the base `l0` cancels — already exploited in
`CvMChainingLinkVariance.lean`), this means `radCvmProcessRel (base) (target)` *already is* the
Rademacher-conditional process difference relative to `base` — no extra `l0`/diff indirection is
needed to generalize from a fixed base to a varying one. This is what makes the multi-base
version a near-verbatim adaptation of the fixed-base one.

**What this closes.** Two pieces, mirroring `CvMConditionalMaxInequality.lean`'s fixed-base
`radCvmProcessRel_diff_finiteSup_expectation_le` / `radCvmProcessRel_link_bound`:

1. `radCvmProcessRel_pair_finiteSup_expectation_le`: for an abstract index type `ι` with
   `base target : ι → CvMIndex d` (genuinely different base points per index), if every pair's
   empirical second moment is `≤ σ²`, the expected max of `radCvmProcessRel (base i) (target i)`
   over a finite `T` is `≤ σ·√(2 log|T|)`.
2. `radCvmProcessRel_pair_link_bound`: specializing with `cvmIncrement_diff_sq_mean_le`'s
   variance bound, so for `T` a finite set of (base, target) pairs all sharing a corner and
   within the combined grid's tolerance `ε`, the expected max is `≤ √(ε+3ε²)·√(2 log|T|)` — the
   multi-base chaining-link atom a real multi-level chain assembles.

Both zero `sorry`.

**Honest scope.** This still does not construct the actual nested sequence of combined grids nor
the telescoping decomposition across levels — it supplies the maximal-inequality atom a
multi-base telescoping sum would use once that construction exists.
-/
import SteinGate.CvM.CvMConditionalMaxInequality

open Finset SteinGate ProbabilityTheory MeasureTheory Real
open scoped NNReal

namespace SteinGate

/-- **A point's `cvmIncrement` relative to itself vanishes.** -/
theorem cvmIncrement_self_eq_zero {d : ℕ} (l : CvMIndex d) (a : Fin d → ℝ) :
    cvmIncrement l l a = 0 := by
  unfold cvmIncrement; ring

/-- **`radCvmProcessRel` relative to itself vanishes.** -/
theorem radCvmProcessRel_self_eq_zero {d n : ℕ} (l : CvMIndex d) (ω : Fin n → (Fin d → ℝ))
    (r : Fin n → Bool) : radCvmProcessRel l l ω r = 0 := by
  unfold radCvmProcessRel
  simp [cvmIncrement_self_eq_zero]

/-- **The multi-base pair-indexed maximal inequality.** For an abstract index type `ι` with
`base target : ι → CvMIndex d` (genuinely different base points allowed per index — the shape a
real chaining level needs, where each coarse grid point has its own set of nearby fine points),
if every pair's empirical second moment is `≤ σ²`, the expected max of `radCvmProcessRel (base i)
(target i)` over `T` is bounded by the classical sub-Gaussian rate. This is the direct
multi-base generalization of `radCvmProcessRel_diff_finiteSup_expectation_le` (which fixed a
common base `j0`): no `l0`/diff indirection is needed at all, since `radCvmProcessRel (base i)
(target i)` already *is* the difference relative to `base i` (as `radCvmProcessRel_self_eq_zero`
witnesses). -/
theorem radCvmProcessRel_pair_finiteSup_expectation_le {d : ℕ} {n : ℕ}
    (ω : Fin n → (Fin d → ℝ)) {ι : Type*} (base target : ι → CvMIndex d)
    {T : Finset ι} (hT2 : 2 ≤ T.card) (σ : ℝ) (hσ : 0 < σ)
    (hvar : ∀ i ∈ T, (∑ k, cvmIncrement (target i) (base i) (ω k) ^ 2) / n ≤ σ ^ 2) :
    ∫ r, T.sup' (Finset.card_pos.mp (by omega)) (fun i => radCvmProcessRel (base i) (target i) ω r)
        ∂(radSampleMeasure n)
      ≤ σ * Real.sqrt (2 * Real.log T.card) := by
  classical
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hsg : ∀ i ∈ T, HasSubgaussianMGF (radCvmProcessRel (base i) (target i) ω)
      (((∑ k, cvmIncrement (target i) (base i) (ω k) ^ 2) / n).toNNReal) (radSampleMeasure n) :=
    fun i _ => hasSubgaussianMGF_radCvmProcessRel (base i) (target i) ω
  refine expected_max_subGaussian (σ := σ) hσ hTne hT2 ?_ ?_ ?_ ?_
  · intro i _; exact radCvmProcessRel_meas_snd (base i) (target i) ω
  · intro i hi; exact (hsg i hi).integrable
  · intro i hi
    have hcgf := (hsg i hi).cgf_le
    have hle : ((∑ k, cvmIncrement (target i) (base i) (ω k) ^ 2) / n).toNNReal
        ≤ (σ ^ 2).toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
      exact hvar i hi
    intro t
    calc cgf (radCvmProcessRel (base i) (target i) ω) (radSampleMeasure n) t
        ≤ ↑(((∑ k, cvmIncrement (target i) (base i) (ω k) ^ 2) / n).toNNReal) * t ^ 2 / 2 :=
          hcgf t
      _ ≤ (σ ^ 2) * t ^ 2 / 2 := by
          gcongr
          rw [show σ ^ 2 = ((σ ^ 2).toNNReal : ℝ) from (Real.coe_toNNReal _ (by positivity)).symm]
          exact_mod_cast hle
      _ = t ^ 2 * σ ^ 2 / 2 := by ring
  · intro i hi; exact fun t => (hsg i hi).integrable_exp_mul t

/-- **The multi-base chaining-link atom.** For `T` a finite set of (base, target) pairs, all
sharing the same corner and within the combined grid's tolerance `ε` (empirical `cornerLe`
disagreement `≤ ε`, `cornerCdf` gap `≤ ε`), the expected max of `radCvmProcessRel (base i)
(target i)` over `T` is `≤ √(ε+3ε²)·√(2 log|T|)` — the genuinely multi-base version of
`radCvmProcessRel_link_bound`, needed once a chaining level has more than one coarse anchor
point. -/
theorem radCvmProcessRel_pair_link_bound {d : ℕ} {n : ℕ} (ω : Fin n → (Fin d → ℝ))
    (hn : (0 : ℝ) < n) {ι : Type*} (base target : ι → CvMIndex d)
    {T : Finset ι} (hT2 : 2 ≤ T.card) (ε : ℝ) (hε : 0 < ε)
    (hcorner : ∀ i ∈ T, (target i).1 = (base i).1)
    (hdis : ∀ i ∈ T, ((univ.filter (fun k => cornerLe (target i).1 (ω k) (target i).pt ≠
      cornerLe (target i).1 (ω k) (base i).pt)).card : ℝ) / n ≤ ε)
    (hcdf : ∀ i ∈ T, |cornerCdf (target i).1 (target i).pt - cornerCdf (base i).1 (base i).pt|
      ≤ ε) :
    ∫ r, T.sup' (Finset.card_pos.mp (by omega)) (fun i => radCvmProcessRel (base i) (target i) ω r)
        ∂(radSampleMeasure n)
      ≤ Real.sqrt (ε + 3 * ε ^ 2) * Real.sqrt (2 * Real.log T.card) := by
  have hσsq : (0 : ℝ) < ε + 3 * ε ^ 2 := by positivity
  have hσ : (0 : ℝ) < Real.sqrt (ε + 3 * ε ^ 2) := Real.sqrt_pos.mpr hσsq
  refine radCvmProcessRel_pair_finiteSup_expectation_le ω base target hT2 _ hσ ?_
  intro i hi
  rw [Real.sq_sqrt hσsq.le]
  have hbound := cvmIncrement_diff_sq_mean_le (base i) (target i) (base i) (hcorner i hi)
    ω hn ε hε.le (hdis i hi) (hcdf i hi)
  have heq : ∀ k, cvmIncrement (target i) (base i) (ω k) - cvmIncrement (base i) (base i) (ω k)
      = cvmIncrement (target i) (base i) (ω k) := by
    intro k
    rw [cvmIncrement_self_eq_zero]; ring
  calc (∑ k, cvmIncrement (target i) (base i) (ω k) ^ 2) / n
      = (∑ k, (cvmIncrement (target i) (base i) (ω k)
          - cvmIncrement (base i) (base i) (ω k)) ^ 2) / n := by
        congr 1; apply Finset.sum_congr rfl; intro k _; rw [heq k]
    _ ≤ ε + 3 * ε ^ 2 := hbound

end SteinGate
