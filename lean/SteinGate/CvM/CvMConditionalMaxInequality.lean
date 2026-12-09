/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The conditional maximal inequality and chaining-link bound

`OPEN_OBLIGATIONS.md` Obligation #11's vdV&W Theorem 2.5.2 route, having built the combined
covering-number grid (`CvMCombinedGrid.lean`) and the per-link variance/sub-Gaussianity
(`CvMChainingLinkVariance.lean`), now applies the classical sub-Gaussian maximal inequality
`lean/SteinGate/ChainingInfra/SltMeasureInfrastructure.lean::expected_max_subGaussian` **conditionally
on the fixed sample `ω`** — legitimate because, conditional on `ω`, `radCvmProcessRel l0 · ω` is
genuinely (unrestricted-`t`) sub-Gaussian (the whole point of symmetrizing: the raw process is
only *locally* sub-Gaussian, but the Rademacher-conditional one is globally so).

**What this closes.** Three pieces:

1. `radCvmProcessRel_meas_snd`: measurability of `radCvmProcessRel l0 j ω` in the Rademacher
   argument alone (for fixed `ω`) — the hypothesis `expected_max_subGaussian` needs.
2. `radCvmProcessRel_diff_finiteSup_expectation_le`: the maximal inequality itself — for a finite
   `J` of indices whose empirical-`L²` variance-proxy to a common base `j0` is `≤ σ²`,
   `E[max_{j'∈J} (radCvmProcessRel l0 j' − radCvmProcessRel l0 j0)] ≤ σ·√(2 log|J|)`. A direct
   application of `expected_max_subGaussian` to the sub-Gaussian family
   `hasSubgaussianMGF_radCvmProcessRel_diff`, with each per-index parameter bounded by `σ²`.
3. `radCvmProcessRel_link_bound`: the reusable **chaining-link atom** — specializing (2) with the
   variance bound `cvmIncrement_diff_sq_mean_le` supplies, so that for a finite `J` of fine
   indices all within the combined grid's tolerance `ε` of the base `j0` (same corner, `cornerLe`
   disagreement fraction `≤ ε`, `cornerCdf` gap `≤ ε`), the expected max of the difference process
   is `≤ √(ε + 3ε²)·√(2 log|J|)`. The `√(ε+3ε²)` variance factor shrinks with the grid tolerance
   while `√(log|J|)` grows only logarithmically in the (polynomial-in-`1/ε`) cell size — the
   Dudley-summability structure a genuine chaining argument runs on.

A fourth piece, `radCvmProcessRel_finiteSup_expectation_le`, is the coarse-level **anchor**: the
same maximal inequality applied to the *raw* symmetrized process `radCvmProcessRel l0 j` over a
finite net, using only the range bound `(1/n)·∑ᵢ cvmIncrement(ωᵢ)² ≤ 4` — giving `E[max_{j∈J}
radCvmProcessRel l0 j] ≤ 2·√(2 log|J|)`. Together the anchor and the link are exactly the two
ingredients a telescoping chaining sum assembles.

All zero `sorry`.

**Honest scope.** This is the per-link atom, over a **finite** cell `J`, conditional on `ω`.
Assembling links across a multi-resolution dyadic chain, taking the resulting bound over the
**continuum** of indices (via the countable-dense reduction `CvMOscillationModulus.lean`
provides), integrating out `ω`, and wiring through `cvmProcessRel_finiteSup_le_radCvmProcessRel`
(`CvMSymmetrizationBridge.lean`) into a `cvmProcessRel` sup-norm tightness bound — all remain.
-/
import SteinGate.CvM.CvMChainingLinkVariance
import SteinGate.Chaining.SltMeasureInfrastructure

open Finset SteinGate ProbabilityTheory MeasureTheory Real
open scoped NNReal

namespace SteinGate

/-- Measurability of the symmetrized process in the Rademacher argument alone, for a fixed
sample `ω`. -/
theorem radCvmProcessRel_meas_snd {d : ℕ} (l0 j : CvMIndex d) {n : ℕ}
    (ω : Fin n → (Fin d → ℝ)) : Measurable (radCvmProcessRel l0 j ω) := by
  unfold radCvmProcessRel
  apply measurable_const.mul
  exact Finset.measurable_sum Finset.univ
    (f := fun i (ε : Fin n → Bool) => cvmIncrement j l0 (ω i) * radSign (ε i))
    fun i _ => measurable_const.mul (radSign_meas.comp (measurable_pi_apply i))

/-- **The conditional maximal inequality over a finite index set for the symmetrized difference
process.** For a finite set `J` of indices each within empirical-`L²` variance-proxy `σ²` of a
common base `j0` (conditional on the fixed sample `ω`), the expected maximum over `J` of
`radCvmProcessRel l0 j' − radCvmProcessRel l0 j0` is bounded by the classical sub-Gaussian
maximal rate `σ·√(2 log |J|)`. Direct application of `expected_max_subGaussian` to the
sub-Gaussian family `hasSubgaussianMGF_radCvmProcessRel_diff`, with the per-index variance proxies
all bounded by the common `σ²`. -/
theorem radCvmProcessRel_diff_finiteSup_expectation_le {d : ℕ} (l0 j0 : CvMIndex d) {n : ℕ}
    (ω : Fin n → (Fin d → ℝ)) (J : Finset (CvMIndex d)) (hJ2 : 2 ≤ J.card)
    (σ : ℝ) (hσ : 0 < σ)
    (hvar : ∀ j' ∈ J,
      (∑ i, (cvmIncrement j' l0 (ω i) - cvmIncrement j0 l0 (ω i)) ^ 2) / n ≤ σ ^ 2) :
    ∫ r, J.sup' (Finset.card_pos.mp (by omega))
        (fun j' => radCvmProcessRel l0 j' ω r - radCvmProcessRel l0 j0 ω r) ∂(radSampleMeasure n)
      ≤ σ * Real.sqrt (2 * Real.log J.card) := by
  classical
  set X : CvMIndex d → (Fin n → Bool) → ℝ :=
    fun j' r => radCvmProcessRel l0 j' ω r - radCvmProcessRel l0 j0 ω r with hXdef
  have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
  -- Sub-Gaussian instance for each difference, with parameter ≤ σ².
  have hsg : ∀ j' ∈ J, HasSubgaussianMGF (X j')
      (((∑ i, (cvmIncrement j' l0 (ω i) - cvmIncrement j0 l0 (ω i)) ^ 2) / n).toNNReal)
      (radSampleMeasure n) := by
    intro j' _
    exact hasSubgaussianMGF_radCvmProcessRel_diff l0 j' j0 ω
  refine expected_max_subGaussian (σ := σ) hσ hJne hJ2 ?_ ?_ ?_ ?_
  · intro j' _
    exact (radCvmProcessRel_meas_snd l0 j' ω).sub (radCvmProcessRel_meas_snd l0 j0 ω)
  · intro j' hj'
    exact (hsg j' hj').integrable
  · intro j' hj'
    have hcgf := (hsg j' hj').cgf_le
    have hle : ((∑ i, (cvmIncrement j' l0 (ω i) - cvmIncrement j0 l0 (ω i)) ^ 2) / n).toNNReal
        ≤ (σ ^ 2).toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
      exact hvar j' hj'
    intro t
    calc cgf (X j') (radSampleMeasure n) t
        ≤ ↑(((∑ i, (cvmIncrement j' l0 (ω i) - cvmIncrement j0 l0 (ω i)) ^ 2) / n).toNNReal)
            * t ^ 2 / 2 := hcgf t
      _ ≤ (σ ^ 2) * t ^ 2 / 2 := by
          gcongr
          rw [show σ ^ 2 = ((σ ^ 2).toNNReal : ℝ) from (Real.coe_toNNReal _ (by positivity)).symm]
          exact_mod_cast hle
      _ = t ^ 2 * σ ^ 2 / 2 := by ring
  · intro j' hj'
    exact fun t => (hsg j' hj').integrable_exp_mul t

/-- **The conditional chaining-link bound.** For a coarse base index `j0` and a finite set `J`
of fine indices each within the combined grid's tolerance `ε` of `j0` (same corner, `cornerLe`
disagreement fraction `≤ ε`, `cornerCdf` gap `≤ ε` — exactly what `cornerLe_and_cornerCdf_grid`
delivers), the expected maximum over `J` of the symmetrized-process difference to `j0` is bounded
by `√(ε + 3ε²)·√(2 log |J|)`. This is the reusable atom of the conditional Dudley chain: the
`√(ε+3ε²)` variance factor shrinks with the grid tolerance while `√(log|J|)` grows only
logarithmically in the (polynomial-in-`1/ε`) cell size. Composes `cvmIncrement_diff_sq_mean_le`
(variance) with `radCvmProcessRel_diff_finiteSup_expectation_le` (maximal inequality). -/
theorem radCvmProcessRel_link_bound {d : ℕ} (l0 j0 : CvMIndex d) {n : ℕ}
    (ω : Fin n → (Fin d → ℝ)) (hn : (0 : ℝ) < n) (J : Finset (CvMIndex d)) (hJ2 : 2 ≤ J.card)
    (ε : ℝ) (hε : 0 < ε)
    (hcorner : ∀ j' ∈ J, j'.1 = j0.1)
    (hdis : ∀ j' ∈ J,
      ((univ.filter (fun i => cornerLe j'.1 (ω i) j'.pt ≠ cornerLe j'.1 (ω i) j0.pt)).card : ℝ) / n
        ≤ ε)
    (hcdf : ∀ j' ∈ J, |cornerCdf j'.1 j'.pt - cornerCdf j0.1 j0.pt| ≤ ε) :
    ∫ r, J.sup' (Finset.card_pos.mp (by omega))
        (fun j' => radCvmProcessRel l0 j' ω r - radCvmProcessRel l0 j0 ω r) ∂(radSampleMeasure n)
      ≤ Real.sqrt (ε + 3 * ε ^ 2) * Real.sqrt (2 * Real.log J.card) := by
  have hσsq : (0 : ℝ) < ε + 3 * ε ^ 2 := by positivity
  have hσ : (0 : ℝ) < Real.sqrt (ε + 3 * ε ^ 2) := Real.sqrt_pos.mpr hσsq
  refine radCvmProcessRel_diff_finiteSup_expectation_le l0 j0 ω J hJ2 _ hσ ?_
  intro j' hj'
  rw [Real.sq_sqrt hσsq.le]
  exact cvmIncrement_diff_sq_mean_le l0 j' j0 (hcorner j' hj') ω hn ε hε.le
    (hdis j' hj') (hcdf j' hj')

/-- The empirical second moment of `cvmIncrement j l0` is at most `4` (each term bounded by `2`,
so each square by `4`) — the range bound the coarse-level anchor uses. -/
theorem cvmIncrement_sq_mean_le_four {d n : ℕ} (l0 j : CvMIndex d)
    (ω : Fin n → (Fin d → ℝ)) (hn : (0 : ℝ) < n) :
    (∑ i, cvmIncrement j l0 (ω i) ^ 2) / n ≤ 4 := by
  rw [div_le_iff₀ hn]
  calc ∑ i, cvmIncrement j l0 (ω i) ^ 2 ≤ ∑ _i : Fin n, (4 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have := cvmIncrement_bounded j l0 (ω i)
        nlinarith [abs_nonneg (cvmIncrement j l0 (ω i)), sq_abs (cvmIncrement j l0 (ω i))]
    _ = (n : ℝ) * 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 4 * n := by ring

/-- **The conditional maximal inequality over a finite net for the raw symmetrized process.**
For any finite `J` (conditional on the fixed sample `ω`), `E[max_{j∈J} radCvmProcessRel l0 j] ≤
2·√(2 log|J|)` — the coarse-level anchor of a Dudley chain, using only the range bound
`(1/n)·∑ᵢ cvmIncrement(ωᵢ)² ≤ 4` on each index's sub-Gaussian parameter (via
`hasSubgaussianMGF_radCvmProcessRel`). The companion to `radCvmProcessRel_link_bound`: the two
together are the anchor + telescoping-link ingredients a full chaining sum assembles. -/
theorem radCvmProcessRel_finiteSup_expectation_le {d : ℕ} (l0 : CvMIndex d) {n : ℕ}
    (ω : Fin n → (Fin d → ℝ)) (hn : (0 : ℝ) < n) (J : Finset (CvMIndex d)) (hJ2 : 2 ≤ J.card) :
    ∫ r, J.sup' (Finset.card_pos.mp (by omega)) (fun j => radCvmProcessRel l0 j ω r)
        ∂(radSampleMeasure n)
      ≤ 2 * Real.sqrt (2 * Real.log J.card) := by
  classical
  have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
  have hsg : ∀ j ∈ J, HasSubgaussianMGF (radCvmProcessRel l0 j ω)
      (((∑ i, cvmIncrement j l0 (ω i) ^ 2) / n).toNNReal) (radSampleMeasure n) :=
    fun j _ => hasSubgaussianMGF_radCvmProcessRel l0 j ω
  refine expected_max_subGaussian (σ := 2) (by norm_num) hJne hJ2 ?_ ?_ ?_ ?_
  · intro j _; exact radCvmProcessRel_meas_snd l0 j ω
  · intro j hj; exact (hsg j hj).integrable
  · intro j hj
    have hcgf := (hsg j hj).cgf_le
    have hle : ((∑ i, cvmIncrement j l0 (ω i) ^ 2) / n).toNNReal ≤ (4 : ℝ).toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by norm_num)]
      exact cvmIncrement_sq_mean_le_four l0 j ω hn
    intro t
    calc cgf (radCvmProcessRel l0 j ω) (radSampleMeasure n) t
        ≤ ↑(((∑ i, cvmIncrement j l0 (ω i) ^ 2) / n).toNNReal) * t ^ 2 / 2 := hcgf t
      _ ≤ (4 : ℝ) * t ^ 2 / 2 := by
          gcongr
          rw [show (4:ℝ) = ((4:ℝ).toNNReal : ℝ) from (Real.coe_toNNReal _ (by norm_num)).symm]
          exact_mod_cast hle
      _ = t ^ 2 * 2 ^ 2 / 2 := by ring
  · intro j hj; exact fun t => (hsg j hj).integrable_exp_mul t

end SteinGate
