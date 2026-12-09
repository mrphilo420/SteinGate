/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The stochastic grid-error wrapper, for both the raw process and the Gaussian limit

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, WP4's grid/clip-refinement
limit — the stochastic specialization of `CvMGridQuadrature.lean`'s deterministic cubature
bound, kept out of that file since it is genuinely probabilistic (oscillation modulus,
good-event probability) rather than generic measure-theoretic bookkeeping.

## Raw side

1. **`cvmRaw_clipped_grid_error_le_of_oscillation`** — the deterministic specialization: for
   `ω` confined to the cube, `cvmRawPath n ω` (via the `lStar` bridge
   `cvmPath_lStar_eq_cvmRawPath_of_inCube`) inherits the grid-error bound
   (`CvMGridQuadrature.lean::cvmClippedIntegral_grid_error_le`) with the oscillation supplied
   by `abs_cvmPath_sub_cvmPathNet_le`.
2. **`cvmRaw_clipped_grid_error_prob_le`** — the same bound, restated with a fixed threshold
   `η` and the bad event `{ω | η < cvmOscillationModulus (lStar d) δ ω} ∪ {ω | ¬InCube ω}`.
3. **`cvmRaw_clipped_grid_error_badEvent_prob_le`** — the asymptotic-equicontinuity corollary
   choosing `δ, N`: the bad event's probability is `≤ ε'` for `n ≥ N`, via
   `cvmOscillationModulus_asymptoticEquicontinuity` (at threshold `η`) and
   `cvmSampleMeasure_ae_mem_cube` (the cube-exclusion has probability exactly `0`).

## Limit side

4. **`cvmLimit_clipped_grid_error_le_on_goodEvent`** — the deterministic bound for `G` in the
   good event `cvmLimitGoodEvent d k`, *given* the (elsewhere a.e.) rewrite
   `cvmLimitHatMeas G = cvmLimitHat G` as an explicit hypothesis: combines
   `cvmLimitGoodEvent_dist_le` (the tail-sum distance bound) with
   `cvmLimitHat_eq_of_mem_fixedNet` (identifying `cvmLimitHat` at net points with the raw
   coordinate).
5. **`cvmLimit_clipped_grid_error_prob_le`** — the same bound, restated over the bad event
   `(cvmLimitGoodEvent d k)ᶜ ∪ {G | ∃ j, cvmLimitHatMeas G j ≠ cvmLimitHat G j}` — a genuine
   (not merely a.e.) statement, since the measurable-representative mismatch is folded into
   the bad set itself; its probability is controlled by
   `cvmLimitGoodEvent_compl_tendsto_zero` (the second piece has probability `0` via
   `cvmLimitHatMeas_eq_cvmLimitHat`).

Both sides package into `outerExpectation_comp_gap_le_of_event`-ready form.
-/
import Mathlib
import SteinGate.CvM.CvMGridQuadrature
import SteinGate.CvM.CvMRawSupTightness
import SteinGate.CvM.CvMRawQuadraticIdentity
import SteinGate.CvM.CvMLimitHatOuterExpectation
import SteinGate.CvM.CvMLimitHatMemLp
import SteinGate.CvM.CvMOuterExpectation

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {d : ℕ}

/-! ## Raw side -/

/-- **The deterministic grid-error bound for the raw path**, on a sample confined to the
cube. -/
theorem cvmRaw_clipped_grid_error_le_of_oscillation {n m : ℕ} (hm : 0 < m) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hmesh : Real.sqrt ((d : ℝ) / m) < δ) (M : ℝ) (hM : 0 ≤ M)
    {ω : Fin n → (Fin d → ℝ)} (hω : InCube ω) :
    |∫ j, (clipTo M (cvmRawPath n ω j)) ^ 2 ∂(cvmIndexMeasure d)
        - clippedQuadraticFunctional (fixedNet d m) (cvmGridWeight m) M (cvmRawPath n ω)|
      ≤ 2 * M * cvmOscillationModulus (lStar d) δ hδ0 ω := by
  have hbridge : cvmPath (lStar d) n ω = cvmRawPath n ω := cvmPath_lStar_eq_cvmRawPath_of_inCube hω
  have hosc : ∀ j : CvMIndex d, |cvmRawPath n ω j - cvmRawPath n ω (fixedRound m j)|
      ≤ cvmOscillationModulus (lStar d) δ hδ0 ω := by
    intro j
    rw [← hbridge]
    exact abs_cvmPath_sub_cvmPathNet_le (lStar d) n m hm hδ0 hmesh ω j
  exact cvmClippedIntegral_grid_error_le m M (cvmOscillationModulus (lStar d) δ hδ0 ω) hM
    (cvmOscillationModulus_nonneg (lStar d) δ hδ0 ω) (cvmRawPath n ω)
    (measurable_cvmRawProcess_apply n ω) hosc

/-- **The probability-ready form**, at a fixed threshold `η`. -/
theorem cvmRaw_clipped_grid_error_prob_le {n m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hmesh : Real.sqrt ((d : ℝ) / m) < δ) (M η : ℝ) (hM : 0 ≤ M) :
    ∀ ω : Fin n → (Fin d → ℝ),
      ω ∉ ({ω | η < cvmOscillationModulus (lStar d) δ hδ0 ω} ∪ {ω | ¬ InCube ω}) →
        |∫ j, (clipTo M (cvmRawPath n ω j)) ^ 2 ∂(cvmIndexMeasure d)
            - clippedQuadraticFunctional (fixedNet d m) (cvmGridWeight m) M (cvmRawPath n ω)|
          ≤ 2 * M * η := by
  intro ω hω
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hω
  obtain ⟨hosc, hcube⟩ := hω
  refine (cvmRaw_clipped_grid_error_le_of_oscillation hm hδ0 hmesh M hM hcube).trans ?_
  have := mul_le_mul_of_nonneg_left hosc (by positivity : (0:ℝ) ≤ 2 * M)
  linarith

/-- **The asymptotic-equicontinuity corollary**: for any threshold `η > 0` and target
probability `ε' > 0`, choose `δ, N` making the bad event's probability at most `ε'`,
uniformly for `n ≥ N`. -/
theorem cvmRaw_clipped_grid_error_badEvent_prob_le (hd : 1 ≤ d) {η ε' : ℝ} (hη : 0 < η)
    (hε' : 0 < ε') :
    ∃ (δ : ℝ) (hδ0 : 0 < δ), ∃ N : ℕ, ∀ n, N ≤ n →
      (cvmSampleMeasure d n)
          ({ω : Fin n → (Fin d → ℝ) | η < cvmOscillationModulus (lStar d) δ hδ0.le ω}
            ∪ {ω | ¬ InCube ω})
        ≤ ENNReal.ofReal ε' := by
  obtain ⟨δ, hδ0, N, hN⟩ := cvmOscillationModulus_asymptoticEquicontinuity hd (lStar d) η hη ε' hε'
  refine ⟨δ, hδ0, N, fun n hn => ?_⟩
  have hcube0 : (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | ¬ InCube ω} = 0 := by
    have := cvmSampleMeasure_ae_mem_cube (d := d) (n := n)
    unfold InCube
    exact ae_iff.mp this
  set badset : Set (Fin n → (Fin d → ℝ)) :=
    {ω | η < cvmOscillationModulus (lStar d) δ hδ0.le ω} ∪ {ω | ¬ InCube ω} with hbadsetdef
  have hstep1 : (cvmSampleMeasure d n) badset
      ≤ (cvmSampleMeasure d n) {ω | η < cvmOscillationModulus (lStar d) δ hδ0.le ω}
          + (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | ¬ InCube ω} :=
    measure_union_le _ _
  have hstep2 : (cvmSampleMeasure d n) {ω | η < cvmOscillationModulus (lStar d) δ hδ0.le ω}
      + (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | ¬ InCube ω}
      ≤ ENNReal.ofReal ε' + 0 := by
    gcongr
    · exact hN n hn
    · rw [hcube0]
  rw [add_zero] at hstep2
  exact hstep1.trans hstep2

/-! ## Limit side -/

/-- **The deterministic grid-error bound on the good event**, given the measurable-
representative rewrite `cvmLimitHatMeas G = cvmLimitHat G` as an explicit hypothesis
(elsewhere established only a.e., via `cvmLimitHatMeas_eq_cvmLimitHat`). -/
theorem cvmLimit_clipped_grid_error_le_on_goodEvent {k : ℕ} (hd : 1 ≤ d)
    {G : CvMIndex d → ℝ} (hGeq : ∀ j, cvmLimitHatMeas G j = cvmLimitHat G j)
    (hG : G ∈ cvmLimitGoodEvent d k) (M : ℝ) (hM : 0 ≤ M) :
    |∫ j, (clipTo M (cvmLimitHatMeas G j)) ^ 2 ∂(cvmIndexMeasure d)
        - clippedQuadraticFunctional (fixedNet d (4 ^ k)) (cvmGridWeight (4 ^ k)) M
            (cvmLimitHatMeas G)|
      ≤ 2 * M * (∑' r : ℕ, cvmLimitChainThreshold d (r + k)) := by
  have hmeasG : Measurable (fun j : CvMIndex d => cvmLimitHatMeas G j) :=
    cvmLimitHatMeas_measurable_eval G
  have hosc : ∀ j : CvMIndex d,
      |cvmLimitHatMeas G j - cvmLimitHatMeas G (fixedRound (4 ^ k) j)|
        ≤ ∑' r : ℕ, cvmLimitChainThreshold d (r + k) := by
    intro j
    rw [hGeq j, hGeq (fixedRound (4 ^ k) j)]
    have h1 := cvmLimitGoodEvent_dist_le hd hG j k le_rfl
    rw [Real.dist_eq] at h1
    have h2 : cvmLimitHat G (fixedRound (4 ^ k) j) = G (fixedRound (4 ^ k) j) :=
      cvmLimitHat_eq_of_mem_fixedNet G (fixedRound_mem_fixedNet (4 ^ k) j)
    rw [← h2] at h1
    rwa [abs_sub_comm]
  exact cvmClippedIntegral_grid_error_le (4 ^ k) M (∑' r : ℕ, cvmLimitChainThreshold d (r + k)) hM
    (tsum_nonneg (fun r => (cvmLimitChainThreshold_pos hd (r + k)).le))
    (cvmLimitHatMeas G) hmeasG hosc

/-- **The probability-ready form**: a genuine (not merely a.e.) statement over the bad event
`(cvmLimitGoodEvent d k)ᶜ ∪ {G | ∃ j, cvmLimitHatMeas G j ≠ cvmLimitHat G j}` — folding the
measurable-representative mismatch into the bad set lets the bound hold for *every* `G`
outside it. -/
theorem cvmLimit_clipped_grid_error_prob_le {k : ℕ} (hd : 1 ≤ d) (M : ℝ) (hM : 0 ≤ M) :
    ∀ G : CvMIndex d → ℝ,
      G ∉ ((cvmLimitGoodEvent d k)ᶜ ∪ {G | ∃ j, cvmLimitHatMeas G j ≠ cvmLimitHat G j}) →
        |∫ j, (clipTo M (cvmLimitHatMeas G j)) ^ 2 ∂(cvmIndexMeasure d)
            - clippedQuadraticFunctional (fixedNet d (4 ^ k)) (cvmGridWeight (4 ^ k)) M
                (cvmLimitHatMeas G)|
          ≤ 2 * M * (∑' r : ℕ, cvmLimitChainThreshold d (r + k)) := by
  intro G hG
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not,
    not_exists] at hG
  obtain ⟨hgood, heq⟩ := hG
  exact cvmLimit_clipped_grid_error_le_on_goodEvent hd heq hgood M hM

/-- **The bad event's probability tends to `0`.** The good-event complement vanishes
(`cvmLimitGoodEvent_compl_tendsto_zero`); the measurable-representative mismatch has
probability exactly `0` for every `k` (`cvmLimitHatMeas_eq_cvmLimitHat`, `k`-independent). -/
theorem cvmLimit_clipped_grid_error_badEvent_prob_le {k : ℕ} (hd : 1 ≤ d)
    [Nonempty (CvMIndex d)] :
    (cvmLimitProcess d)
        ((cvmLimitGoodEvent d k)ᶜ ∪ {G : CvMIndex d → ℝ | ∃ j, cvmLimitHatMeas G j ≠ cvmLimitHat G j})
      ≤ (cvmLimitProcess d) (cvmLimitGoodEvent d k)ᶜ := by
  have hmismatch0 : (cvmLimitProcess d)
      {G : CvMIndex d → ℝ | ∃ j, cvmLimitHatMeas G j ≠ cvmLimitHat G j} = 0 := by
    have hae := cvmLimitHatMeas_eq_cvmLimitHat (d := d) (hd := hd)
    rw [ae_iff] at hae
    have hset_eq : {G : CvMIndex d → ℝ | ¬ ∀ j, cvmLimitHatMeas G j = cvmLimitHat G j}
        = {G : CvMIndex d → ℝ | ∃ j, cvmLimitHatMeas G j ≠ cvmLimitHat G j} := by
      ext G; simp
    rwa [hset_eq] at hae
  have hstep := measure_union_le (μ := cvmLimitProcess d) (cvmLimitGoodEvent d k)ᶜ
    {G : CvMIndex d → ℝ | ∃ j, cvmLimitHatMeas G j ≠ cvmLimitHat G j}
  rwa [hmismatch0, add_zero] at hstep

end SteinGate
