/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The full quadratic null limit: `n·ω̄²_{n,d} ⇒ cvmLimitQ(ν_d, Ĝ)`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, WP4's central statistical
obligation (the full quadratic null limit; closed — `cvm_normStat_tendsto_limitQuadratic`
is proved sorry-free). Assembles every infrastructure piece built for the grid/clip
refinement limit (`CvMRawQuadraticIdentity.lean`, `CvMRawSupTightness.lean`,
`CvMGridQuadrature.lean`, `CvMQuadraticGridApproximation.lean`,
`CvMLimitQuadraticConvergence.lean`, `CvMRadonPushforward.lean`) into the headline theorem.

## Route

A five-term telescope, grouped into three blocks, with the proof order **choose `M`, then
`k` (net level `m := 4^k`), then `n`**:

```
S_n → Q_{n,m,M} → Q_{m,M} → Q_M → Q
```

1. **Prelimit approximation** (`S_n` vs `Q_{n,m,M}`): `n·ω̄²_{n,d}(X) =
   ∫ (cvmRawPath n X)² dν_d` exactly (`integral_cvmRawProcess_sq_eq_n_mul_omegaBarSqD`); on
   the event `sup_j |cvmPath (lStar d) n X j| ≤ M`, clipping is a no-op
   (`clipTo_eq_self_of_le`), so this equals the *clipped* integral exactly; the grid bound
   (`cvmRaw_clipped_grid_error_le_of_oscillation`) then bounds the gap to the finite grid
   quadrature `Q_{n,m,M} := clippedQuadraticFunctional (fixedNet d m) (cvmGridWeight m) M
   (cvmPath (lStar d) n X)` by `2Mη`. Packaged via
   `outerExpectationReal_dist_le_of_comp_gap`, with the bad event's probability controlled by
   `cvmPath_lStar_sup_tightness` (clip) and `cvmRaw_clipped_grid_error_badEvent_prob_le` (grid).
2. **Fixed-`(m, M)` convergence** (`Q_{n,m,M}` vs `Q_{m,M}`):
   `cvm_clipped_quadratic_pushforward_weak_convergence`, unconditionally.
3. **Limit approximation** (`Q_{m,M}` vs `Q_M` vs `Q`): the same grid bound on the limit side
   (via `cvmLimit_clipped_grid_error_le_on_goodEvent`, bad event controlled by
   `cvmLimitGoodEvent_compl_tendsto_zero` plus the two a.e.-only representative rewrites,
   `cvmLimitHatRel_lStar_eq_cvmLimitHatMeas_ae` and `cvmLimitHatMeas_eq_cvmLimitHat`) connects
   `Q_{m,M} := clippedQuadraticFunctional (fixedNet d m) (cvmGridWeight m) M
   (cvmLimitHatRel (lStar d) G)` to `Q_M(G) := cvmLimitClippedIntegral M G`; then `M → ∞`
   convergence (`tendsto_integral_g_cvmLimitClippedIntegral_to_cvmLimitQ`) connects `Q_M` to
   `Q := cvmLimitQ(ν_d, Ĝ)`.

`M` must satisfy two roles simultaneously (clip-tightness threshold, and large enough for
the `M → ∞` convergence); since both properties are monotone in enlarging `M`, taking the
max of their two witnesses (realized as a single natural number, since the `M → ∞`
convergence is indexed along `ℕ`) satisfies both at once. The budget is split `ε/4` each
across the four gaps (prelimit, fixed-`(m,M)`, limit-grid, `M → ∞`), with the two
probabilistic gaps (prelimit, limit-grid) further split `ε/8 + ε/8` between their
deterministic and bad-event pieces.
-/
import Mathlib
import SteinGate.CvM.CvMRawQuadraticIdentity
import SteinGate.CvM.CvMRawSupTightness
import SteinGate.CvM.CvMQuadraticGridApproximation
import SteinGate.CvM.CvMLimitQuadraticConvergence
import SteinGate.CvM.CvMRadonPushforward

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

variable {d : ℕ}

/-- **`g` is continuous**, from the `ε`-`δ` uniform-continuity hypothesis. -/
private theorem continuous_of_hg_uc {g : ℝ → ℝ}
    (hg_uc : ∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| ≤ δ → |g x - g y| ≤ ε) : Continuous g := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδpos, hδspec⟩ := hg_uc (ε / 2) (by linarith)
  refine ⟨δ, hδpos, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy
  have h := hδspec x y (by rw [abs_sub_comm]; exact hy.le)
  rw [Real.dist_eq, abs_sub_comm]
  linarith

/-- **The prelimit gap** (Block 1): on a sample confined to the cube, with the anchor's
sup-norm below `M` and the oscillation modulus below `η`, `n·ω̄²_{n,d}(X)` and the finite
grid quadrature agree up to `2Mη`. -/
private theorem prelimit_gap_le {n m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hmesh : Real.sqrt ((d : ℝ) / m) < δ) (M η : ℝ) (hM : 0 ≤ M)
    {X : Fin n → (Fin d → ℝ)}
    (hsup : cvmPathSupE (lStar d) X ≤ ENNReal.ofReal M)
    (hosc : cvmOscillationModulus (lStar d) δ hδ0 X ≤ η)
    (hcube : InCube X) :
    |(n : ℝ) * omegaBarSqD X
        - clippedQuadraticFunctional (fixedNet d m) (cvmGridWeight m) M (cvmPath (lStar d) n X)|
      ≤ 2 * M * η := by
  have hbridge : cvmPath (lStar d) n X = cvmRawPath n X := cvmPath_lStar_eq_cvmRawPath_of_inCube hcube
  have hAeq : (n : ℝ) * omegaBarSqD X = ∫ j, (cvmRawPath n X j) ^ 2 ∂(cvmIndexMeasure d) :=
    (integral_cvmRawProcess_sq_eq_n_mul_omegaBarSqD X).symm
  have hptbound : ∀ j : CvMIndex d, |cvmPath (lStar d) n X j| ≤ M := by
    intro j
    have hle : ENNReal.ofReal |cvmPath (lStar d) n X j| ≤ ENNReal.ofReal M :=
      (le_iSup (fun j => ENNReal.ofReal |cvmPath (lStar d) n X j|) j).trans hsup
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp hle
  have hclip_eq : ∀ j : CvMIndex d, clipTo M (cvmRawPath n X j) = cvmRawPath n X j := by
    intro j
    apply clipTo_eq_self_of_le
    have h1 := hptbound j
    rwa [hbridge] at h1
  have hAeqclip : (n : ℝ) * omegaBarSqD X
      = ∫ j, (clipTo M (cvmRawPath n X j)) ^ 2 ∂(cvmIndexMeasure d) := by
    rw [hAeq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun j => ?_)
    show cvmRawPath n X j ^ 2 = clipTo M (cvmRawPath n X j) ^ 2
    rw [hclip_eq j]
  rw [hAeqclip, hbridge]
  refine (cvmRaw_clipped_grid_error_le_of_oscillation hm hδ0 hmesh M hM hcube).trans ?_
  nlinarith [hosc, hM]

/-- **The limit gap** (Block 3, grid part): given the good event and the (elsewhere a.e.-only)
measurable-representative and relativization rewrites as explicit hypotheses, the finite
grid quadrature and `Q_M(Ĝ)` agree up to `2M·Σ_r cvmLimitChainThreshold(d, r+k)`. -/
private theorem limit_grid_gap_le {k : ℕ} (hd : 1 ≤ d) {G : CvMIndex d → ℝ}
    (hGeq1 : ∀ j, cvmLimitHatRel (lStar d) G j = cvmLimitHatMeas G j)
    (hGeq2 : ∀ j, cvmLimitHatMeas G j = cvmLimitHat G j)
    (hG : G ∈ cvmLimitGoodEvent d k) (M : ℝ) (hM : 0 ≤ M) :
    |clippedQuadraticFunctional (fixedNet d (4 ^ k)) (cvmGridWeight (4 ^ k)) M
          (cvmLimitHatRel (lStar d) G)
        - cvmLimitClippedIntegral M G|
      ≤ 2 * M * (∑' r : ℕ, cvmLimitChainThreshold d (r + k)) := by
  have hfun_eq : clippedQuadraticFunctional (fixedNet d (4 ^ k)) (cvmGridWeight (4 ^ k)) M
      (cvmLimitHatRel (lStar d) G)
      = clippedQuadraticFunctional (fixedNet d (4 ^ k)) (cvmGridWeight (4 ^ k)) M
          (cvmLimitHatMeas G) := by
    unfold clippedQuadraticFunctional
    exact Finset.sum_congr rfl (fun j _ => by rw [hGeq1 j])
  rw [hfun_eq]
  have hbound := cvmLimit_clipped_grid_error_le_on_goodEvent hd hGeq2 hG M hM
  unfold cvmLimitClippedIntegral
  rwa [abs_sub_comm]

/-- **The full quadratic null limit**: `n·ω̄²_{n,d} ⇒ cvmLimitQ(ν_d, Ĝ)`, in the repository's
outer-expectation language. `cvmLimitQ` (not `‖cvmLimitHatLp G‖²`) is the target since it is
already known measurable in `G` — see `CvMLimitQuadraticConvergence.lean`'s identification
corollaries for the norm/weighted-series representatives. -/
theorem cvm_normStat_tendsto_limitQuadratic (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    (g : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hg_bdd : ∀ x, |g x| ≤ C)
    (hg_uc : ∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| ≤ δ → |g x - g y| ≤ ε) :
    Tendsto (fun n => outerExpectationReal (cvmSampleMeasure d n)
        (fun X => g ((n : ℝ) * omegaBarSqD X)) C)
      atTop (𝓝 (∫ G, g (cvmLimitQ (cvmIndexMeasure d) G) ∂(cvmLimitProcess d))) := by
  have hg_cont : Continuous g := continuous_of_hg_uc hg_uc
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hCp1 : (0:ℝ) < C + 1 := by linarith
  -- ===== Step 1: choose M =====
  have hgapD := tendsto_integral_g_cvmLimitClippedIntegral_to_cvmLimitQ hd g hg_cont C hg_bdd
  obtain ⟨ND, hND⟩ := Metric.tendsto_atTop.mp hgapD (ε / 4) (by linarith)
  obtain ⟨Mtight, _hMtight0, Ntight, hNtight⟩ :=
    cvmPath_lStar_sup_tightness hd (ε / (32 * (C + 1))) (by positivity)
  set M0 : ℕ := max ND ⌈Mtight⌉₊ with hM0def
  set M : ℝ := (M0 : ℝ) with hMdef
  have hMpos : 0 ≤ M := by rw [hMdef]; positivity
  have hMge_tight : Mtight ≤ M := by
    rw [hMdef]
    calc Mtight ≤ (⌈Mtight⌉₊ : ℝ) := Nat.le_ceil Mtight
      _ ≤ (M0 : ℝ) := by exact_mod_cast le_max_right ND ⌈Mtight⌉₊
  have hNtight' : ∀ n, Ntight ≤ n →
      (cvmSampleMeasure d n) {ω | ENNReal.ofReal M < cvmPathSupE (lStar d) ω}
        ≤ ENNReal.ofReal (ε / (32 * (C + 1))) := by
    intro n hn
    refine le_trans (measure_mono ?_) (hNtight n hn)
    intro ω hω
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hMge_tight) hω
  have hgapD' : dist (∫ G, g (cvmLimitClippedIntegral (d := d) M G) ∂(cvmLimitProcess d))
      (∫ G, g (cvmLimitQ (cvmIndexMeasure d) G) ∂(cvmLimitProcess d)) < ε / 4 :=
    hND M0 (le_max_left ND ⌈Mtight⌉₊)
  -- ===== Step 2: choose η, δ, N_A (prelimit grid) =====
  obtain ⟨ρA, hρApos, hg_ucA⟩ := hg_uc (ε / 8) (by linarith)
  set η : ℝ := ρA / (2 * (M + 1)) with hηdef
  have hηpos : 0 < η := by rw [hηdef]; positivity
  have hMη_le : 2 * M * η ≤ ρA := by
    rw [hηdef, mul_div_assoc', div_le_iff₀ (by linarith : (0:ℝ) < 2 * (M + 1))]
    nlinarith [hρApos, hMpos]
  obtain ⟨δ, hδpos, NA, hNA⟩ :=
    cvmRaw_clipped_grid_error_badEvent_prob_le hd hηpos
      (show (0 : ℝ) < ε / (32 * (C + 1)) by positivity)
  -- ===== Step 3: choose kNet (limit grid + mesh) =====
  obtain ⟨ρC, hρCpos, hg_ucC⟩ := hg_uc (ε / 8) (by linarith)
  have hmesh_tendsto : Tendsto (fun k0 : ℕ => Real.sqrt ((d : ℝ) / 4 ^ k0)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun k0 : ℕ => (d : ℝ) / 4 ^ k0) atTop (𝓝 0) := by
      have hpow : Tendsto (fun k0 : ℕ => ((1 : ℝ) / 4) ^ k0) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hmul := hpow.const_mul (d : ℝ)
      simp only [mul_zero] at hmul
      have heq : (fun k0 : ℕ => (d : ℝ) * ((1 : ℝ) / 4) ^ k0) = (fun k0 : ℕ => (d : ℝ) / 4 ^ k0) := by
        funext k0; rw [div_pow, one_pow, mul_one_div]
      rwa [heq] at hmul
    have hcomp := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hlin
    rwa [Real.sqrt_zero] at hcomp
  obtain ⟨NK, hNK⟩ := Metric.tendsto_atTop.mp hmesh_tendsto δ hδpos
  obtain ⟨NC1, hNC1⟩ := Metric.tendsto_atTop.mp (tendsto_cvmLimitChainThreshold_tail_zero hd)
    (ρC / (2 * (M + 1))) (by positivity)
  obtain ⟨NC2, hNC2⟩ := ENNReal.tendsto_atTop_zero.mp (cvmLimitGoodEvent_compl_tendsto_zero hd)
    (ENNReal.ofReal (ε / (32 * (C + 1)))) (ENNReal.ofReal_pos.mpr (by positivity))
  set kNet : ℕ := max NK (max NC1 NC2) with hkNetdef
  have hmesh : Real.sqrt ((d : ℝ) / 4 ^ kNet) < δ := by
    have := hNK kNet (le_max_left NK (max NC1 NC2))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at this
  have hthresh_le : ∑' r : ℕ, cvmLimitChainThreshold d (r + kNet) ≤ ρC / (2 * (M + 1)) := by
    have h1 := hNC1 kNet (le_trans (le_max_left NC1 NC2) (le_max_right NK (max NC1 NC2)))
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg (fun r => (cvmLimitChainThreshold_pos hd (r + kNet)).le))] at h1
    exact h1.le
  have h2Mthresh_le : 2 * M * (∑' r : ℕ, cvmLimitChainThreshold d (r + kNet)) ≤ ρC := by
    refine le_trans (mul_le_mul_of_nonneg_left hthresh_le (by positivity)) ?_
    rw [mul_div_assoc', div_le_iff₀ (by linarith : (0:ℝ) < 2 * (M + 1))]
    nlinarith [hρCpos, hMpos]
  have hgoodcompl_le : (cvmLimitProcess d) (cvmLimitGoodEvent d kNet)ᶜ
      ≤ ENNReal.ofReal (ε / (32 * (C + 1))) :=
    hNC2 kNet (le_trans (le_max_right NC1 NC2) (le_max_right NK (max NC1 NC2)))
  -- ===== Gap C: the (fixed, n-independent) limit grid gap =====
  have hmismatch1_zero : (cvmLimitProcess d)
      {G : CvMIndex d → ℝ | ∃ j, cvmLimitHatRel (lStar d) G j ≠ cvmLimitHatMeas G j} = 0 := by
    have hae := cvmLimitHatRel_lStar_eq_cvmLimitHatMeas_ae hd
    rw [ae_iff] at hae
    have hseteq : {G : CvMIndex d → ℝ | ¬ ∀ j, cvmLimitHatRel (lStar d) G j = cvmLimitHatMeas G j}
        = {G : CvMIndex d → ℝ | ∃ j, cvmLimitHatRel (lStar d) G j ≠ cvmLimitHatMeas G j} := by
      ext G; simp
    rwa [hseteq] at hae
  have hmismatch2_zero : (cvmLimitProcess d)
      {G : CvMIndex d → ℝ | ∃ j, cvmLimitHatMeas G j ≠ cvmLimitHat G j} = 0 := by
    have hae := cvmLimitHatMeas_eq_cvmLimitHat (d := d) (hd := hd)
    rw [ae_iff] at hae
    have hseteq : {G : CvMIndex d → ℝ | ¬ ∀ j, cvmLimitHatMeas G j = cvmLimitHat G j}
        = {G : CvMIndex d → ℝ | ∃ j, cvmLimitHatMeas G j ≠ cvmLimitHat G j} := by
      ext G; simp
    rwa [hseteq] at hae
  set badC : Set (CvMIndex d → ℝ) := (cvmLimitGoodEvent d kNet)ᶜ
    ∪ ({G : CvMIndex d → ℝ | ∃ j, cvmLimitHatRel (lStar d) G j ≠ cvmLimitHatMeas G j}
      ∪ {G : CvMIndex d → ℝ | ∃ j, cvmLimitHatMeas G j ≠ cvmLimitHat G j}) with hbadCdef
  have hbadC_le : (cvmLimitProcess d) badC ≤ ENNReal.ofReal (ε / (32 * (C + 1))) := by
    rw [hbadCdef]
    have hstep1 := measure_union_le (μ := cvmLimitProcess d) (cvmLimitGoodEvent d kNet)ᶜ
      ({G : CvMIndex d → ℝ | ∃ j, cvmLimitHatRel (lStar d) G j ≠ cvmLimitHatMeas G j}
        ∪ {G : CvMIndex d → ℝ | ∃ j, cvmLimitHatMeas G j ≠ cvmLimitHat G j})
    have hstep2 : (cvmLimitProcess d)
        ({G : CvMIndex d → ℝ | ∃ j, cvmLimitHatRel (lStar d) G j ≠ cvmLimitHatMeas G j}
          ∪ {G : CvMIndex d → ℝ | ∃ j, cvmLimitHatMeas G j ≠ cvmLimitHat G j}) = 0 := by
      have hmu := measure_union_le (μ := cvmLimitProcess d)
        {G : CvMIndex d → ℝ | ∃ j, cvmLimitHatRel (lStar d) G j ≠ cvmLimitHatMeas G j}
        {G : CvMIndex d → ℝ | ∃ j, cvmLimitHatMeas G j ≠ cvmLimitHat G j}
      rw [hmismatch1_zero, hmismatch2_zero, add_zero] at hmu
      exact le_antisymm hmu bot_le
    rw [hstep2, add_zero] at hstep1
    exact hstep1.trans hgoodcompl_le
  have hABC : ∀ G, G ∉ badC →
      |clippedQuadraticFunctional (fixedNet d (4 ^ kNet)) (cvmGridWeight (4 ^ kNet)) M
            (cvmLimitHatRel (lStar d) G)
          - cvmLimitClippedIntegral M G| ≤ ρC := by
    intro G hG
    rw [hbadCdef] at hG
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_exists,
      not_not] at hG
    obtain ⟨hgood, hGeq1, hGeq2⟩ := hG
    exact (limit_grid_gap_le hd hGeq1 hGeq2 hgood M hMpos).trans h2Mthresh_le
  have hgapC := outerExpectationReal_dist_le_of_comp_gap (cvmLimitProcess d) badC
    (show (0:ℝ) ≤ ε / 8 by linarith) hC hABC g hg_bdd hg_ucC
  have hgapC' : |outerExpectationReal (cvmLimitProcess d)
        (fun G => g (clippedQuadraticFunctional (fixedNet d (4 ^ kNet)) (cvmGridWeight (4 ^ kNet))
          M (cvmLimitHatRel (lStar d) G))) C
      - outerExpectationReal (cvmLimitProcess d) (fun G => g (cvmLimitClippedIntegral M G)) C|
      ≤ ε / 4 := by
    refine hgapC.trans ?_
    have hCtoreal : ((cvmLimitProcess d) badC).toReal ≤ ε / (32 * (C + 1)) := by
      have := ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r := ε / (32 * (C + 1)))) hbadC_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hstep : ε / 8 + 2 * C * ((cvmLimitProcess d) badC).toReal
        ≤ ε / 8 + 2 * C * (ε / (32 * (C + 1))) := by
      gcongr
    refine hstep.trans ?_
    have hle1 : 2 * C * (ε / (32 * (C + 1))) ≤ ε / 16 := by
      rw [show 2 * C * (ε / (32 * (C + 1))) = ε * (C / (C + 1)) / 16 by field_simp; ring]
      have hratio : C / (C + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have : ε * (C / (C + 1)) ≤ ε * 1 := mul_le_mul_of_nonneg_left hratio hε.le
      linarith [this]
    linarith
  -- ===== Step 4: choose N (Block 1, Block 2) and assemble =====
  have hBlock2 := cvm_clipped_quadratic_pushforward_weak_convergence hd (lStar d)
    (lStar_mem_fixedNet d) (fixedNet d (4 ^ kNet)) (cvmGridWeight (4 ^ kNet))
    (cvmGridWeight_nonneg (4 ^ kNet)) M hMpos g C hC hg_bdd hg_uc
  obtain ⟨NB, hNB⟩ := Metric.tendsto_atTop.mp hBlock2 (ε / 4) (by linarith)
  refine ⟨max NA (max NB Ntight), fun n hn => ?_⟩
  have hnA : NA ≤ n := le_trans (le_max_left NA (max NB Ntight)) hn
  have hnB : NB ≤ n := le_trans (le_max_left NB Ntight) (le_trans (le_max_right NA (max NB Ntight)) hn)
  have hnT : Ntight ≤ n := le_trans (le_max_right NB Ntight) (le_trans (le_max_right NA (max NB Ntight)) hn)
  -- Gap A: the (n-dependent) prelimit approximation.
  set badA : Set (Fin n → (Fin d → ℝ)) :=
    {X | ENNReal.ofReal M < cvmPathSupE (lStar d) X}
      ∪ ({X | η < cvmOscillationModulus (lStar d) δ hδpos.le X} ∪ {X | ¬ InCube X}) with hbadAdef
  have hbadA_le : (cvmSampleMeasure d n) badA ≤ ENNReal.ofReal (ε / (16 * (C + 1))) := by
    rw [hbadAdef]
    refine le_trans (measure_union_le _ _) ?_
    have h1 := hNtight' n hnT
    have h2 := hNA n hnA
    calc (cvmSampleMeasure d n) {X | ENNReal.ofReal M < cvmPathSupE (lStar d) X}
        + (cvmSampleMeasure d n)
            ({X | η < cvmOscillationModulus (lStar d) δ hδpos.le X} ∪ {X | ¬ InCube X})
        ≤ ENNReal.ofReal (ε / (32 * (C + 1))) + ENNReal.ofReal (ε / (32 * (C + 1))) :=
          add_le_add h1 h2
      _ = ENNReal.ofReal (ε / (16 * (C + 1))) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          field_simp
          ring
  have hABA : ∀ X, X ∉ badA →
      |(n : ℝ) * omegaBarSqD X - clippedQuadraticFunctional (fixedNet d (4 ^ kNet))
          (cvmGridWeight (4 ^ kNet)) M (cvmPath (lStar d) n X)| ≤ ρA := by
    intro X hX
    rw [hbadAdef] at hX
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hX
    obtain ⟨hsup, hosc, hcube⟩ := hX
    exact (prelimit_gap_le (show 0 < 4 ^ kNet by positivity) hδpos.le (by push_cast; exact hmesh)
      M η hMpos hsup hosc hcube).trans hMη_le
  have hgapA := outerExpectationReal_dist_le_of_comp_gap (cvmSampleMeasure d n) badA
    (show (0:ℝ) ≤ ε / 8 by linarith) hC hABA g hg_bdd hg_ucA
  have hgapA' : |outerExpectationReal (cvmSampleMeasure d n)
        (fun X => g ((n : ℝ) * omegaBarSqD X)) C
      - outerExpectationReal (cvmSampleMeasure d n)
          (fun X => g (clippedQuadraticFunctional (fixedNet d (4 ^ kNet)) (cvmGridWeight (4 ^ kNet))
            M (cvmPath (lStar d) n X))) C|
      ≤ ε / 4 := by
    refine hgapA.trans ?_
    have hAtoreal : ((cvmSampleMeasure d n) badA).toReal ≤ ε / (16 * (C + 1)) := by
      have := ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r := ε / (16 * (C + 1)))) hbadA_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hstep : ε / 8 + 2 * C * ((cvmSampleMeasure d n) badA).toReal
        ≤ ε / 8 + 2 * C * (ε / (16 * (C + 1))) := by gcongr
    refine hstep.trans ?_
    have hle1 : 2 * C * (ε / (16 * (C + 1))) ≤ ε / 8 := by
      rw [show 2 * C * (ε / (16 * (C + 1))) = ε * (C / (C + 1)) / 8 by field_simp; ring]
      have hratio : C / (C + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hle : ε * (C / (C + 1)) ≤ ε * 1 := mul_le_mul_of_nonneg_left hratio hε.le
      linarith [hle]
    linarith
  -- Assemble the five-point telescope.
  set P0 := outerExpectationReal (cvmSampleMeasure d n) (fun X => g ((n : ℝ) * omegaBarSqD X)) C
    with hP0def
  set P1 := outerExpectationReal (cvmSampleMeasure d n)
    (fun X => g (clippedQuadraticFunctional (fixedNet d (4 ^ kNet)) (cvmGridWeight (4 ^ kNet)) M
      (cvmPath (lStar d) n X))) C with hP1def
  set P2 := outerExpectationReal (cvmLimitProcess d)
    (fun G => g (clippedQuadraticFunctional (fixedNet d (4 ^ kNet)) (cvmGridWeight (4 ^ kNet)) M
      (cvmLimitHatRel (lStar d) G))) C with hP2def
  set P3 := outerExpectationReal (cvmLimitProcess d)
    (fun G => g (cvmLimitClippedIntegral (d := d) M G)) C with hP3def
  set P4 := ∫ G, g (cvmLimitQ (cvmIndexMeasure d) G) ∂(cvmLimitProcess d) with hP4def
  have hd01 : dist P0 P1 ≤ ε / 4 := by rw [Real.dist_eq]; exact hgapA'
  have hd12 : dist P1 P2 < ε / 4 := hNB n hnB
  have hd23 : dist P2 P3 ≤ ε / 4 := by rw [Real.dist_eq]; exact hgapC'
  have hd34 : dist P3 P4 < ε / 4 := by
    have := hgapD'
    rwa [show (∫ G, g (cvmLimitClippedIntegral (d := d) M G) ∂(cvmLimitProcess d))
      = outerExpectationReal (cvmLimitProcess d)
          (fun G => g (cvmLimitClippedIntegral (d := d) M G)) C from
      (outerExpectationReal_eq_integral_of_measurable (cvmLimitProcess d)
        (hg_cont.measurable.comp (measurable_cvmLimitClippedIntegral M)) hC
        (fun ω => hg_bdd _)).symm] at this
  have htri4 : dist P0 P4 ≤ dist P0 P1 + dist P1 P2 + dist P2 P3 + dist P3 P4 := by
    calc dist P0 P4 ≤ dist P0 P1 + dist P1 P4 := dist_triangle _ _ _
      _ ≤ dist P0 P1 + (dist P1 P2 + dist P2 P4) := by gcongr; exact dist_triangle _ _ _
      _ ≤ dist P0 P1 + (dist P1 P2 + (dist P2 P3 + dist P3 P4)) := by
          gcongr; exact dist_triangle _ _ _
      _ = dist P0 P1 + dist P1 P2 + dist P2 P3 + dist P3 P4 := by ring
  calc dist P0 P4 ≤ dist P0 P1 + dist P1 P2 + dist P2 P3 + dist P3 P4 := htri4
    _ < ε := by linarith

end SteinGate
