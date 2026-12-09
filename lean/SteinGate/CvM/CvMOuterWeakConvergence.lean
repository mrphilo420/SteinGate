/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Step 8 — the outer-probability weak-convergence combinator

The final assembly of the Gaussian-chaining route
(`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`
§7): for a bounded, sup-norm uniformly continuous `h : (CvMIndex d → ℝ) → ℝ`, the
`outerExpectationReal` of `h ∘ cvmPath l0 n` converges to the `outerExpectationReal` of
`h ∘ cvmLimitHatRel l0` — van der Vaart–Wellner (1996) §1.9-style outer-probability weak
convergence for the general-`d` CvM process (`cvmOuterWeakConvergence`).

§7.4 found that `cvmLimitHat` is not provably measurable into the full (uncountable)
product space `CvMIndex d → ℝ` (`aemeasurable_pi_iff` needs `Countable (CvMIndex d)`,
which fails), so the target stays in `outerExpectationReal` form throughout rather than
being upgraded to an ordinary integral against a pushforward law of `Ĝ`. The bridge that
makes the final assembly possible anyway is `CvMCylinderExtend.lean`'s cylinder-function
machinery: although `h` itself isn't measurable on the full uncountable space, `h`
restricted to any *finite*-dimensional cylinder (`h ∘ cylinderExtend`, viewed on `J → ℝ`
for a finite `J`) genuinely *is* continuous, hence Borel measurable — exactly what's
needed to connect `outerExpectationReal (h ∘ cvmPathNet)` / `outerExpectationReal (h ∘
coarse rounding)` to Step 6's already-proven, genuinely measurable finite-dimensional
convergence (`cvmProcessRel_finiteDim_integral_tendsto`).

The assembly combines four pieces via a triangle inequality, splitting a target `ε` into
three `ε/3` budgets: Step 5 (`outerExpectation_h_diff_le`) + Step H
(`cvmOscillationModulus_asymptoticEquicontinuity`) bound `|A(n) - B(n)|` (pre-limit path
vs. its dyadic-net rounding); Step 6 bounds `|B(n) - M(k0)|` (net rounding vs. the
finite-dimensional limit marginal, for `k0` fixed); Step 7-rel
(`cvmLimitHatRel_outerExpectation_h_diff_le`) + the good-event tail bound
(`cvmLimitGoodEvent_compl_tendsto_zero`) bound `|M(k0) - L|` (finite marginal vs. the full
limit `Ĝrel`). `k0` is chosen large enough to satisfy all four side conditions
simultaneously via `Filter.Eventually.and`.
-/
import Mathlib
import SteinGate.CvM.CvMCylinderExtend
import SteinGate.CvM.CvMOuterExpectationHDiff
import SteinGate.CvM.CvMProcessRelFiniteDimIntegralTendsto
import SteinGate.CvM.CvMLimitHatOuterExpectation
import SteinGate.CvM.CvMLimitHatRel
import SteinGate.CvM.CvMAsymptoticEquicontinuity
import SteinGate.CvM.CvMLimitProcessRelMarginal
import SteinGate.CvM.CvMLimitChainSummable

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal BoundedContinuousFunction NNReal

/-- `h ∘ cvmPathNet` equals `h ∘ cylinderExtend` composed with restriction to `fixedNet d m`. -/
theorem h_comp_cvmPathNet_eq {d : ℕ} (l0 : CvMIndex d) (n m : ℕ)
    (h : (CvMIndex d → ℝ) → ℝ) (ω : Fin n → (Fin d → ℝ)) :
    h (cvmPathNet l0 n m ω)
      = h (cylinderExtend (fixedNet d m) (fixedRound m) (fixedRound_mem_fixedNet m)
          (Finset.restrict (fixedNet d m) (cvmPath l0 n ω))) := by
  rfl

/-- **Package `h ∘ cylinderExtend` as a bounded continuous function on `J → ℝ`.** -/
noncomputable def hCylinderBCF {d : ℕ} {J : Finset (CvMIndex d)}
    {π : CvMIndex d → CvMIndex d} (hπ : ∀ j, π j ∈ J)
    (h : (CvMIndex d → ℝ) → ℝ) (C : ℝ) (hh_bdd : ∀ f, |h f| ≤ C)
    (hh_uc : ∀ ε_h > 0, ∃ ρ > 0, ∀ f g, (∀ j, |f j - g j| ≤ ρ) → |h f - h g| ≤ ε_h) :
    (J → ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => h (cylinderExtend J π hπ x), continuous_h_comp_cylinderExtend hπ h hh_uc⟩
    (2 * C) (fun x y => by
      simp only [ContinuousMap.coe_mk]
      rw [Real.dist_eq]
      calc |h (cylinderExtend J π hπ x) - h (cylinderExtend J π hπ y)|
          ≤ |h (cylinderExtend J π hπ x)| + |h (cylinderExtend J π hπ y)| := abs_sub _ _
        _ ≤ C + C := add_le_add (hh_bdd _) (hh_bdd _)
        _ = 2 * C := by ring)

theorem hCylinderBCF_apply {d : ℕ} {J : Finset (CvMIndex d)}
    {π : CvMIndex d → CvMIndex d} (hπ : ∀ j, π j ∈ J)
    (h : (CvMIndex d → ℝ) → ℝ) (C : ℝ) (hh_bdd : ∀ f, |h f| ≤ C)
    (hh_uc : ∀ ε_h > 0, ∃ ρ > 0, ∀ f g, (∀ j, |f j - g j| ≤ ρ) → |h f - h g| ≤ ε_h)
    (x : J → ℝ) :
    hCylinderBCF hπ h C hh_bdd hh_uc x = h (cylinderExtend J π hπ x) := rfl

/-- `h ∘ cvmPathNet` is measurable. -/
theorem measurable_h_comp_cvmPathNet {d : ℕ} (l0 : CvMIndex d) (n m : ℕ)
    (h : (CvMIndex d → ℝ) → ℝ) (C : ℝ) (hh_bdd : ∀ f, |h f| ≤ C)
    (hh_uc : ∀ ε_h > 0, ∃ ρ > 0, ∀ f g, (∀ j, |f j - g j| ≤ ρ) → |h f - h g| ≤ ε_h) :
    Measurable (fun ω : Fin n → (Fin d → ℝ) => h (cvmPathNet l0 n m ω)) := by
  have heq : (fun ω : Fin n → (Fin d → ℝ) => h (cvmPathNet l0 n m ω))
      = (fun x : ↥(fixedNet d m) → ℝ =>
          hCylinderBCF (fixedRound_mem_fixedNet m) h C hh_bdd hh_uc x)
        ∘ (Finset.restrict (fixedNet d m)) ∘ (cvmPath l0 n) := by
    funext ω
    show h (cvmPathNet l0 n m ω) = hCylinderBCF (fixedRound_mem_fixedNet m) h C hh_bdd hh_uc
      (Finset.restrict (fixedNet d m) (cvmPath l0 n ω))
    rw [hCylinderBCF_apply]
    exact h_comp_cvmPathNet_eq l0 n m h ω
  rw [heq]
  exact (map_continuous (hCylinderBCF (fixedRound_mem_fixedNet m) h C hh_bdd hh_uc)).measurable.comp
    ((Finset.measurable_restrict (fixedNet d m)).comp (measurable_cvmPath l0 n))

/-- **`outerExpectationReal` of `h ∘ cvmPathNet` equals the ordinary integral of the
cylinder BCF**, matching Step 6's own form exactly. -/
theorem outerExpectationReal_h_comp_cvmPathNet_eq {d : ℕ} [Nonempty (CvMIndex d)]
    (l0 : CvMIndex d) (n m : ℕ)
    (h : (CvMIndex d → ℝ) → ℝ) (C : ℝ) (hC : 0 ≤ C) (hh_bdd : ∀ f, |h f| ≤ C)
    (hh_uc : ∀ ε_h > 0, ∃ ρ > 0, ∀ f g, (∀ j, |f j - g j| ≤ ρ) → |h f - h g| ≤ ε_h) :
    outerExpectationReal (cvmSampleMeasure d n) (fun ω => h (cvmPathNet l0 n m ω)) C
      = ∫ x, hCylinderBCF (fixedRound_mem_fixedNet m) h C hh_bdd hh_uc x
          ∂((ProbabilityMeasure.map
              (⟨cvmSampleMeasure d n, inferInstance⟩ : ProbabilityMeasure (Fin n → (Fin d → ℝ)))
              (fun x : Fin n → (Fin d → ℝ) =>
                fun j : (fixedNet d m : Finset (CvMIndex d)) =>
                  cvmProcessRel l0 n (j : CvMIndex d) x) :
            ProbabilityMeasure (↥(fixedNet d m) → ℝ))) := by
  rw [outerExpectationReal_eq_integral_of_measurable _
    (measurable_h_comp_cvmPathNet l0 n m h C hh_bdd hh_uc) hC (fun ω => hh_bdd _)]
  have hcoe : (↑(ProbabilityMeasure.map
        (⟨cvmSampleMeasure d n, inferInstance⟩ : ProbabilityMeasure (Fin n → (Fin d → ℝ)))
        (fun x : Fin n → (Fin d → ℝ) =>
          fun j : (fixedNet d m : Finset (CvMIndex d)) =>
            cvmProcessRel l0 n (j : CvMIndex d) x)) :
        Measure (↥(fixedNet d m) → ℝ))
      = Measure.map _ (cvmSampleMeasure d n) := rfl
  rw [hcoe]
  rw [integral_map (measurable_pi_iff.mpr
    (fun j : (fixedNet d m : Finset (CvMIndex d)) => cvmProcessRel_meas l0 n (j : CvMIndex d))
    ).aemeasurable (hCylinderBCF (fixedRound_mem_fixedNet m) h C hh_bdd hh_uc).continuous.aestronglyMeasurable]
  congr 1

/-- **The limit-side analogue**: `outerExpectationReal` of `h` applied to the coarse
`Ĝrel`-rounding equals the ordinary integral of `hCylinderBCF` against
`cvmLimitProcessRel d l0`'s `J`-marginal — provided `l0 ∈ J` (so the base point is fixed
by its own rounding). -/
theorem outerExpectationReal_h_comp_coarseRel_eq {d : ℕ} [Nonempty (CvMIndex d)]
    {k0 : ℕ} (l0 : CvMIndex d) (hl0 : l0 ∈ fixedNet d (4 ^ k0))
    (h : (CvMIndex d → ℝ) → ℝ) (C : ℝ) (hC : 0 ≤ C) (hh_bdd : ∀ f, |h f| ≤ C)
    (hh_uc : ∀ ε_h > 0, ∃ ρ > 0, ∀ f g, (∀ j, |f j - g j| ≤ ρ) → |h f - h g| ≤ ε_h) :
    outerExpectationReal (cvmLimitProcess d)
        (fun G => h (fun j => G (fixedRound (4 ^ k0) j) - G (fixedRound (4 ^ k0) l0))) C
      = ∫ x, hCylinderBCF (fixedRound_mem_fixedNet (4 ^ k0)) h C hh_bdd hh_uc x
          ∂((cvmLimitProcessRel d l0).map (Finset.restrict (fixedNet d (4 ^ k0)))) := by
  have hround_l0 : fixedRound (4 ^ k0) l0 = l0 := fixedRound_eq_self_of_mem (by positivity) hl0
  have hfun_eq : (fun G : CvMIndex d → ℝ =>
      h (fun j => G (fixedRound (4 ^ k0) j) - G (fixedRound (4 ^ k0) l0)))
      = (fun G : CvMIndex d → ℝ =>
          hCylinderBCF (fixedRound_mem_fixedNet (4 ^ k0)) h C hh_bdd hh_uc
            (Finset.restrict (fixedNet d (4 ^ k0)) (fun j => G j - G l0))) := by
    funext G
    rw [hCylinderBCF_apply, hround_l0]
    rfl
  rw [hfun_eq]
  have hmeas : Measurable (fun G : CvMIndex d → ℝ =>
      hCylinderBCF (fixedRound_mem_fixedNet (4 ^ k0)) h C hh_bdd hh_uc
        (Finset.restrict (fixedNet d (4 ^ k0)) (fun j => G j - G l0))) :=
    (hCylinderBCF (fixedRound_mem_fixedNet (4 ^ k0)) h C hh_bdd hh_uc).continuous.measurable.comp
      ((Finset.measurable_restrict (fixedNet d (4 ^ k0))).comp
        (measurable_cvmLimitProcessRel_map l0))
  rw [outerExpectationReal_eq_integral_of_measurable _ hmeas hC (fun G => hh_bdd _)]
  unfold cvmLimitProcessRel
  rw [Measure.map_map (Finset.measurable_restrict (fixedNet d (4 ^ k0)))
    (measurable_cvmLimitProcessRel_map l0)]
  have hcompmeas : Measurable ((Finset.restrict (fixedNet d (4 ^ k0)))
      ∘ (fun G : CvMIndex d → ℝ => fun j => G j - G l0)) :=
    (Finset.measurable_restrict (fixedNet d (4 ^ k0))).comp (measurable_cvmLimitProcessRel_map l0)
  have hbcfmeas := (hCylinderBCF (fixedRound_mem_fixedNet (4 ^ k0)) h C hh_bdd hh_uc).continuous.aestronglyMeasurable
    (μ := Measure.map ((Finset.restrict (fixedNet d (4 ^ k0)))
      ∘ (fun G : CvMIndex d → ℝ => fun j => G j - G l0)) (cvmLimitProcess d))
  rw [integral_map hcompmeas.aemeasurable hbcfmeas]
  rfl

/-- **Step 8 — the full outer-probability weak-convergence combinator.**
For any bounded, sup-norm uniformly continuous `h : (CvMIndex d → ℝ) → ℝ`, the
`outerExpectationReal` of `h` along the pre-limit path `cvmPath l0 n` converges to the
`outerExpectationReal` of `h` along the limiting (relativized) Gaussian process
`cvmLimitHatRel l0`. Van der Vaart–Wellner (1996) §1.9-style outer-probability weak
convergence for the general-`d` CvM process. -/
theorem cvmOuterWeakConvergence {d : ℕ} (hd : 1 ≤ d) [Nonempty (CvMIndex d)]
    {k00 : ℕ} (l0 : CvMIndex d) (hl0 : l0 ∈ fixedNet d (4 ^ k00))
    (h : (CvMIndex d → ℝ) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hh_bdd : ∀ f, |h f| ≤ C)
    (hh_uc : ∀ ε_h > 0, ∃ ρ > 0, ∀ f g, (∀ j, |f j - g j| ≤ ρ) → |h f - h g| ≤ ε_h) :
    Tendsto (fun n => outerExpectationReal (cvmSampleMeasure d n) (fun ω => h (cvmPath l0 n ω)) C)
      atTop (𝓝 (outerExpectationReal (cvmLimitProcess d) (fun G => h (cvmLimitHatRel l0 G)) C)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ρ, hρpos, hρspec⟩ := hh_uc (ε / 6) (by linarith)
  set η : ℝ := ε / (6 * (2 * C + 1)) with hηdef
  have hCpos : (0:ℝ) < 2 * C + 1 := by linarith
  have hηpos : 0 < η := by positivity
  obtain ⟨δ, hδpos, N_H, hN_H⟩ := cvmOscillationModulus_asymptoticEquicontinuity hd l0 ρ hρpos η hηpos
  -- (i) eventually k00 ≤ k0
  have hev1 : ∀ᶠ k0 : ℕ in atTop, k00 ≤ k0 := eventually_ge_atTop k00
  -- (ii) eventually sqrt(d/4^k0) < δ
  have hlin : Tendsto (fun k0 : ℕ => (d:ℝ) / 4 ^ k0) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k0 : ℕ => ((1:ℝ)/4) ^ k0) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul := hpow.const_mul (d:ℝ)
    simp only [mul_zero] at hmul
    have heq : (fun k0 : ℕ => (d:ℝ) * ((1:ℝ)/4) ^ k0) = (fun k0 : ℕ => (d:ℝ) / 4 ^ k0) := by
      funext k0; rw [div_pow, one_pow, mul_one_div]
    rwa [heq] at hmul
  have hsqrt_tendsto : Tendsto (fun k0 : ℕ => Real.sqrt ((d:ℝ) / 4 ^ k0)) atTop (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto (0:ℝ)).comp hlin
    rw [Real.sqrt_zero] at hcomp
    exact hcomp
  have hev2 : ∀ᶠ k0 : ℕ in atTop, Real.sqrt ((d:ℝ) / 4 ^ k0) < δ := by
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hsqrt_tendsto δ hδpos
    filter_upwards [eventually_ge_atTop N2] with k0 hk0
    have := hN2 k0 hk0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at this
    exact this
  -- (iii) eventually tail sum ≤ ρ/2
  have hev3 : ∀ᶠ k0 : ℕ in atTop, (∑' m : ℕ, cvmLimitChainThreshold d (m + k0)) ≤ ρ / 2 := by
    obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.mp (tendsto_cvmLimitChainThreshold_tail_zero hd)
      (ρ / 2) (by linarith)
    filter_upwards [eventually_ge_atTop N3] with k0 hk0
    have := hN3 k0 hk0
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg (fun m => (cvmLimitChainThreshold_pos hd (m + k0)).le))] at this
    exact this.le
  -- (iv) eventually the good-event complement measure ≤ ofReal η
  have hev4 : ∀ᶠ k0 : ℕ in atTop, (cvmLimitProcess d) (cvmLimitGoodEvent d k0)ᶜ ≤ ENNReal.ofReal η := by
    obtain ⟨N4, hN4⟩ := ENNReal.tendsto_atTop_zero.mp (cvmLimitGoodEvent_compl_tendsto_zero hd)
      (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hηpos)
    filter_upwards [eventually_ge_atTop N4] with k0 hk0
    exact hN4 k0 hk0
  obtain ⟨k0, hk0_1, hk0_2, hk0_3, hk0_4⟩ := (hev1.and (hev2.and (hev3.and hev4))).exists
  set m : ℕ := 4 ^ k0 with hmdef
  have hmpos : 0 < m := by positivity
  have hl0' : l0 ∈ fixedNet d m := fixedNet_mono hk0_1 hl0
  have hmcast : (m : ℝ) = (4:ℝ) ^ k0 := by rw [hmdef]; push_cast; ring
  have hδnet : Real.sqrt ((d:ℝ) / (m:ℝ)) < δ := by rw [hmcast]; exact hk0_2
  -- shared bound: 2*C*η ≤ ε/6 (in fact ε/6 - 2*C*η = η exactly).
  have hne1 : (2*C + 1 : ℝ) ≠ 0 := hCpos.ne'
  have hkey_eta : ε/6 - 2*C*η = η := by
    rw [hηdef]; field_simp; ring
  have hle_eta : 2*C*η ≤ ε/6 := by linarith [hkey_eta, hηpos]
  -- β1(n): |A(n) - B(n)| ≤ ε/3, using Step 5 + Step H.
  have hβ1 : ∀ n, N_H ≤ n →
      |outerExpectationReal (cvmSampleMeasure d n) (fun ω => h (cvmPath l0 n ω)) C
        - outerExpectationReal (cvmSampleMeasure d n) (fun ω => h (cvmPathNet l0 n m ω)) C|
      ≤ ε / 3 := by
    intro n hn
    have hStep5 := outerExpectation_h_diff_le l0 n m hmpos h C hC hh_bdd
      (le_of_lt (by linarith : (0:ℝ) < ε/6)) hρspec hδpos.le hδnet
    have hmeasbound : (cvmSampleMeasure d n) {ω | ρ < cvmOscillationModulus l0 δ hδpos.le ω}
        ≤ ENNReal.ofReal η := hN_H n hn
    have hStep5' : outerExpectation (cvmSampleMeasure d n)
        (fun ω => ENNReal.ofReal |h (cvmPath l0 n ω) - h (cvmPathNet l0 n m ω)|)
        ≤ ENNReal.ofReal (ε/6) + ENNReal.ofReal (2*C) * ENNReal.ofReal η :=
      hStep5.trans (by gcongr)
    have hrw : ENNReal.ofReal (ε/6) + ENNReal.ofReal (2*C) * ENNReal.ofReal η
        = ENNReal.ofReal (ε/6 + 2*C*η) := by
      rw [← ENNReal.ofReal_mul (by linarith : (0:ℝ) ≤ 2*C),
        ← ENNReal.ofReal_add (by linarith : (0:ℝ) ≤ ε/6) (by positivity : (0:ℝ) ≤ 2*C*η)]
    rw [hrw] at hStep5'
    have hle3 : ε/6 + 2*C*η ≤ ε/3 := by linarith [hle_eta]
    have hfin : outerExpectation (cvmSampleMeasure d n)
        (fun ω => ENNReal.ofReal |h (cvmPath l0 n ω) - h (cvmPathNet l0 n m ω)|)
        ≤ ENNReal.ofReal (ε/3) :=
      hStep5'.trans (ENNReal.ofReal_le_ofReal hle3)
    have htoreal : (outerExpectation (cvmSampleMeasure d n)
        (fun ω => ENNReal.ofReal |h (cvmPath l0 n ω) - h (cvmPathNet l0 n m ω)|)).toReal
        ≤ ε/3 := by
      have := ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r := ε/3)) hfin
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    have hab := outerExpectationReal_le_add (cvmSampleMeasure d n)
      (fun ω => h (cvmPath l0 n ω)) (fun ω => h (cvmPathNet l0 n m ω)) C hC
      (fun ω => hh_bdd _) (fun ω => hh_bdd _)
    have hba := outerExpectationReal_le_add (cvmSampleMeasure d n)
      (fun ω => h (cvmPathNet l0 n m ω)) (fun ω => h (cvmPath l0 n ω)) C hC
      (fun ω => hh_bdd _) (fun ω => hh_bdd _)
    have habs_eq : ∀ ω : Fin n → (Fin d → ℝ),
        ENNReal.ofReal |h (cvmPathNet l0 n m ω) - h (cvmPath l0 n ω)|
          = ENNReal.ofReal |h (cvmPath l0 n ω) - h (cvmPathNet l0 n m ω)| := by
      intro ω; rw [abs_sub_comm]
    rw [show (fun ω => ENNReal.ofReal |h (cvmPathNet l0 n m ω) - h (cvmPath l0 n ω)|)
        = (fun ω => ENNReal.ofReal |h (cvmPath l0 n ω) - h (cvmPathNet l0 n m ω)|) from
      funext habs_eq] at hba
    rw [abs_le]
    constructor
    · linarith [hba, htoreal]
    · linarith [hab, htoreal]
  -- β3: |M(k0) - L| ≤ ε/3, using Step 7-rel.
  have hβ3 :
      |outerExpectationReal (cvmLimitProcess d)
          (fun G => h (fun j => G (fixedRound m j) - G (fixedRound m l0))) C
        - outerExpectationReal (cvmLimitProcess d) (fun G => h (cvmLimitHatRel l0 G)) C|
      ≤ ε / 3 := by
    have hStep7 := cvmLimitHatRel_outerExpectation_h_diff_le hd l0 h C hC hh_bdd
      (le_of_lt (by linarith : (0:ℝ) < ε/6)) hρspec (k0 := k0) (by linarith [hk0_3])
    have hStep7' : outerExpectation (cvmLimitProcess d)
        (fun G => ENNReal.ofReal |h (cvmLimitHatRel l0 G)
          - h (fun j => G (fixedRound m j) - G (fixedRound m l0))|)
        ≤ ENNReal.ofReal (ε/6) + ENNReal.ofReal (2*C) * ENNReal.ofReal η :=
      hStep7.trans (by gcongr)
    have hrw : ENNReal.ofReal (ε/6) + ENNReal.ofReal (2*C) * ENNReal.ofReal η
        = ENNReal.ofReal (ε/6 + 2*C*η) := by
      rw [← ENNReal.ofReal_mul (by linarith : (0:ℝ) ≤ 2*C),
        ← ENNReal.ofReal_add (by linarith : (0:ℝ) ≤ ε/6) (by positivity : (0:ℝ) ≤ 2*C*η)]
    rw [hrw] at hStep7'
    have hle3 : ε/6 + 2*C*η ≤ ε/3 := by linarith [hle_eta]
    have hfin : outerExpectation (cvmLimitProcess d)
        (fun G => ENNReal.ofReal |h (cvmLimitHatRel l0 G)
          - h (fun j => G (fixedRound m j) - G (fixedRound m l0))|)
        ≤ ENNReal.ofReal (ε/3) :=
      hStep7'.trans (ENNReal.ofReal_le_ofReal hle3)
    have hab := outerExpectationReal_le_add (cvmLimitProcess d)
      (fun G => h (fun j => G (fixedRound m j) - G (fixedRound m l0)))
      (fun G => h (cvmLimitHatRel l0 G)) C hC (fun G => hh_bdd _) (fun G => hh_bdd _)
    have hba := outerExpectationReal_le_add (cvmLimitProcess d)
      (fun G => h (cvmLimitHatRel l0 G))
      (fun G => h (fun j => G (fixedRound m j) - G (fixedRound m l0))) C hC
      (fun G => hh_bdd _) (fun G => hh_bdd _)
    have habs_eq : ∀ G : CvMIndex d → ℝ,
        ENNReal.ofReal |h (fun j => G (fixedRound m j) - G (fixedRound m l0))
          - h (cvmLimitHatRel l0 G)|
          = ENNReal.ofReal |h (cvmLimitHatRel l0 G)
            - h (fun j => G (fixedRound m j) - G (fixedRound m l0))| := by
      intro G; rw [abs_sub_comm]
    rw [show (fun G => ENNReal.ofReal |h (fun j => G (fixedRound m j) - G (fixedRound m l0))
        - h (cvmLimitHatRel l0 G)|)
        = (fun G => ENNReal.ofReal |h (cvmLimitHatRel l0 G)
            - h (fun j => G (fixedRound m j) - G (fixedRound m l0))|) from
      funext habs_eq] at hab
    have htoreal : (outerExpectation (cvmLimitProcess d)
        (fun G => ENNReal.ofReal |h (cvmLimitHatRel l0 G)
          - h (fun j => G (fixedRound m j) - G (fixedRound m l0))|)).toReal ≤ ε/3 := by
      have := ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r := ε/3)) hfin
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    rw [abs_le]
    constructor
    · linarith [hab, htoreal]
    · linarith [hba, htoreal]
  -- β2(n): B(n) → M(k0), via Step 6 and the bridging equalities.
  have hM_eq : outerExpectationReal (cvmLimitProcess d)
      (fun G => h (fun j => G (fixedRound m j) - G (fixedRound m l0))) C
      = ∫ x, hCylinderBCF (fixedRound_mem_fixedNet m) h C hh_bdd hh_uc x
          ∂((ProbabilityMeasure.map
              (⟨cvmLimitProcessRel d l0, inferInstance⟩ : ProbabilityMeasure (CvMIndex d → ℝ))
              (fixedNet d m).restrict :
            ProbabilityMeasure (↥(fixedNet d m) → ℝ))) := by
    rw [outerExpectationReal_h_comp_coarseRel_eq l0 hl0' h C hC hh_bdd hh_uc]
    rfl
  have hStep6 := cvmProcessRel_finiteDim_integral_tendsto d l0 (fixedNet d m)
    (hCylinderBCF (fixedRound_mem_fixedNet m) h C hh_bdd hh_uc)
  obtain ⟨N6, hN6⟩ := Metric.tendsto_atTop.mp hStep6 (ε / 3) (by linarith)
  have hβ2 : ∀ n, N6 ≤ n →
      |outerExpectationReal (cvmSampleMeasure d n) (fun ω => h (cvmPathNet l0 n m ω)) C
        - outerExpectationReal (cvmLimitProcess d)
            (fun G => h (fun j => G (fixedRound m j) - G (fixedRound m l0))) C| < ε / 3 := by
    intro n hn
    have hd6 := hN6 n hn
    rw [outerExpectationReal_h_comp_cvmPathNet_eq l0 n m h C hC hh_bdd hh_uc, hM_eq]
    rwa [Real.dist_eq] at hd6
  have htri : ∀ a b c : ℝ, |a - c| ≤ |a - b| + |b - c| := fun a b c => by
    have := dist_triangle a b c
    simpa [Real.dist_eq] using this
  refine ⟨max N_H N6, fun n hn => ?_⟩
  have hn1 : N_H ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N6 ≤ n := le_trans (le_max_right _ _) hn
  have h1 := hβ1 n hn1
  have h2 := hβ2 n hn2
  have h3 := hβ3
  have h123 := htri
    (outerExpectationReal (cvmSampleMeasure d n) (fun ω => h (cvmPath l0 n ω)) C)
    (outerExpectationReal (cvmSampleMeasure d n) (fun ω => h (cvmPathNet l0 n m ω)) C)
    (outerExpectationReal (cvmLimitProcess d) (fun G => h (cvmLimitHatRel l0 G)) C)
  have h234 := htri
    (outerExpectationReal (cvmSampleMeasure d n) (fun ω => h (cvmPathNet l0 n m ω)) C)
    (outerExpectationReal (cvmLimitProcess d)
        (fun G => h (fun j => G (fixedRound m j) - G (fixedRound m l0))) C)
    (outerExpectationReal (cvmLimitProcess d) (fun G => h (cvmLimitHatRel l0 G)) C)
  rw [Real.dist_eq]
  linarith [h123, h234, h1, h2, h3]

end SteinGate
