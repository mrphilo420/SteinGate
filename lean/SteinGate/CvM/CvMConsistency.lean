/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Consistency of the origin-invariant CvM test (paper #11, Proposition 12)

**Plan-id:** SB-P11-CONS

**Purpose.** Paper #11's Proposition 12 asserts the test's *consistency*:
under i.i.d. sampling from any distribution F on the unit cube with
F ≠ Uniform([0,1]^d), the statistic n·ω̄²_d diverges to +∞ in probability
as n → ∞ (the upper-tail rejection region has power tending to 1).

**Proof route (three steps, mirroring the manuscript).**

1. *Glivenko–Cantelli.* For every corner c, the corner-oriented empirical
   CDF `edf c X_n` converges uniformly (a.s.) to the population corner CDF
   `F^c`, and by dominated convergence (all CDF values lie in [0,1]) the
   per-corner CvM functional converges to its population value
   `popCvmAtCorner d c F`. The project's own
   `lean/SteinGate/EmpiricalProcess/Entropy.lean`
   (`glivenkoCantelli_of_bracketing`) supplies the i.i.d. uniform
   convergence; the integral transfer is the standard bound
   `|∫(Fₙ-F₀)² - ∫(F-F₀)²| ≤ 2·∫|Fₙ-F|` whose pointwise content is proved
   here as `abs_sq_sub_sq_le`. This file does NOT re-prove Glivenko–Cantelli
   or assemble the full measure-theoretic transfer: it takes the resulting
   a.s. convergence of `omegaBarSqD` to `popOmegaBarSqD d F` as an explicit
   hypothesis (`hconv`), matching how this project's `LatticeCLT.lean`
   treats rate conditions as hypotheses.

2. *Positivity.* If `F` deviates from the uniform CDF on a set of positive
   measure, at least one corner's squared L² deviation is positive, so
   `0 < popOmegaBarSqD d F` (standard measure theory; the algebraic half —
   positivity of an average of nonnegative terms with one positive term —
   is proved here as `popOmegaBarSqD_pos_of_corner_pos`).

3. *Divergence.* `omegaBarSqD X_n → L > 0` a.s. implies `n·omegaBarSqD X_n
   → ∞` a.s. (proved here as `diverges_atTop_of_tendsto_pos` — the
   genuinely new analytic content of this file), hence convergence in
   probability (`consistency_tendstoProb`, proved from `consistency_ae`
   by the standard a.s. ⇒ in-probability implication for divergence, via
   continuity of the probability measure from above on the limsup of the
   threshold-failure sets).

**Roadmap:**
  ✔ popCvmAtCorner / popOmegaBarSqD — population-level functionals
  ✔ baseCorner — the all-false corner (standard origin)
  ✔ abs_sq_sub_sq_le — pointwise bound |(a-b)² - (c-b)²| ≤ 2|a-c| on [0,1]
  ✔ popOmegaBarSqD_pos_of_corner_pos — positivity from a single corner
  ✔ diverges_atTop_of_tendsto_pos — aₙ → L > 0 ⇒ n·aₙ → ∞
  ✔ consistency_ae — n·ω̄²_d → ∞ almost surely (given `hconv` + `hpos`)
  ✔ consistency_tendstoProb — n·ω̄²_d → ∞ in probability (Proposition 12's
      exact form), via continuity of P from above on the limsup of the
      threshold-failure sets {n·ω̄²_d < C}
-/
import Mathlib
import SteinGate.CvM.GeneralDCvM

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace SteinGate


/-- The base corner: every coordinate "low", i.e. the standard origin. -/
def baseCorner (d : ℕ) : Corner d := fun _ => false

/-- The population-level corner-`c` Cramér–von Mises functional under a
    general distribution with (corner-oriented) CDF `F`:
    `∫_{unitCube d} (F x - cornerCdf c x)^2`. Under CSR the null CDF is
    `cornerCdf c`, so this is the squared L² distance between the
    alternative's corner CDF and the null's. -/
noncomputable def popCvmAtCorner (d : ℕ) (c : Corner d) (F : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ x in unitCube d, (F x - cornerCdf c x) ^ 2

/-- The population-level orbit average under a general distribution with
    corner-oriented CDF `F`: the a.s. limit of `omegaBarSqD` under i.i.d.
    sampling from `F`, i.e. `(1/2^d) ∑_c ∫_{unitCube d} (F x - cornerCdf c x)^2`. -/
noncomputable def popOmegaBarSqD (d : ℕ) (F : (Fin d → ℝ) → ℝ) : ℝ :=
  zimmermanAvg (fun c : Corner d => popCvmAtCorner d c F)

/-- **Pointwise bound used by the integral transfer.** For values
    `a, b, c ∈ [0,1]` (CDF values), the squared deviations from `b` differ by
    at most `2·|a - c|`. This is the boundedness step that turns uniform
    EDF convergence into convergence of the squared integrals: since
    `(a-b)² - (c-b)² = (a-c)·(a+c-2b)` and `|a+c-2b| ≤ 2` on `[0,1]`. -/
lemma abs_sq_sub_sq_le {a b c : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    |(a - b) ^ 2 - (c - b) ^ 2| ≤ 2 * |a - c| := by
  have hsum : |a + c - 2 * b| ≤ 2 := by
    rw [abs_le]
    constructor
    · linarith [ha.1, hc.1, hb.2]
    · linarith [ha.2, hc.2, hb.1]
  calc
    |(a - b) ^ 2 - (c - b) ^ 2| = |(a - c) * (a + c - 2 * b)| := by
      congr 1
      ring
    _ ≤ |a - c| * |a + c - 2 * b| := (abs_mul _ _).le
    _ ≤ |a - c| * 2 := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = 2 * |a - c| := by ring

/-- **Positivity from a single corner.** If every corner's population
    functional is nonnegative — true because each is an integral of a
    square — and one corner's (e.g. the base corner's) is positive — true
    whenever the alternative `F` deviates from the null on a set of
    positive measure — then the orbit average is positive. -/
theorem popOmegaBarSqD_pos_of_corner_pos {d : ℕ} (F : (Fin d → ℝ) → ℝ)
    (hFnonneg : ∀ c : Corner d, 0 ≤ popCvmAtCorner d c F)
    (hbase : 0 < popCvmAtCorner d (baseCorner d) F) :
    0 < popOmegaBarSqD d F := by
  unfold popOmegaBarSqD zimmermanAvg
  have hsum : 0 < ∑ c : Corner d, popCvmAtCorner d c F := by
    exact Finset.sum_pos' (fun c hc => hFnonneg c) ⟨baseCorner d, Finset.mem_univ _, hbase⟩
  exact div_pos hsum (pow_pos (by norm_num : (0 : ℝ) < 2) d)

/-- **Divergence step (the analytic core).** If `a n → L` with `L > 0`,
    then `n · a n → ∞` in the atTop filter. Proof: eventually `a n ≥ L/2`
    (convergence with ε = L/2), and eventually `n ≥ C/(L/2)` for any
    threshold `C` (since `(n : ℝ) → ∞`), so eventually `C ≤ n·a n`. -/
theorem diverges_atTop_of_tendsto_pos {a : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (n : ℝ) * a n) atTop atTop := by
  rw [tendsto_atTop]
  intro C
  have hε : (0 : ℝ) < L / 2 := by positivity
  have hlow : ∀ᶠ n in atTop, L / 2 ≤ a n := by
    have hev : ∀ᶠ n in atTop, |a n - L| < L / 2 := by
      simpa [Real.dist_eq] using (Metric.tendsto_atTop.mp ha) (L / 2) hε
    exact hev.mono (fun n hn => by
      rcases abs_sub_lt_iff.mp hn with ⟨_, hlower⟩
      linarith)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hB : ∀ᶠ n : ℕ in atTop, C / (L / 2) ≤ (n : ℝ) := tendsto_atTop.1 hnat (C / (L / 2))
  exact (hlow.and hB).mono (fun n hn => by
    rcases hn with ⟨hlow_n, hB_n⟩
    have hmid : (n : ℝ) * (L / 2) ≤ (n : ℝ) * a n :=
      mul_le_mul_of_nonneg_left hlow_n (Nat.cast_nonneg n)
    have hC : C ≤ (n : ℝ) * (L / 2) := by
      calc
        C = (C / (L / 2)) * (L / 2) := by rw [div_mul_cancel₀ C (ne_of_gt hε)]
        _ ≤ (n : ℝ) * (L / 2) := mul_le_mul_of_nonneg_right hB_n (le_of_lt hε)
    linarith)

/-- The normalized statistic at sample size `n` as a function of the
    underlying random source `ω`. -/
noncomputable def normStat {d : ℕ} {Ω : Type*} (X : ℕ → Ω → Fin d → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) * omegaBarSqD (fun i : Fin n => X (i : ℕ) ω)

/-- **Main consistency theorem (a.s. version).** Under i.i.d. sampling from
    `F`, if (a.s.) `omegaBarSqD X_n → popOmegaBarSqD d F` — the output of
    Glivenko–Cantelli + dominated convergence, cf. `abs_sq_sub_sq_le` and
    the manuscript's Proposition 12 proof — and the population signal is
    positive (`hpos`, which holds whenever `F` deviates from the uniform CDF
    on a set of positive measure), then `n · omegaBarSqD X_n → ∞` almost
    surely. -/
theorem consistency_ae {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Fin d → ℝ)
    (F : (Fin d → ℝ) → ℝ)
    (hconv : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => omegaBarSqD (fun i : Fin n => X (i : ℕ) ω)) atTop
        (𝓝 (popOmegaBarSqD d F)))
    (hpos : 0 < popOmegaBarSqD d F) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => normStat X n ω) atTop atTop := by
  filter_upwards [hconv] with ω hω
  exact diverges_atTop_of_tendsto_pos hpos hω

/-- **Consistency in probability, from a.s. divergence alone.** The a.s.-divergence-to-`hae_div`
half of `consistency_tendstoProb`'s proof, factored out so that other files (e.g.
`CvMConsistencyFull.lean`, which proves a.s. divergence unconditionally rather than from an
`hconv`/`popOmegaBarSqD d F` hypothesis) can reuse the measure-continuity argument without
duplicating it. -/
theorem tendstoProb_of_ae_divergence {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Fin d → ℝ)
    (hmeas : ∀ n : ℕ, Measurable (fun ω : Ω => normStat X n ω))
    (hae_div : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => normStat X n ω) atTop atTop) :
    ∀ C : ℝ, Tendsto (fun n : ℕ =>
      P.real {ω : Ω | C ≤ normStat X n ω}) atTop (𝓝 1) := by
  intro C
  let B : ℕ → Set Ω := fun n => {ω : Ω | normStat X n ω < C}
  let A : ℕ → Set Ω := fun N => ⋃ m : ℕ, B (m + N)
  have hBmeas : ∀ n : ℕ, MeasurableSet (B n) := by
    intro n
    unfold B
    exact measurableSet_preimage (hmeas n) measurableSet_Iio
  have hAmeas : ∀ N : ℕ, MeasurableSet (A N) := by
    intro N
    unfold A
    exact MeasurableSet.iUnion (fun m => hBmeas (m + N))
  have hAanti : Antitone A := by
    intro N M hNM
    unfold A
    exact Set.iUnion_subset_iff.2 (by
      intro m
      have hshift : (m + (M - N)) + N = m + M := by omega
      rw [← hshift]
      exact Set.subset_iUnion (fun m' : ℕ => B (m' + N)) (m + (M - N)))
  have hnull : P (⋂ N : ℕ, A N) = 0 := by
    have hmain_ev : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, C ≤ normStat X n ω := by
      filter_upwards [hae_div] with ω hω
      exact tendsto_atTop.1 hω C
    have hcomp : {ω : Ω | ¬ (∀ᶠ n in atTop, C ≤ normStat X n ω)} = ⋂ N : ℕ, A N := by
      ext ω
      constructor
      · intro h
        rw [Set.mem_iInter]
        intro N
        rw [Set.mem_iUnion]
        by_contra hN
        apply h
        refine (Filter.mem_atTop_sets (α := ℕ)
          (s := {n : ℕ | C ≤ normStat X n ω})).mpr ⟨N, ?_⟩
        intro n hn
        by_contra hnlt
        simp at hnlt
        have hsub : n - N + N = n := Nat.sub_add_cancel hn
        exact hN ⟨n - N, by simpa [B, hsub] using hnlt⟩
      · intro h
        rw [Set.mem_iInter] at h
        intro hnev
        rcases (Filter.mem_atTop_sets (α := ℕ)
          (s := {n : ℕ | C ≤ normStat X n ω})).mp hnev with ⟨N, hN⟩
        have hA : ∃ m : ℕ, ω ∈ B (m + N) := by
          simpa [A] using h N
        rcases hA with ⟨m, hm⟩
        exact (not_le.mpr (by simpa [B] using hm)) (hN (m + N) (Nat.le_add_left N m))
    have hae := MeasureTheory.ae_iff.mp hmain_ev
    rwa [hcomp] at hae
  have htail : Tendsto (fun N : ℕ => P (A N)) atTop (𝓝 0) := by
    have hcont := tendsto_measure_iInter_atTop (μ := P) (s := A)
      (fun N => (hAmeas N).nullMeasurableSet) hAanti
      ⟨0, ne_of_lt (measure_lt_top P (A 0))⟩
    simpa [hnull, Function.comp_def] using hcont
  have htailReal : Tendsto (fun N : ℕ => P.real (A N)) atTop (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal (show (0 : ℝ≥0∞) ≠ ∞ by norm_num)).comp htail
    simpa [Measure.real, Function.comp_def] using ht
  have hB_le_A : ∀ n : ℕ, P.real (B n) ≤ P.real (A n) := by
    intro n
    exact measureReal_mono (by
      intro ω hω
      simp [A]
      exact ⟨0, by simpa using hω⟩)
  have hBzeroReal : Tendsto (fun n : ℕ => P.real (B n)) atTop (𝓝 0) := by
    exact squeeze_zero (fun n => measureReal_nonneg (μ := P) (s := B n)) hB_le_A htailReal
  have hmainReal : Tendsto (fun n : ℕ => 1 - P.real (B n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hBzeroReal)
  refine (tendsto_congr' ?_).mpr hmainReal
  filter_upwards with n
  have hset2 : {ω : Ω | C ≤ normStat X n ω} = (B n)ᶜ := by
    ext ω
    simp [B]
  rw [hset2, measureReal_compl (hBmeas n), probReal_univ]

/-- **Consistency in probability** — the manuscript's Proposition 12 in its
    exact form (real-valued probability via `P.real`, matching the project's
    `MixingGC.lean` convention). If `n·ω̄²_d → ∞` a.s. (`hconv` + `hpos`),
    then for every threshold `C` the probability of the event
    `{C ≤ n·ω̄²_d}` tends to 1. Thin wrapper around `tendstoProb_of_ae_divergence`,
    supplying the a.s. divergence via `consistency_ae`. -/
theorem consistency_tendstoProb {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Fin d → ℝ)
    (F : (Fin d → ℝ) → ℝ)
    (hmeas : ∀ n : ℕ, Measurable (fun ω : Ω => normStat X n ω))
    (hconv : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => omegaBarSqD (fun i : Fin n => X (i : ℕ) ω)) atTop
        (𝓝 (popOmegaBarSqD d F)))
    (hpos : 0 < popOmegaBarSqD d F) :
    ∀ C : ℝ, Tendsto (fun n : ℕ =>
      P.real {ω : Ω | C ≤ normStat X n ω}) atTop (𝓝 1) :=
  tendstoProb_of_ae_divergence P X hmeas (consistency_ae P X F hconv hpos)

end SteinGate
