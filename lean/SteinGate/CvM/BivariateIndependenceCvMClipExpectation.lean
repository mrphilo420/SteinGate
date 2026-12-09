/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P12: the expectation-form clip removal via the fourth moment

Paper 12 (`preprints/12_bivariate_independence_cvm`), Tier 2 item 2′ of
[`docs/P12_TIER2_SCOPE.md`](../../../docs/P12_TIER2_SCOPE.md): the *expectation*-form clip
removal left open by `BivariateIndependenceCvMRemainders.lean`.

The population decomposition is `n·p12StatPop = ∫Λ² − (2/√n)∫Λ·X·Y + (1/n)∫X²·Y²` with
`Λ = p12Lift (cvmRawPath n ω)`. The clip at level `M` is a no-op on the good event
`p12Good n (M/3)`, so the expectation-form error is controlled by the second moment of `∫Λ²`
times the probability of the bad event.

## What this closes

* **`cvmRawProcess_second_moment`** — the *sharp* second moment
  `∫ ω, (cvmRawProcess n j ω)² = CvMCov j j` (diagonal terms `E[g²] = CvMCov j j`, off-diagonal
  terms vanish by independence and `cvmInd_mean`).
* **`hasSubgaussianMGF_cvmRawProcess`** — Hoeffding's lemma on the bounded centered
  `cvmInd j − cornerCdf` plus the bridge `cvmProcessRel (lStar d) =ᵐ cvmRawProcess`; parameter
  `4` (from `|cvmIncrement| ≤ 2`), uniform in `n`, `j`.
* **`integral_pow_four_le_of_hasSubgaussianMGF`** — a sub-Gaussian `L⁴` moment bound from the
  MGF at one point: `∫ X⁴ ≤ (48/t⁴)·exp(c t²/2)`. No layer cake, no tail integration.
* **`cvmRawProcess_fourth_moment_le`** — `∫ ω, (cvmRawProcess n j ω)⁴ ≤ 48·e²` (constant
  `48 e² ≈ 354.6`), uniform in `n ≥ 1` and `j`.
* **`measurable_p12Lift_joint`, `stronglyMeasurable_integral_p12Lift_sq/four`** — joint
  measurability of `(ω, j) ↦ Λ_j(ω)` and strong measurability of the two `j`-integrals.
* **`p12Lift_fourth_moment_le`** — `∫ ω, (p12Lift (cvmRawPath n ω) j)⁴ ≤ 3888·e²`
  (`27 · 3 · 48 e²`), via `|a − y·b − x·c|⁴ ≤ 27(a⁴ + b⁴ + c⁴)`.
* **`p12_uniform_second_moment_holds`** — the previously isolated hypothesis
  `p12_uniform_second_moment`, with explicit constant `3888 e²`: Jensen
  `(∫Λ²)² ≤ ∫Λ⁴`, then Fubini and the uniform fourth moment.

## Roadmap

- ✔ `cvmRawProcess_second_moment` (sharp, `= CvMCov j j`)
- ✔ `hasSubgaussianMGF_cvmRawProcess`, `integral_pow_four_le_of_hasSubgaussianMGF`,
  `cvmRawProcess_fourth_moment_le`
- ✔ `measurable_cvmRawProcess_joint`, `measurable_p12Lift_joint`,
  `stronglyMeasurable_integral_p12Lift_sq`, `stronglyMeasurable_integral_p12Lift_four`
- ✔ `p12Lift_fourth_moment_le`, `p12_uniform_second_moment_holds`
- ⏳ `p12_clip_removal_expectation` (Step D)
-/
import Mathlib
import SteinGate.CvM.BivariateIndependenceCvMRemainders
import SteinGate.CvM.CvMRawProcess
import SteinGate.CvM.CvMRawQuadraticIdentity
import SteinGate.CvM.CvMIndicatorJointMeasurable
import SteinGate.CvM.CvMOssianderSubGaussian

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

set_option maxHeartbeats 800000

attribute [local instance] Classical.propDecidable

variable {d : ℕ}

/-! ## Step A1: the sharp second moment of a raw coordinate -/

/-- The centered feature `g = cvmInd j − cornerCdf j.pt` is bounded by `1`. -/
theorem abs_cvmInd_sub_cornerCdf_le_one {d : ℕ} (j : CvMIndex d) (a : Fin d → ℝ) :
    |cvmInd j a - cornerCdf j.1 j.pt| ≤ 1 := by
  have h2 : cornerCdf j.1 j.pt ∈ Set.Icc (0 : ℝ) 1 :=
    cornerCdf_mem_Icc_of_cvmIndex j.1 j
  rcases cvmInd_bdd j a with h | h <;> rw [h] <;> rw [abs_le] <;>
    constructor <;> linarith [h2.1, h2.2]

/-- **The sharp second moment of a raw coordinate**: `E[(cvmRawProcess n j)²] = CvMCov j j`.

Route: expand the square into the double sum `Σ_i Σ_k g(ω i)g(ω k)`. The diagonal terms give
`E[g²] = Var(cvmInd j) = CvMCov j j`; the off-diagonal terms factor as
`E[g(ω i)]·E[g(ω k)] = 0` by `iIndepFun_pi` and `cvmInd_mean`. -/
theorem cvmRawProcess_second_moment {d n : ℕ} (hn : 1 ≤ n) (j : CvMIndex d) :
    ∫ ω, (cvmRawProcess n j ω) ^ 2 ∂(cvmSampleMeasure d n) = CvMCov j j := by
  classical
  set g : (Fin d → ℝ) → ℝ := fun a => cvmInd j a - cornerCdf j.1 j.pt with hgdef
  have hgmeas : Measurable g := (cvmInd_meas j).sub_const _
  have hgbdd : ∀ a, |g a| ≤ 1 := fun a => abs_cvmInd_sub_cornerCdf_le_one j a
  have hgmean : (cvmP d)[g] = 0 := by
    rw [hgdef]
    rw [integral_sub ((cvmInd_memLp j).integrable (by norm_num)) (integrable_const _),
      cvmInd_mean j, integral_const, smul_eq_mul, probReal_univ, one_mul, sub_self]
  have hgvar : (cvmP d)[fun a => (g a) ^ 2] = CvMCov j j := by
    rw [hgdef]
    rw [← cvmInd_mean j, ← variance_eq_integral (cvmInd_meas j).aemeasurable,
      ← covariance_self (cvmInd_meas j).aemeasurable]
    exact cvmInd_cov j j
  -- Integrability of the pair products under the product measure.
  have hint_prod : ∀ i k : Fin n,
      Integrable (fun ω : Fin n → (Fin d → ℝ) => g (ω i) * g (ω k))
        (cvmSampleMeasure d n) := by
    intro i k
    refine Integrable.of_bound
      (((hgmeas.comp (measurable_pi_apply i)).mul
        (hgmeas.comp (measurable_pi_apply k))).aestronglyMeasurable) 1 ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]
    have hi := hgbdd (ω i)
    have hk := hgbdd (ω k)
    nlinarith [abs_nonneg (g (ω i)), abs_nonneg (g (ω k))]
  have hmean_i : ∀ i : Fin n,
      ∫ ω, g (ω i) ∂(cvmSampleMeasure d n) = 0 := by
    intro i
    rw [cvmSampleMeasure,
      integral_comp_eval (μ := fun _ : Fin n => cvmP d) (i := i)
        (f := g) hgmeas.aestronglyMeasurable]
    exact hgmean
  have hdiag : ∀ i : Fin n,
      ∫ ω, g (ω i) * g (ω i) ∂(cvmSampleMeasure d n) = CvMCov j j := by
    intro i
    rw [cvmSampleMeasure,
      integral_comp_eval (μ := fun _ : Fin n => cvmP d) (i := i)
        (f := fun a => g a * g a) ((hgmeas.mul hgmeas).aestronglyMeasurable)]
    simpa [sq] using hgvar
  have hoff : ∀ i k : Fin n, i ≠ k →
      ∫ ω, g (ω i) * g (ω k) ∂(cvmSampleMeasure d n) = 0 := by
    intro i k hik
    have hind : iIndepFun (fun i (ω : Fin n → (Fin d → ℝ)) => g (ω i))
        (cvmSampleMeasure d n) := by
      rw [cvmSampleMeasure]
      exact iIndepFun_pi (μ := fun _ : Fin n => cvmP d) (X := fun _ : Fin n => g)
        (fun _ => hgmeas.aemeasurable)
    have hInd := hind.indepFun hik
    have h1 : AEStronglyMeasurable (fun ω : Fin n → (Fin d → ℝ) => g (ω i))
        (cvmSampleMeasure d n) :=
      (hgmeas.comp (measurable_pi_apply i)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun ω : Fin n → (Fin d → ℝ) => g (ω k))
        (cvmSampleMeasure d n) :=
      (hgmeas.comp (measurable_pi_apply k)).aestronglyMeasurable
    rw [hInd.integral_fun_mul_eq_mul_integral h1 h2, hmean_i i, hmean_i k, mul_zero]
  have hsum : ∫ ω, (∑ i : Fin n, g (ω i)) ^ 2 ∂(cvmSampleMeasure d n)
      = (n : ℝ) * CvMCov j j := by
    have hexp : ∀ ω : Fin n → (Fin d → ℝ), (∑ i : Fin n, g (ω i)) ^ 2
        = ∑ i : Fin n, ∑ k : Fin n, g (ω i) * g (ω k) := by
      intro ω
      rw [sq, Finset.sum_mul_sum]
    simp only [hexp]
    rw [integral_finsetSum Finset.univ
      (fun i _ => integrable_finsetSum Finset.univ (fun k _ => hint_prod i k))]
    have hinner : ∀ i : Fin n,
        ∫ ω, ∑ k : Fin n, g (ω i) * g (ω k) ∂(cvmSampleMeasure d n) = CvMCov j j := by
      intro i
      rw [integral_finsetSum Finset.univ (fun k _ => hint_prod i k)]
      rw [Finset.sum_eq_single i]
      · exact hdiag i
      · intro k _ hk
        exact hoff i k (Ne.symm hk)
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp only [hinner]
    rw [Finset.sum_const]
    simp
  have hpoint : ∀ ω,
      (cvmRawProcess n j ω) ^ 2 = (n : ℝ)⁻¹ * (∑ i : Fin n, g (ω i)) ^ 2 := by
    intro ω
    rw [cvmRawProcess]
    change (((n : ℝ)⁻¹).sqrt * ∑ i : Fin n, g (ω i)) ^ 2
      = (n : ℝ)⁻¹ * (∑ i : Fin n, g (ω i)) ^ 2
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  calc ∫ ω, (cvmRawProcess n j ω) ^ 2 ∂(cvmSampleMeasure d n)
      = ∫ ω, (n : ℝ)⁻¹ * (∑ i : Fin n, g (ω i)) ^ 2 ∂(cvmSampleMeasure d n) := by
        simp only [hpoint]
    _ = (n : ℝ)⁻¹ * ∫ ω, (∑ i : Fin n, g (ω i)) ^ 2 ∂(cvmSampleMeasure d n) :=
        integral_const_mul _ _
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * CvMCov j j) := by rw [hsum]
    _ = CvMCov j j := by
        field_simp

/-! ## Step A2: sub-Gaussianity and the fourth moment of a raw coordinate -/

/-- **`cvmRawProcess n j` is sub-Gaussian with parameter `4`**, uniformly in `n` and `j`.

Route: on the a.e. cube event `cvmProcessRel (lStar d) n j = cvmRawProcess n j`
(`cvmPath_lStar_eq_cvmRawPath_ae`), and `hasSubgaussianMGF_cvmProcessRel` gives parameter
`4` for the former. -/
theorem hasSubgaussianMGF_cvmRawProcess {d : ℕ} {n : ℕ} (hn : 0 < n) (j : CvMIndex d) :
    HasSubgaussianMGF (cvmRawProcess n j) (4 : ℝ≥0) (cvmSampleMeasure d n) := by
  have hae : (fun ω => cvmProcessRel (lStar d) n j ω) =ᵐ[cvmSampleMeasure d n]
      (fun ω => cvmRawProcess n j ω) := by
    filter_upwards [cvmPath_lStar_eq_cvmRawPath_ae (d := d) (n := n)] with ω hω
    exact congrFun hω j
  exact (hasSubgaussianMGF_cvmProcessRel (lStar d) j hn).congr hae

/-- The elementary exponential domination `u⁴ ≤ 24(eᵘ + e⁻ᵘ)`. -/
theorem pow_four_le_exp_add_exp_neg (u : ℝ) :
    u ^ 4 ≤ 24 * (Real.exp u + Real.exp (-u)) := by
  have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num
  by_cases hu : 0 ≤ u
  · have h := Real.pow_div_factorial_le_exp u hu 4
    rw [hfac] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 24)] at h
    nlinarith [Real.exp_pos (-u)]
  · have h := Real.pow_div_factorial_le_exp (-u) (by linarith) 4
    rw [hfac] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 24)] at h
    have heq : u ^ 4 = (-u) ^ 4 := by ring
    rw [heq]
    nlinarith [Real.exp_pos u]

/-- **The `L⁴` moment bound from a sub-Gaussian MGF at one point.**

For every `t > 0`,
`∫ ω, X ω ^ 4 ∂μ ≤ (48 / t⁴) · exp(c t² / 2)`.

Route: the pointwise inequality `x⁴ ≤ (24/t⁴)(e^{tx} + e^{-tx})`, then integrate and use
`h.mgf_le` at `t` and at `-t`. No layer-cake/tail integration is involved. -/
theorem integral_pow_four_le_of_hasSubgaussianMGF
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) {t : ℝ} (ht : 0 < t) :
    ∫ ω, (X ω) ^ 4 ∂μ ≤ 48 / t ^ 4 * Real.exp ((c : ℝ) * t ^ 2 / 2) := by
  have ht4 : (0 : ℝ) < t ^ 4 := by positivity
  have h4 : Integrable (fun ω => (X ω) ^ 4) μ := by
    have h' := (h.memLp (4 : ℝ≥0)).integrable_norm_pow (p := 4) (by norm_num)
    refine h'.congr (ae_of_all _ (fun ω => ?_))
    show |X ω| ^ 4 = X ω ^ 4
    rw [show |X ω| ^ 4 = ((|X ω|) ^ 2) ^ 2 by ring, sq_abs,
      show (X ω ^ 2) ^ 2 = X ω ^ 4 by ring]
  have hexp_pos : Integrable (fun ω => Real.exp (t * X ω)) μ := h.integrable_exp_mul t
  have hexp_neg : Integrable (fun ω => Real.exp (-t * X ω)) μ := h.integrable_exp_mul (-t)
  have hbound : ∀ ω, (X ω) ^ 4
      ≤ 24 / t ^ 4 * (Real.exp (t * X ω) + Real.exp (-t * X ω)) := by
    intro ω
    have h1 := pow_four_le_exp_add_exp_neg (t * X ω)
    have hx : (X ω) ^ 4 = (t * X ω) ^ 4 / t ^ 4 := by
      rw [mul_pow]; field_simp
    have hexp : Real.exp (-(t * X ω)) = Real.exp (-t * X ω) := by ring_nf
    rw [hx]
    calc (t * X ω) ^ 4 / t ^ 4
        ≤ 24 * (Real.exp (t * X ω) + Real.exp (-(t * X ω))) / t ^ 4 := by gcongr
      _ = 24 / t ^ 4 * (Real.exp (t * X ω) + Real.exp (-t * X ω)) := by
        rw [hexp]; field_simp
  calc ∫ ω, (X ω) ^ 4 ∂μ
      ≤ ∫ ω, 24 / t ^ 4 * (Real.exp (t * X ω) + Real.exp (-t * X ω)) ∂μ :=
        integral_mono h4 ((hexp_pos.add hexp_neg).const_mul _) hbound
    _ = 24 / t ^ 4 * (mgf X μ t + mgf X μ (-t)) := by
        rw [integral_const_mul, integral_add hexp_pos hexp_neg]
        rfl
    _ ≤ 24 / t ^ 4 * (Real.exp ((c : ℝ) * t ^ 2 / 2)
          + Real.exp ((c : ℝ) * (-t) ^ 2 / 2)) := by
        gcongr
        · exact h.mgf_le t
        · exact h.mgf_le (-t)
    _ = 48 / t ^ 4 * Real.exp ((c : ℝ) * t ^ 2 / 2) := by
        rw [neg_sq]; ring

/-- **Uniform fourth moment of a raw coordinate**: `∫ (cvmRawProcess n j)⁴ ≤ 48 e²`. -/
theorem cvmRawProcess_fourth_moment_le {d : ℕ} {n : ℕ} (hn : 0 < n) (j : CvMIndex d) :
    ∫ ω, (cvmRawProcess n j ω) ^ 4 ∂(cvmSampleMeasure d n) ≤ 48 * Real.exp 2 := by
  have h := integral_pow_four_le_of_hasSubgaussianMGF (c := 4)
    (hasSubgaussianMGF_cvmRawProcess hn j) (t := 1) one_pos
  norm_num at h
  exact h

/-! ## Joint measurability of the raw process and the lift -/

/-- `cvmRawProcess n k` is measurable in `ω` for fixed `k`. -/
theorem measurable_cvmRawProcess_omega {d n : ℕ} (k : CvMIndex d) :
    Measurable (fun ω : Fin n → (Fin d → ℝ) => cvmRawProcess n k ω) := by
  unfold cvmRawProcess
  refine measurable_const.mul (Finset.measurable_sum Finset.univ
    (f := fun i (ω : Fin n → Fin d → ℝ) => cvmInd k (ω i) - cornerCdf k.1 k.pt)
    fun i _ => ?_)
  exact ((cvmInd_meas k).comp (measurable_pi_apply i)).sub_const _

/-- **Joint measurability of `(ω, k) ↦ cvmRawProcess n k ω`.** -/
theorem measurable_cvmRawProcess_joint {d n : ℕ} :
    Measurable (fun q : (Fin n → Fin d → ℝ) × CvMIndex d => cvmRawProcess n q.2 q.1) := by
  unfold cvmRawProcess
  refine measurable_const.mul (Finset.measurable_sum Finset.univ
    (f := fun i (q : (Fin n → Fin d → ℝ) × CvMIndex d) =>
      cvmInd q.2 (q.1 i) - cornerCdf q.2.1 q.2.pt)
    fun i _ => ?_)
  have hmap : Measurable (fun q : (Fin n → Fin d → ℝ) × CvMIndex d => (q.1 i, q.2)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  exact (measurable_cvmInd_joint.comp hmap).sub
    (measurable_cornerCdf_apply.comp measurable_snd)

/-- The corner-explicit unfolding of the lift, using `quadrantIndex_eta`. -/
theorem p12Lift_unfold_corner {n : ℕ} (ω : Fin n → Fin 2 → ℝ) (j : CvMIndex 2) :
    p12Lift (cvmRawPath n ω) j
      = cvmRawProcess n (c0 2, j.2) ω
        - ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)
            * cvmRawProcess n (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩) ω
        - ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
            * cvmRawProcess n (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩) ω := by
  rw [p12Lift_unfold]
  simp only [cvmRawPath, p12MargX, p12MargY, quadrantIndex_eta]

/-- Measurability of `quadrantIndex · y` in the first coordinate. -/
theorem measurable_quadrantIndex_fst (y : Set.Icc (0 : ℝ) 1) :
    Measurable (fun x : Set.Icc (0 : ℝ) 1 => quadrantIndex x y) := by
  unfold quadrantIndex
  refine Measurable.prod measurable_const (Measurable.of_eval (fun k => ?_))
  fin_cases k
  · exact measurable_id
  · exact measurable_const

/-- Measurability of `quadrantIndex x ·` in the second coordinate. -/
theorem measurable_quadrantIndex_snd (x : Set.Icc (0 : ℝ) 1) :
    Measurable (fun y : Set.Icc (0 : ℝ) 1 => quadrantIndex x y) := by
  unfold quadrantIndex
  refine Measurable.prod measurable_const (Measurable.of_eval (fun k => ?_))
  fin_cases k
  · exact measurable_const
  · exact measurable_id

/-- Measurability of `p ↦ ((p.2.2 k : Icc) : ℝ)`. -/
theorem measurable_cvmPoint_coe (n : ℕ) (k : Fin 2) :
    Measurable (fun p : (Fin n → Fin 2 → ℝ) × CvMIndex 2 =>
      ((p.2.2 k : Set.Icc (0 : ℝ) 1) : ℝ)) :=
  measurable_subtype_coe.comp ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))

private lemma measurable_comp_pair {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {F : β → γ → δ} (hF : Measurable (fun p : β × γ => F p.1 p.2))
    {g1 : α → β} {g2 : α → γ} (hg1 : Measurable g1) (hg2 : Measurable g2) :
    Measurable (fun a => F (g1 a) (g2 a)) :=
  hF.comp (hg1.prodMk hg2)

/-- Measurability of `p ↦ cvmRawProcess n (c0 2, p.2.2) p.1`. -/
theorem measurable_cvmRawProcess_c0 {n : ℕ} :
    Measurable (fun p : (Fin n → Fin 2 → ℝ) × CvMIndex 2 =>
      cvmRawProcess n (c0 2, p.2.2) p.1) :=
  measurable_comp_pair (F := fun (ω : Fin n → Fin 2 → ℝ) (k : CvMIndex 2) => cvmRawProcess n k ω)
    measurable_cvmRawProcess_joint measurable_fst
    ((measurable_const (a := c0 2)).prodMk (measurable_snd.comp measurable_snd))

/-- Measurability of `p ↦ cvmRawProcess n (quadrantIndex (p.2.2 0) y) p.1`. -/
theorem measurable_cvmRawProcess_quadrantX {n : ℕ} (y : Set.Icc (0 : ℝ) 1) :
    Measurable (fun p : (Fin n → Fin 2 → ℝ) × CvMIndex 2 =>
      cvmRawProcess n (quadrantIndex (p.2.2 0) y) p.1) :=
  measurable_comp_pair (F := fun (ω : Fin n → Fin 2 → ℝ) (k : CvMIndex 2) => cvmRawProcess n k ω)
    measurable_cvmRawProcess_joint measurable_fst
    ((measurable_quadrantIndex_fst y).comp
      ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)))

/-- Measurability of `p ↦ cvmRawProcess n (quadrantIndex x (p.2.2 1)) p.1`. -/
theorem measurable_cvmRawProcess_quadrantY {n : ℕ} (x : Set.Icc (0 : ℝ) 1) :
    Measurable (fun p : (Fin n → Fin 2 → ℝ) × CvMIndex 2 =>
      cvmRawProcess n (quadrantIndex x (p.2.2 1)) p.1) :=
  measurable_comp_pair (F := fun (ω : Fin n → Fin 2 → ℝ) (k : CvMIndex 2) => cvmRawProcess n k ω)
    measurable_cvmRawProcess_joint measurable_fst
    ((measurable_quadrantIndex_snd x).comp
      ((measurable_pi_apply 1).comp (measurable_snd.comp measurable_snd)))

/-- Measurability of the `X`-marginal index map with the proof component from `j`. -/
theorem measurable_quadrantIndex_fst_pt {n : ℕ} :
    Measurable (fun p : (Fin n → Fin 2 → ℝ) × CvMIndex 2 =>
      quadrantIndex (⟨p.2.pt 0, (p.2.2 0).2⟩ : Set.Icc (0 : ℝ) 1) ⟨1, by norm_num⟩) := by
  have hpt0 : Measurable (fun p : (Fin n → Fin 2 → ℝ) × CvMIndex 2 => p.2.pt 0) :=
    measurable_subtype_coe.comp ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd))
  have hidx0 : Measurable (fun p : (Fin n → Fin 2 → ℝ) × CvMIndex 2 =>
      (⟨p.2.pt 0, (p.2.2 0).2⟩ : Set.Icc (0 : ℝ) 1)) :=
    Measurable.subtype_mk hpt0
  exact (measurable_quadrantIndex_fst ⟨1, by norm_num⟩).comp hidx0

/-- Measurability of the `Y`-marginal index map with the proof component from `j`. -/
theorem measurable_quadrantIndex_snd_pt {n : ℕ} :
    Measurable (fun p : (Fin n → Fin 2 → ℝ) × CvMIndex 2 =>
      quadrantIndex ⟨1, by norm_num⟩ (⟨p.2.pt 1, (p.2.2 1).2⟩ : Set.Icc (0 : ℝ) 1)) := by
  have hpt1 : Measurable (fun p : (Fin n → Fin 2 → ℝ) × CvMIndex 2 => p.2.pt 1) :=
    measurable_subtype_coe.comp ((measurable_pi_apply 1).comp (measurable_snd.comp measurable_snd))
  have hidx1 : Measurable (fun p : (Fin n → Fin 2 → ℝ) × CvMIndex 2 =>
      (⟨p.2.pt 1, (p.2.2 1).2⟩ : Set.Icc (0 : ℝ) 1)) :=
    Measurable.subtype_mk hpt1
  exact (measurable_quadrantIndex_snd ⟨1, by norm_num⟩).comp hidx1

/-- Measurability of `p ↦ cvmRawProcess n (quadrantIndex ⟨p.2.pt 0, _⟩ 1) p.1`. -/
theorem measurable_cvmRawProcess_quadrantXpt {n : ℕ} :
    Measurable (fun p : (Fin n → Fin 2 → ℝ) × CvMIndex 2 =>
      cvmRawProcess n
        (quadrantIndex (⟨p.2.pt 0, (p.2.2 0).2⟩ : Set.Icc (0 : ℝ) 1) ⟨1, by norm_num⟩) p.1) :=
  measurable_comp_pair (F := fun (ω : Fin n → Fin 2 → ℝ) (k : CvMIndex 2) => cvmRawProcess n k ω)
    measurable_cvmRawProcess_joint measurable_fst (measurable_quadrantIndex_fst_pt (n := n))

/-- Measurability of `p ↦ cvmRawProcess n (quadrantIndex 1 ⟨p.2.pt 1, _⟩) p.1`. -/
theorem measurable_cvmRawProcess_quadrantYpt {n : ℕ} :
    Measurable (fun p : (Fin n → Fin 2 → ℝ) × CvMIndex 2 =>
      cvmRawProcess n
        (quadrantIndex ⟨1, by norm_num⟩ (⟨p.2.pt 1, (p.2.2 1).2⟩ : Set.Icc (0 : ℝ) 1)) p.1) :=
  measurable_comp_pair (F := fun (ω : Fin n → Fin 2 → ℝ) (k : CvMIndex 2) => cvmRawProcess n k ω)
    measurable_cvmRawProcess_joint measurable_fst (measurable_quadrantIndex_snd_pt (n := n))

/-- **Joint measurability of `(ω, j) ↦ p12Lift (cvmRawPath n ω) j`.** -/
theorem measurable_p12Lift_joint {n : ℕ} :
    Measurable (fun p : (Fin n → Fin 2 → ℝ) × CvMIndex 2 =>
      p12Lift (cvmRawPath n p.1) p.2) := by
  have hfun : (fun p : (Fin n → Fin 2 → ℝ) × CvMIndex 2 =>
        p12Lift (cvmRawPath n p.1) p.2)
      = fun p => cvmRawProcess n (c0 2, p.2.2) p.1
          - ((p.2.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)
              * cvmRawProcess n
                  (quadrantIndex (⟨p.2.pt 0, (p.2.2 0).2⟩ : Set.Icc (0 : ℝ) 1)
                    ⟨1, by norm_num⟩) p.1
          - ((p.2.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
              * cvmRawProcess n
                  (quadrantIndex ⟨1, by norm_num⟩
                    (⟨p.2.pt 1, (p.2.2 1).2⟩ : Set.Icc (0 : ℝ) 1)) p.1 := by
    funext p
    exact p12Lift_unfold_corner p.1 p.2
  rw [hfun]
  exact ((measurable_cvmRawProcess_c0 (n := n)).sub
    ((measurable_cvmPoint_coe n 1).mul (measurable_cvmRawProcess_quadrantXpt (n := n)))).sub
    ((measurable_cvmPoint_coe n 0).mul (measurable_cvmRawProcess_quadrantYpt (n := n)))

/-- Measurability in `ω` of `p12Lift (cvmRawPath n ω) j` for fixed `j`. -/
theorem measurable_p12Lift_omega {n : ℕ} (j : CvMIndex 2) :
    Measurable (fun ω : Fin n → Fin 2 → ℝ => p12Lift (cvmRawPath n ω) j) := by
  have hfun : (fun ω : Fin n → Fin 2 → ℝ => p12Lift (cvmRawPath n ω) j)
      = fun ω => cvmRawProcess n (c0 2, j.2) ω
          - ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)
              * cvmRawProcess n (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩) ω
          - ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)
              * cvmRawProcess n (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩) ω := by
    funext ω
    exact p12Lift_unfold_corner ω j
  rw [hfun]
  exact ((measurable_cvmRawProcess_omega (c0 2, j.2)).sub
    (measurable_const.mul
      (measurable_cvmRawProcess_omega
        (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩)))).sub
    (measurable_const.mul
      (measurable_cvmRawProcess_omega
        (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩)))

/-- **Strong measurability of `ω ↦ ∫ j, Λ_j(ω)²`.** -/
theorem stronglyMeasurable_integral_p12Lift_sq {n : ℕ} :
    StronglyMeasurable (fun ω : Fin n → Fin 2 → ℝ =>
      ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)) := by
  have hjoint : StronglyMeasurable (fun p : CvMIndex 2 × (Fin n → Fin 2 → ℝ) =>
      (p12Lift (cvmRawPath n p.2) p.1) ^ 2) :=
    ((measurable_p12Lift_joint.comp measurable_swap).pow_const 2).stronglyMeasurable
  exact hjoint.integral_prod_left

/-- **Strong measurability of `ω ↦ ∫ j, Λ_j(ω)⁴`.** -/
theorem stronglyMeasurable_integral_p12Lift_four {n : ℕ} :
    StronglyMeasurable (fun ω : Fin n → Fin 2 → ℝ =>
      ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 4 ∂(cvmIndexMeasure 2)) := by
  have hjoint : StronglyMeasurable (fun p : CvMIndex 2 × (Fin n → Fin 2 → ℝ) =>
      (p12Lift (cvmRawPath n p.2) p.1) ^ 4) :=
    ((measurable_p12Lift_joint.comp measurable_swap).pow_const 4).stronglyMeasurable
  exact hjoint.integral_prod_left

/-- **Strong measurability of `j ↦ ∫ ω, Λ_j(ω)⁴`** (the transposed order). -/
theorem stronglyMeasurable_integral_p12Lift_four' {n : ℕ} :
    StronglyMeasurable (fun j : CvMIndex 2 =>
      ∫ ω : Fin n → Fin 2 → ℝ, (p12Lift (cvmRawPath n ω) j) ^ 4
        ∂(cvmSampleMeasure 2 n)) := by
  have hjoint : StronglyMeasurable (fun p : (Fin n → Fin 2 → ℝ) × CvMIndex 2 =>
      (p12Lift (cvmRawPath n p.1) p.2) ^ 4) :=
    (measurable_p12Lift_joint.pow_const 4).stronglyMeasurable
  exact hjoint.integral_prod_left

/-! ## Step B: the fourth moment of the lift -/

/-- The three-term fourth-power inequality `(u+v+w)⁴ ≤ 27(u⁴+v⁴+w⁴)` for nonnegative reals. -/
theorem add_three_pow_four_le (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (u + v + w) ^ 4 ≤ 27 * (u ^ 4 + v ^ 4 + w ^ 4) := by
  have h3 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    intro a b c _ _ _
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h1 := h3 u v w hu hv hw
  have h2 := h3 (u ^ 2) (v ^ 2) (w ^ 2) (sq_nonneg u) (sq_nonneg v) (sq_nonneg w)
  calc (u + v + w) ^ 4 = ((u + v + w) ^ 2) ^ 2 := by ring
    _ ≤ (3 * (u ^ 2 + v ^ 2 + w ^ 2)) ^ 2 := by gcongr
    _ = 9 * (u ^ 2 + v ^ 2 + w ^ 2) ^ 2 := by ring
    _ ≤ 9 * (3 * (u ^ 4 + v ^ 4 + w ^ 4)) := by
        have h2' : (u ^ 2 + v ^ 2 + w ^ 2) ^ 2 ≤ 3 * (u ^ 4 + v ^ 4 + w ^ 4) := by
          calc (u ^ 2 + v ^ 2 + w ^ 2) ^ 2
              ≤ 3 * ((u ^ 2) ^ 2 + (v ^ 2) ^ 2 + (w ^ 2) ^ 2) := h2
            _ = 3 * (u ^ 4 + v ^ 4 + w ^ 4) := by ring
        gcongr
    _ = 27 * (u ^ 4 + v ^ 4 + w ^ 4) := by ring

/-- Integrability of a raw coordinate's fourth power (bounded by `(2√n)⁴`). -/
theorem integrable_cvmRawProcess_four {d n : ℕ} (k : CvMIndex d) :
    Integrable (fun ω : Fin n → Fin d → ℝ => (cvmRawProcess n k ω) ^ 4)
      (cvmSampleMeasure d n) := by
  refine Integrable.of_bound
    ((measurable_cvmRawProcess_omega k).pow_const 4).aestronglyMeasurable
    ((2 * Real.sqrt (n : ℝ)) ^ 4) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_cvmRawProcess_le k ω) 4

/-- **Uniform fourth moment of the lift**: `∫ (p12Lift (cvmRawPath n ω) j)⁴ ≤ 3888 e²`.

Route: `p12Lift_unfold` gives `Λ = a − y·b − x·c` with `x,y ∈ [0,1]`, hence
`|Λ|⁴ ≤ (|a|+|b|+|c|)⁴ ≤ 27(a⁴+b⁴+c⁴)`; each of `a,b,c` is a raw coordinate, bounded by
`48 e²` in `L⁴`. -/
theorem p12Lift_fourth_moment_le {n : ℕ} (hn : 0 < n) (j : CvMIndex 2) :
    ∫ ω, (p12Lift (cvmRawPath n ω) j) ^ 4 ∂(cvmSampleMeasure 2 n)
      ≤ 3888 * Real.exp 2 := by
  set a : (Fin n → Fin 2 → ℝ) → ℝ :=
    fun ω => cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1)) with hadef
  set b : (Fin n → Fin 2 → ℝ) → ℝ := fun ω => p12MargX n ω j with hbdef
  set c : (Fin n → Fin 2 → ℝ) → ℝ := fun ω => p12MargY n ω j with hcdef
  have hpoint : ∀ ω, (p12Lift (cvmRawPath n ω) j) ^ 4
      ≤ 27 * (a ω ^ 4 + b ω ^ 4 + c ω ^ 4) := by
    intro ω
    rw [p12Lift_unfold]
    have hx0 : 0 ≤ ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) := (j.2 0).2.1
    have hx1 : ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ≤ 1 := (j.2 0).2.2
    have hy0 : 0 ≤ ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) := (j.2 1).2.1
    have hy1 : ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) ≤ 1 := (j.2 1).2.2
    have hYB : |((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j| ≤ |b ω| := by
      rw [abs_mul, abs_of_nonneg hy0]
      exact mul_le_of_le_one_left (abs_nonneg _) hy1
    have hXC : |((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargY n ω j| ≤ |c ω| := by
      rw [abs_mul, abs_of_nonneg hx0]
      exact mul_le_of_le_one_left (abs_nonneg _) hx1
    have htri : |cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1))
          - ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j
          - ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargY n ω j|
        ≤ |a ω| + |b ω| + |c ω| := by
      calc |cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1))
            - ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j
            - ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargY n ω j|
          ≤ |cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1))
              - ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j|
            + |((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargY n ω j| := abs_sub _ _
        _ ≤ (|a ω| + |b ω|) + |c ω| := by
            have h1 : |cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1))
                - ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j|
                ≤ |a ω| + |b ω| := by
              calc |cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1))
                    - ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j|
                  ≤ |cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1))|
                    + |((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j| := abs_sub _ _
                _ ≤ |a ω| + |b ω| := add_le_add (le_refl _) hYB
            exact add_le_add h1 hXC
        _ = |a ω| + |b ω| + |c ω| := by ring
    have h4 := add_three_pow_four_le (|a ω|) (|b ω|) (|c ω|)
      (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    have hpow : (cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1))
          - ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j
          - ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargY n ω j) ^ 4
        = |cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1))
          - ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j
          - ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargY n ω j| ^ 4 := by
      rw [← abs_pow]
      exact (abs_of_nonneg (by positivity : (0 : ℝ) ≤
        (cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1))
          - ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j
          - ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargY n ω j) ^ 4)).symm
    calc (cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1))
          - ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j
          - ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargY n ω j) ^ 4
        = |cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1))
            - ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j
            - ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargY n ω j| ^ 4 := hpow
      _ ≤ (|a ω| + |b ω| + |c ω|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) htri 4
      _ ≤ 27 * ((|a ω|) ^ 4 + (|b ω|) ^ 4 + (|c ω|) ^ 4) := h4
      _ = 27 * (a ω ^ 4 + b ω ^ 4 + c ω ^ 4) := by
        rw [show (|a ω|) ^ 4 = a ω ^ 4 by
              rw [show (|a ω|) ^ 4 = ((|a ω|) ^ 2) ^ 2 by ring, sq_abs,
                show (a ω ^ 2) ^ 2 = a ω ^ 4 by ring],
            show (|b ω|) ^ 4 = b ω ^ 4 by
              rw [show (|b ω|) ^ 4 = ((|b ω|) ^ 2) ^ 2 by ring, sq_abs,
                show (b ω ^ 2) ^ 2 = b ω ^ 4 by ring],
            show (|c ω|) ^ 4 = c ω ^ 4 by
              rw [show (|c ω|) ^ 4 = ((|c ω|) ^ 2) ^ 2 by ring, sq_abs,
                show (c ω ^ 2) ^ 2 = c ω ^ 4 by ring]]
  have ha_int : Integrable (fun ω => a ω ^ 4) (cvmSampleMeasure 2 n) := by
    simpa [a, cvmRawPath] using integrable_cvmRawProcess_four
      (d := 2) (n := n) (quadrantIndex (j.2 0) (j.2 1))
  have hb_int : Integrable (fun ω => b ω ^ 4) (cvmSampleMeasure 2 n) := by
    simpa [b, p12MargX] using integrable_cvmRawProcess_four
      (d := 2) (n := n) (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩)
  have hc_int : Integrable (fun ω => c ω ^ 4) (cvmSampleMeasure 2 n) := by
    simpa [c, p12MargY] using integrable_cvmRawProcess_four
      (d := 2) (n := n) (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩)
  have hint : Integrable (fun ω => 27 * (a ω ^ 4 + b ω ^ 4 + c ω ^ 4))
      (cvmSampleMeasure 2 n) := ((ha_int.add hb_int).add hc_int).const_mul 27
  have hleft : Integrable (fun ω => (p12Lift (cvmRawPath n ω) j) ^ 4)
      (cvmSampleMeasure 2 n) := by
    refine Integrable.of_bound
      ((measurable_p12Lift_omega (n := n) j).pow_const 4).aestronglyMeasurable
      ((6 * Real.sqrt (n : ℝ)) ^ 4) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_p12Lift_le (n := n) ω j) 4
  calc ∫ ω, (p12Lift (cvmRawPath n ω) j) ^ 4 ∂(cvmSampleMeasure 2 n)
      ≤ ∫ ω, 27 * (a ω ^ 4 + b ω ^ 4 + c ω ^ 4) ∂(cvmSampleMeasure 2 n) :=
        integral_mono hleft hint hpoint
    _ = 27 * (∫ ω, a ω ^ 4 ∂(cvmSampleMeasure 2 n)
          + ∫ ω, b ω ^ 4 ∂(cvmSampleMeasure 2 n)
          + ∫ ω, c ω ^ 4 ∂(cvmSampleMeasure 2 n)) := by
        rw [integral_const_mul]
        have h1 : ∫ ω, a ω ^ 4 + b ω ^ 4 + c ω ^ 4 ∂(cvmSampleMeasure 2 n)
            = ∫ ω, a ω ^ 4 + b ω ^ 4 ∂(cvmSampleMeasure 2 n)
              + ∫ ω, c ω ^ 4 ∂(cvmSampleMeasure 2 n) :=
          integral_add (f := fun ω => a ω ^ 4 + b ω ^ 4) (g := fun ω => c ω ^ 4)
            (ha_int.add hb_int) hc_int
        have h2 : ∫ ω, a ω ^ 4 + b ω ^ 4 ∂(cvmSampleMeasure 2 n)
            = ∫ ω, a ω ^ 4 ∂(cvmSampleMeasure 2 n)
              + ∫ ω, b ω ^ 4 ∂(cvmSampleMeasure 2 n) :=
          integral_add (f := fun ω => a ω ^ 4) (g := fun ω => b ω ^ 4) ha_int hb_int
        rw [h1, h2]
    _ ≤ 27 * (48 * Real.exp 2 + 48 * Real.exp 2 + 48 * Real.exp 2) := by
        gcongr
        · have h := cvmRawProcess_fourth_moment_le (d := 2) hn
            (quadrantIndex (j.2 0) (j.2 1))
          simpa [a, cvmRawPath] using h
        · have h := cvmRawProcess_fourth_moment_le (d := 2) hn
            (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩)
          simpa [b, p12MargX] using h
        · have h := cvmRawProcess_fourth_moment_le (d := 2) hn
            (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩)
          simpa [c, p12MargY] using h
    _ = 3888 * Real.exp 2 := by ring

/-! ## Step C: the uniform second moment -/

/-- `j ↦ Λ_j(ω)⁴` is integrable for every fixed `ω` (bounded by `(6√n)⁴`). -/
theorem integrable_p12Lift_four_fixed {n : ℕ} (ω : Fin n → Fin 2 → ℝ) :
    Integrable (fun j : CvMIndex 2 => (p12Lift (cvmRawPath n ω) j) ^ 4)
      (cvmIndexMeasure 2) := by
  refine Integrable.of_bound
    ((measurable_p12Lift (n := n) ω).pow_const 4).aestronglyMeasurable
    ((6 * Real.sqrt (n : ℝ)) ^ 4) ?_
  filter_upwards with j
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_p12Lift_le (n := n) ω j) 4

/-- `ω ↦ Λ_j(ω)⁴` is integrable for every fixed `j` (bounded by `(6√n)⁴`). -/
theorem integrable_p12Lift_four_omega {n : ℕ} (j : CvMIndex 2) :
    Integrable (fun ω : Fin n → Fin 2 → ℝ => (p12Lift (cvmRawPath n ω) j) ^ 4)
      (cvmSampleMeasure 2 n) := by
  refine Integrable.of_bound
    ((measurable_p12Lift_omega (n := n) j).pow_const 4).aestronglyMeasurable
    ((6 * Real.sqrt (n : ℝ)) ^ 4) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_p12Lift_le (n := n) ω j) 4

/-- **The previously isolated uniform second moment**, with explicit constant `3888 e²`.

Route: on a probability measure `(∫ Λ²)² ≤ ∫ Λ⁴` (Jensen / `variance_nonneg`); integrate over
`ω`, swap the two integrals by Fubini, and use the uniform fourth moment of the lift. -/
theorem p12_uniform_second_moment_holds : p12_uniform_second_moment := by
  refine ⟨3888 * Real.exp 2, by positivity, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have hzero : ∀ ω : Fin 0 → Fin 2 → ℝ,
        (∫ j, (p12Lift (cvmRawPath 0 ω) j) ^ 2 ∂(cvmIndexMeasure 2)) = 0 := by
      intro ω
      have hpath : p12Lift (cvmRawPath 0 ω) = fun _ => 0 := by
        funext j
        simp [p12Lift, p12PathDiscrepancy, cvmRawPath, cvmRawProcess]
      rw [hpath]
      simp
    simp only [hzero]
    simp
    exact (Real.exp_pos 2).le
  · have hn1 : 1 ≤ n := hnpos
    -- Pointwise Jensen on the probability measure `cvmIndexMeasure 2`.
    have hJ : ∀ ω, (∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)) ^ 2
        ≤ ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 4 ∂(cvmIndexMeasure 2) := by
      intro ω
      have hmem : MemLp (fun j : CvMIndex 2 => (p12Lift (cvmRawPath n ω) j) ^ 2) 2
          (cvmIndexMeasure 2) := by
        refine MemLp.of_bound
          ((measurable_p12Lift (n := n) ω).pow_const 2).aestronglyMeasurable
          ((6 * Real.sqrt (n : ℝ)) ^ 2) ?_
        filter_upwards with j
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        calc (p12Lift (cvmRawPath n ω) j) ^ 2
            = |p12Lift (cvmRawPath n ω) j| ^ 2 := by rw [sq_abs]
          _ ≤ (6 * Real.sqrt (n : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (abs_p12Lift_le (n := n) ω j) 2
      have hvar := variance_nonneg
        (fun j : CvMIndex 2 => (p12Lift (cvmRawPath n ω) j) ^ 2) (cvmIndexMeasure 2)
      rw [variance_eq_sub hmem] at hvar
      simp only [Pi.pow_apply] at hvar
      have heq : (fun j : CvMIndex 2 => ((p12Lift (cvmRawPath n ω) j) ^ 2) ^ 2)
          = fun j => (p12Lift (cvmRawPath n ω) j) ^ 4 := by
        funext j
        ring
      rw [heq] at hvar
      linarith
    have hleft : Integrable (fun ω =>
        (∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)) ^ 2)
        (cvmSampleMeasure 2 n) := by
      refine Integrable.of_bound
        ((stronglyMeasurable_integral_p12Lift_sq (n := n)).pow 2).aestronglyMeasurable
        ((36 * (n : ℝ)) ^ 2) ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := p12Lift_sq_integral_le n ω
      have hnonneg : (0 : ℝ) ≤ ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2) :=
        integral_nonneg (fun j => by positivity)
      have h' : (∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)) ^ 2
          = |∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)| ^ 2 := by
        rw [sq_abs]
      rw [h', abs_of_nonneg hnonneg]
      exact pow_le_pow_left₀ hnonneg h 2
    have hright : Integrable (fun ω =>
        ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 4 ∂(cvmIndexMeasure 2))
        (cvmSampleMeasure 2 n) := by
      refine Integrable.of_bound
        (stronglyMeasurable_integral_p12Lift_four (n := n)).aestronglyMeasurable
        ((6 * Real.sqrt (n : ℝ)) ^ 4) ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤
        ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 4 ∂(cvmIndexMeasure 2))]
      calc ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 4 ∂(cvmIndexMeasure 2)
          ≤ ∫ _j : CvMIndex 2, (6 * Real.sqrt (n : ℝ)) ^ 4 ∂(cvmIndexMeasure 2) := by
            apply integral_mono
            · exact integrable_p12Lift_four_fixed ω
            · exact integrable_const _
            · intro j
              change (p12Lift (cvmRawPath n ω) j) ^ 4 ≤ (6 * Real.sqrt (n : ℝ)) ^ 4
              have h4 := pow_le_pow_left₀ (abs_nonneg (p12Lift (cvmRawPath n ω) j))
                (abs_p12Lift_le (n := n) ω j) 4
              rw [show (p12Lift (cvmRawPath n ω) j) ^ 4
                    = |p12Lift (cvmRawPath n ω) j| ^ 4 by
                  rw [← abs_pow]
                  exact (abs_of_nonneg (by positivity : (0 : ℝ) ≤
                    (p12Lift (cvmRawPath n ω) j) ^ 4)).symm]
              exact h4
        _ = (6 * Real.sqrt (n : ℝ)) ^ 4 := by
            rw [integral_const]
            simp
    -- Joint integrability for Fubini.
    have hjoint : Integrable (Function.uncurry (fun (ω : Fin n → Fin 2 → ℝ) (j : CvMIndex 2) =>
        (p12Lift (cvmRawPath n ω) j) ^ 4)) ((cvmSampleMeasure 2 n).prod (cvmIndexMeasure 2)) := by
      refine Integrable.of_bound ?_ ((6 * Real.sqrt (n : ℝ)) ^ 4) ?_
      · exact (measurable_p12Lift_joint.pow_const 4).aestronglyMeasurable
      · filter_upwards with p
        change ‖(p12Lift (cvmRawPath n p.1) p.2) ^ 4‖ ≤ (6 * Real.sqrt (n : ℝ)) ^ 4
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_p12Lift_le (n := n) p.1 p.2) 4
    have hj_int : Integrable (fun j : CvMIndex 2 =>
        ∫ ω, (p12Lift (cvmRawPath n ω) j) ^ 4 ∂(cvmSampleMeasure 2 n))
        (cvmIndexMeasure 2) := by
      refine Integrable.of_bound
        (stronglyMeasurable_integral_p12Lift_four' (n := n)).aestronglyMeasurable
        ((6 * Real.sqrt (n : ℝ)) ^ 4) ?_
      filter_upwards with j
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤
        ∫ ω, (p12Lift (cvmRawPath n ω) j) ^ 4 ∂(cvmSampleMeasure 2 n))]
      calc ∫ ω, (p12Lift (cvmRawPath n ω) j) ^ 4 ∂(cvmSampleMeasure 2 n)
          ≤ ∫ _ω : Fin n → Fin 2 → ℝ, (6 * Real.sqrt (n : ℝ)) ^ 4 ∂(cvmSampleMeasure 2 n) := by
            apply integral_mono
            · exact integrable_p12Lift_four_omega j
            · exact integrable_const _
            · intro ω
              change (p12Lift (cvmRawPath n ω) j) ^ 4 ≤ (6 * Real.sqrt (n : ℝ)) ^ 4
              have h4 := pow_le_pow_left₀ (abs_nonneg (p12Lift (cvmRawPath n ω) j))
                (abs_p12Lift_le (n := n) ω j) 4
              rw [show (p12Lift (cvmRawPath n ω) j) ^ 4
                    = |p12Lift (cvmRawPath n ω) j| ^ 4 by
                  rw [← abs_pow]
                  exact (abs_of_nonneg (by positivity : (0 : ℝ) ≤
                    (p12Lift (cvmRawPath n ω) j) ^ 4)).symm]
              exact h4
        _ = (6 * Real.sqrt (n : ℝ)) ^ 4 := by
            rw [integral_const]
            simp
    calc ∫ ω, (∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)) ^ 2
          ∂(cvmSampleMeasure 2 n)
        ≤ ∫ ω, ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 4 ∂(cvmIndexMeasure 2)
            ∂(cvmSampleMeasure 2 n) := integral_mono hleft hright hJ
      _ = ∫ j, ∫ ω, (p12Lift (cvmRawPath n ω) j) ^ 4 ∂(cvmSampleMeasure 2 n)
            ∂(cvmIndexMeasure 2) := integral_integral_swap hjoint
      _ ≤ ∫ _j : CvMIndex 2, 3888 * Real.exp 2 ∂(cvmIndexMeasure 2) := by
          apply integral_mono hj_int (integrable_const _)
          intro j
          exact p12Lift_fourth_moment_le hnpos j
      _ = 3888 * Real.exp 2 := by
          rw [integral_const]
          simp


/-! ## Step D: the expectation-form clip removal -/

/-- `cvmNetSupE` is measurable in `ω` (a finite supremum of measurable functions). -/
theorem measurable_cvmNetSupE {d n m : ℕ} (l0 : CvMIndex d) :
    Measurable (fun ω : Fin n → (Fin d → ℝ) => cvmNetSupE l0 m ω) := by
  have hs : (fixedNet d m).Nonempty := by
    unfold fixedNet
    exact Finset.image_nonempty.mpr Finset.univ_nonempty
  have hfun : (fun ω : Fin n → (Fin d → ℝ) => cvmNetSupE l0 m ω)
      = fun ω => (fixedNet d m).sup' hs
          (fun j => ENNReal.ofReal |cvmPath l0 n ω j|) := by
    funext ω
    unfold cvmNetSupE
    exact (Finset.sup'_eq_sup hs _).symm
  rw [hfun]
  change Measurable (fun ω : Fin n → (Fin d → ℝ) =>
    (fixedNet d m).sup' hs (fun j => ENNReal.ofReal |cvmProcessRel l0 n j ω|))
  let F : CvMIndex d → (Fin n → (Fin d → ℝ)) → ℝ≥0∞ :=
    fun j ω => ENNReal.ofReal |cvmProcessRel l0 n j ω|
  have hF : ∀ j ∈ fixedNet d m, Measurable (F j) :=
    fun j _ => ((cvmProcessRel_meas l0 n j).abs).ennreal_ofReal
  have h := Finset.measurable_sup' (α := ℝ≥0∞) (δ := Fin n → (Fin d → ℝ))
    (s := fixedNet d m) (hs := hs) (f := F) hF
  rwa [show (fixedNet d m).sup' hs F
      = fun ω => (fixedNet d m).sup' hs (fun j => F j ω) by
    funext ω
    exact Finset.sup'_apply hs F ω] at h

/-- Strong measurability of `ω ↦ p12ClippedLift M (cvmRawPath n ω)`. -/
theorem stronglyMeasurable_p12ClippedLift {n : ℕ} (M : ℝ) :
    StronglyMeasurable (fun ω : Fin n → Fin 2 → ℝ =>
      p12ClippedLift M (cvmRawPath n ω)) := by
  unfold p12ClippedLift
  have hcont : Continuous (fun x : ℝ => clipTo M x ^ 2) := by unfold clipTo; fun_prop
  have hjoint : StronglyMeasurable (fun p : CvMIndex 2 × (Fin n → Fin 2 → ℝ) =>
      (clipTo M (p12Lift (cvmRawPath n p.2) p.1)) ^ 2) :=
    (hcont.measurable.comp (measurable_p12Lift_joint.comp measurable_swap)).stronglyMeasurable
  exact hjoint.integral_prod_left

/-- Pointwise domination of the clip error by `∫Λ²` times the bad-event indicator. -/
theorem p12_abs_clip_sub_le {n : ℕ} (M : ℝ) (hM : 0 ≤ M)
    (ω : Fin n → Fin 2 → ℝ) :
    |p12ClippedLift M (cvmRawPath n ω)
        - ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)|
      ≤ (∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2))
        * (if p12Good n (M / 3) ω then (0 : ℝ) else 1) := by
  classical
  by_cases hG : p12Good n (M / 3) ω
  · rw [ite_eq_left hG, mul_zero]
    rw [p12_clip_excess_zero_of_good hM hG, sub_self, abs_zero]
  · rw [ite_eq_right hG, mul_one]
    rw [p12ClippedLift]
    refine (abs_integral_clip_sq_sub_le (f := p12Lift (cvmRawPath n ω))
      (measurable_p12Lift ω) (integrable_p12Lift_sq ω) hM).trans ?_
    exact setIntegral_le_integral (integrable_p12Lift_sq ω)
      (ae_of_all _ (fun j => sq_nonneg _))

/-- **Cauchy–Schwarz expectation bound for the clip error**, given a measurable superset `B`
of the bad event and a uniform bound `C` on the second moment of `∫Λ²`. -/
theorem p12_clip_excess_expectation_le_of_subset {n : ℕ} {M C : ℝ} (hM : 0 ≤ M)
    (_hC : 0 ≤ C)
    (hCb : (∫ ω, (∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2
        ∂(cvmIndexMeasure 2)) ^ 2 ∂(cvmSampleMeasure 2 n)) ≤ C)
    (B : Set (Fin n → Fin 2 → ℝ)) (hB : MeasurableSet B)
    (hsub : ∀ᵐ ω ∂(cvmSampleMeasure 2 n), ¬ p12Good n (M / 3) ω → ω ∈ B) :
    ∫ ω, |p12ClippedLift M (cvmRawPath n ω)
        - ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)|
      ∂(cvmSampleMeasure 2 n)
      ≤ Real.sqrt C * Real.sqrt ((cvmSampleMeasure 2 n) B).toReal := by
  classical
  set μ := cvmSampleMeasure 2 n
  set X : (Fin n → Fin 2 → ℝ) → ℝ := fun ω =>
    ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2) with hX
  have hXmeas : StronglyMeasurable X := stronglyMeasurable_integral_p12Lift_sq
  have hXnn : ∀ ω, 0 ≤ X ω := fun ω => integral_nonneg (fun j => by positivity)
  have hXbound : ∀ ω, |X ω| ≤ 36 * (n : ℝ) := by
    intro ω
    rw [abs_of_nonneg (hXnn ω)]
    exact p12Lift_sq_integral_le n ω
  have hX2 : Integrable (fun ω => X ω ^ 2) μ := by
    refine Integrable.of_bound (hXmeas.pow 2).aestronglyMeasurable
      ((36 * (n : ℝ)) ^ 2) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hXbound ω) 2
  -- The measurable bad-event indicator.
  set Y : (Fin n → Fin 2 → ℝ) → ℝ := fun ω => B.indicator (fun _ => (1 : ℝ)) ω with hY
  have hYmeas : Measurable Y := by
    rw [hY]
    exact measurable_const.indicator hB
  have hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1 := by
    intro ω
    by_cases h : ω ∈ B
    · right; simp [hY, Set.indicator_of_mem h]
    · left; simp [hY, h]
  have hY2 : Integrable (fun ω => Y ω ^ 2) μ := by
    refine Integrable.of_bound (hYmeas.pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases hY01 ω with h | h <;> simp [h]
  have hXY : Integrable (fun ω => X ω * Y ω) μ := by
    refine Integrable.of_bound
      (hXmeas.aestronglyMeasurable.mul hYmeas.aestronglyMeasurable) (36 * (n : ℝ)) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]
    have hYle : |Y ω| ≤ 1 := by
      rcases hY01 ω with h | h <;> simp [h]
    calc |X ω| * |Y ω| ≤ (36 * (n : ℝ)) * 1 := by gcongr; exact hXbound ω
      _ = 36 * (n : ℝ) := mul_one _
  have hleft : Integrable (fun ω => |p12ClippedLift M (cvmRawPath n ω)
      - ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)|) μ := by
    refine Integrable.of_bound ?_ (36 * (n : ℝ)) ?_
    · have h : StronglyMeasurable (fun ω : Fin n → Fin 2 → ℝ =>
          |p12ClippedLift M (cvmRawPath n ω)
            - ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)|) := by
        simpa [Real.norm_eq_abs] using
          ((stronglyMeasurable_p12ClippedLift (n := n) M).sub
            (stronglyMeasurable_integral_p12Lift_sq (n := n))).norm
      exact h.aestronglyMeasurable
    · filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      have h1 := p12_abs_clip_sub_le M hM ω
      calc |p12ClippedLift M (cvmRawPath n ω)
            - ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)|
          ≤ X ω * (if p12Good n (M / 3) ω then (0 : ℝ) else 1) := h1
        _ ≤ X ω * 1 := by
            gcongr
            by_cases h : p12Good n (M / 3) ω <;> simp [h]
        _ = X ω := mul_one _
        _ ≤ 36 * (n : ℝ) := le_trans (le_abs_self _) (hXbound ω)
  have hdom : ∀ᵐ ω ∂μ,
      |p12ClippedLift M (cvmRawPath n ω)
        - ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)|
      ≤ X ω * Y ω := by
    filter_upwards [hsub] with ω hω
    have h1 := p12_abs_clip_sub_le M hM ω
    have h2 : (if p12Good n (M / 3) ω then (0 : ℝ) else 1) ≤ Y ω := by
      by_cases h : p12Good n (M / 3) ω
      · rw [ite_eq_left h]
        rcases hY01 ω with h0 | h1
        · simp [h0]
        · simp [h1]
      · rw [ite_eq_right h]
        have hmem : ω ∈ B := hω h
        simp [hY, Set.indicator_of_mem hmem]
    calc |p12ClippedLift M (cvmRawPath n ω)
          - ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)|
        ≤ X ω * (if p12Good n (M / 3) ω then (0 : ℝ) else 1) := h1
      _ ≤ X ω * Y ω := mul_le_mul_of_nonneg_left h2 (hXnn ω)
  have hXYnn : 0 ≤ ∫ ω, X ω * Y ω ∂μ :=
    integral_nonneg (fun ω => mul_nonneg (hXnn ω) (by
      rcases hY01 ω with h | h <;> simp [h]))
  calc ∫ ω, |p12ClippedLift M (cvmRawPath n ω)
        - ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)| ∂μ
      ≤ ∫ ω, X ω * Y ω ∂μ := integral_mono_ae hleft hXY hdom
    _ = |∫ ω, X ω * Y ω ∂μ| := (abs_of_nonneg hXYnn).symm
    _ ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂μ) * Real.sqrt (∫ ω, Y ω ^ 2 ∂μ) :=
        abs_integral_mul_le_sqrt_mul_sqrt hX2 hY2 hXY
    _ ≤ Real.sqrt C * Real.sqrt ((cvmSampleMeasure 2 n) B).toReal := by
        apply mul_le_mul
        · exact Real.sqrt_le_sqrt hCb
        · have hY2eq : ∫ ω, Y ω ^ 2 ∂μ = (μ B).toReal := by
            rw [show (fun ω => Y ω ^ 2) = B.indicator (fun _ => (1 : ℝ)) by
              funext ω
              by_cases h : ω ∈ B <;> simp [hY, h]]
            exact integral_indicator_one (μ := μ) hB
          rw [hY2eq]
        · exact Real.sqrt_nonneg _
        · exact Real.sqrt_nonneg _

/-- **The expectation-form clip-removal goal**, proved. -/
theorem p12_clip_removal_expectation : p12_clip_removal_expectation_goal := by
  intro ε hε
  obtain ⟨C₀, hC₀, hC₀b⟩ := p12_uniform_second_moment_holds
  set C : ℝ := max C₀ 1 with hCdef
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCb : ∀ n, (∫ ω, (∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2
      ∂(cvmIndexMeasure 2)) ^ 2 ∂(cvmSampleMeasure 2 n)) ≤ C :=
    fun n => le_trans (hC₀b n) (le_max_left _ _)
  set η : ℝ := ε ^ 2 / (8 * C) with hηdef
  have hηpos : 0 < η := by positivity
  obtain ⟨δ, hδpos, N_osc, hN_osc⟩ :=
    cvmRatPairSup_asymptoticEquicontinuity (d := 2) (by norm_num) (lStar 2) 1 one_pos η hηpos
  -- Choose the net resolution `m` with mesh below `δ`.
  have hexists_m : ∃ m : ℕ, 0 < m ∧ Real.sqrt ((2 : ℝ) / m) < δ := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ ^ 2)
    refine ⟨N + 1, Nat.succ_pos N, ?_⟩
    have hδ2pos : (0 : ℝ) < δ ^ 2 := by positivity
    have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity : 0 < 2 / δ ^ 2) hN
    have hmR : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    have h2m : (2 : ℝ) / ((N + 1 : ℕ) : ℝ) < δ ^ 2 := by
      rw [hmR, div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      have h1 : (2 : ℝ) < δ ^ 2 * (N : ℝ) := by
        rw [div_lt_iff₀ hδ2pos] at hN
        linarith
      nlinarith
    calc Real.sqrt ((2 : ℝ) / ((N + 1 : ℕ) : ℝ)) < Real.sqrt (δ ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) h2m
      _ = δ := Real.sqrt_sq hδpos.le
  obtain ⟨m, hmpos, hmesh⟩ := hexists_m
  -- Choose the clip level `M`.
  set card : ℝ := ((fixedNet 2 m).card : ℝ) with hcard
  have hcardnn : 0 ≤ card := by positivity
  have hcardpos : 0 < card := by
    rw [hcard]
    exact_mod_cast Finset.card_pos.mpr (by
      unfold fixedNet
      exact Finset.image_nonempty.mpr Finset.univ_nonempty)
  set A : ℝ := card * 4 / η with hAdef
  have hApos : 0 < A := by
    rw [hAdef]
    exact div_pos (mul_pos hcardpos (by norm_num)) hηpos
  set M : ℝ := 6 * (Real.sqrt A + 1) with hMdef
  have hMpos : 0 ≤ M := by positivity
  have hM6 : M / 6 = Real.sqrt A + 1 := by
    rw [hMdef]; field_simp
  have hM6ge : 1 ≤ M / 6 := by
    rw [hM6]; linarith [Real.sqrt_nonneg A]
  refine ⟨M, hMpos, max N_osc 1, fun n hn => ?_⟩
  -- The measurable bad-event superset.
  set B : Set (Fin n → Fin 2 → ℝ) :=
    {ω | ENNReal.ofReal (M / 6) < cvmNetSupE (lStar 2) m ω}
      ∪ {ω | M / 6 < cvmRatPairSup (lStar 2) δ hδpos.le ω} with hBdef
  have hBmeas : MeasurableSet B := by
    rw [hBdef]
    exact ((measurable_cvmNetSupE (d := 2) (n := n) (m := m) (lStar 2))
      measurableSet_Ioi).union
      ((cvmRatPairSup_measurable (lStar 2) δ hδpos.le) measurableSet_Ioi)
  -- `B` contains the bad event almost surely.
  have hsub : ∀ᵐ ω ∂(cvmSampleMeasure 2 n), ¬ p12Good n (M / 3) ω → ω ∈ B := by
    filter_upwards [cvmPathSupE_lStar_eq_cvmRawSupE_ae (d := 2) (n := n),
      cvmSampleMeasure_ae_mem_cube (d := 2) (n := n)] with ω hsup hcube
    intro hbad
    rw [hBdef]
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
    obtain ⟨hnet, hosc⟩ := hcon
    have hosc_eq : cvmOscillationModulus (lStar 2) δ hδpos.le ω
        = cvmRatPairSup (lStar 2) δ hδpos.le ω :=
      cvmOscillationModulus_eq_cvmRatPairSup (lStar 2) δ hδpos.le ω hcube
    have hbound := cvmPathSupE_le_add_oscillation (n := n) (m := m) hmpos (lStar 2)
      hδpos.le hmesh ω
    have h1 : ENNReal.ofReal (cvmOscillationModulus (lStar 2) δ hδpos.le ω)
        ≤ ENNReal.ofReal (M / 6) := by
      rw [hosc_eq]
      exact ENNReal.ofReal_le_ofReal hosc
    have h2 : cvmNetSupE (lStar 2) m ω
        + ENNReal.ofReal (cvmOscillationModulus (lStar 2) δ hδpos.le ω)
        ≤ ENNReal.ofReal (M / 6) + ENNReal.ofReal (M / 6) := add_le_add hnet h1
    have h3 : ENNReal.ofReal (M / 6) + ENNReal.ofReal (M / 6)
        = ENNReal.ofReal (M / 3) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [h3] at h2
    have hle : cvmRawSupE (d := 2) ω ≤ ENNReal.ofReal (M / 3) := by
      rw [← hsup]
      exact hbound.trans h2
    exact hbad (by unfold p12Good; exact hle)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hM6pos : 0 < M / 6 := lt_of_lt_of_le zero_lt_one hM6ge
  -- Probability of the net event.
  have hnet_bound : (cvmSampleMeasure 2 n)
      {ω | ENNReal.ofReal (M / 6) < cvmNetSupE (lStar 2) m ω} ≤ ENNReal.ofReal η := by
    refine (cvmNetSupE_prob_le (n := n) (m := m) hn1 (lStar 2) hM6pos).trans ?_
    have hsq : A ≤ (M / 6) ^ 2 := by
      rw [hM6]
      nlinarith [Real.sq_sqrt hApos.le, Real.sqrt_nonneg A]
    have h4 : 4 / (M / 6) ^ 2 ≤ 4 / A :=
      div_le_div_of_nonneg_left (by norm_num) hApos hsq
    have hcardterm : card * (4 / (M / 6) ^ 2) ≤ η := by
      calc card * (4 / (M / 6) ^ 2) ≤ card * (4 / A) := by gcongr
        _ = η := by
            rw [hAdef]
            field_simp
    calc ((fixedNet 2 m).card : ℝ≥0∞) * ENNReal.ofReal (4 / (M / 6) ^ 2)
        = ENNReal.ofReal (card * (4 / (M / 6) ^ 2)) := by
          rw [show ((fixedNet 2 m).card : ℝ≥0∞) = ENNReal.ofReal card by
            rw [hcard]; exact (ENNReal.ofReal_natCast _).symm,
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hcardterm
  -- Probability of the oscillation event.
  have hosc_bound : (cvmSampleMeasure 2 n)
      {ω | M / 6 < cvmRatPairSup (lStar 2) δ hδpos.le ω} ≤ ENNReal.ofReal η := by
    have hN : N_osc ≤ n := le_trans (le_max_left _ _) hn
    refine (measure_mono ?_).trans (hN_osc n hN)
    intro ω hω
    exact lt_of_le_of_lt hM6ge hω
  have hBprob : (cvmSampleMeasure 2 n) B ≤ ENNReal.ofReal (2 * η) := by
    rw [hBdef]
    calc (cvmSampleMeasure 2 n)
          ({ω | ENNReal.ofReal (M / 6) < cvmNetSupE (lStar 2) m ω}
            ∪ {ω | M / 6 < cvmRatPairSup (lStar 2) δ hδpos.le ω})
        ≤ (cvmSampleMeasure 2 n) {ω | ENNReal.ofReal (M / 6) < cvmNetSupE (lStar 2) m ω}
          + (cvmSampleMeasure 2 n) {ω | M / 6 < cvmRatPairSup (lStar 2) δ hδpos.le ω} :=
        measure_union_le _ _
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal η := add_le_add hnet_bound hosc_bound
      _ = ENNReal.ofReal (2 * η) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  have hprob : ((cvmSampleMeasure 2 n) B).toReal ≤ 2 * η := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBprob
    rwa [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * η)] at h
  have hexp := p12_clip_excess_expectation_le_of_subset (n := n) (M := M) (C := C)
    hMpos (le_of_lt hCpos) (hCb n) B hBmeas hsub
  calc ∫ ω, |p12ClippedLift M (cvmRawPath n ω)
        - ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)|
        ∂(cvmSampleMeasure 2 n)
      ≤ Real.sqrt C * Real.sqrt (((cvmSampleMeasure 2 n) B).toReal) := hexp
    _ ≤ Real.sqrt C * Real.sqrt (2 * η) := by gcongr
    _ = ε / 2 := by
        rw [hηdef]
        have hCX : C * (2 * (ε ^ 2 / (8 * C))) = ε ^ 2 / 4 := by
          field_simp
          ring
        rw [← Real.sqrt_mul (le_of_lt hCpos), hCX]
        rw [show ε ^ 2 / 4 = (ε / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    _ ≤ ε := by linarith

end SteinGate

