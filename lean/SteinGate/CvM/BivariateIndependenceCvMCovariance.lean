/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The quadrant covariance kernel of the bivariate joint EDF, and its fidi limit

**Plan-id:** paper 12 (`preprints/12_bivariate_independence_cvm`), "P12 asymptotic null law",
slice 1: *covariance-kernel identification and the finite-dimensional CLT*.

## Positioning

`BivariateIndependenceCvM.lean` defines the joint/marginal EDFs and `bkrStat`; it carries no
probability content. `BivariateIndependenceCvMProcess.lean` identifies the normalized
fluctuations `√n (Ĥ_n − H)`, `√n (F̂_n − F)`, `√n (Ĝ_n − G)` with
`GineNicklEmpiricalProcess.empiricalProcess` at the quadrant (resp. marginal) indicator. The
missing asymptotic layer has two halves: (i) a Donsker/tightness theorem for the quadrant-indexed
process, and (ii) the independence-kernel KL/weighted-χ² expansion. This file supplies the
second-moment (covariance-kernel) input that both halves consume, plus the finite-dimensional
distributional limit — the "first half of Donsker" — stated in `jointEdf`'s own vocabulary.

The analogue in the CSR/general-*d* CvM cluster is `CvMCov` /
`GeneralDCvMProcessProjectiveFamily.cvmInd_cov` (`Cov(𝟙_j, 𝟙_l) = CvMCov j l`), with the Gram
matrix PSD, `covMatrix_posSemidef`. The bivariate kernel here is different: the index is a
*quadrant threshold* `(x,y) ∈ ℝ²`, and the indicator is `jointIndicator x y`.

## What this file proves

* `jointIndicator_mul_jointIndicator` — **the product collapse**: the product of the quadrant
  indicators at `(x,y)` and `(x',y')` is the quadrant indicator at the coordinatewise minima
  `(min x x', min y y')`. This is the whole reason the kernel has a closed form.
* `quadMean`, `quadCov` — the population mean `H(x,y)` of the quadrant indicator under an
  arbitrary law `ν` on `ℝ²` and the covariance kernel.
* `quadCov_eq_min` — **the kernel closed form**
  `K((x,y),(x',y')) = H(x ∧ x', y ∧ y') − H(x,y)·H(x',y')`.
* `quadCov_comm`, `quadCov_eq_covariance` (`K = cov[𝟙_j, 𝟙_l; ν]`), and
  `quadCovMatrix_posSemidef` (every finite Gram matrix is positive semidefinite).
* `integral_empiricalProcess_jointIndicator_mul` — **the empirical identification**:
  on the product-space i.i.d. sample of pairs with law `ν`, the covariance of the normalized
  empirical process at two quadrant thresholds is exactly `quadCov ν j l`. This is the
  bivariate analogue of `cvmInd_cov`; it rests on the general identity
  `GineNicklIIDSample.integral_empiricalProcess_mul`.
* `fstIndicator`, `sndIndicator`, `jointIndicator_mul_fstIndicator`,
  `jointIndicator_mul_sndIndicator`, and the two joint–marginal cross-covariances
  `integral_empiricalProcess_jointIndicator_mul_fstIndicator` / `..._sndIndicator` — the
  `Cov(𝔾_H, 𝔾_F)` and `Cov(𝔾_H, 𝔾_G)` inputs that the Hoeffding linearisation of
  `Ĥ_n − F̂_n Ĝ_n` consumes.
* `quadMean_unitSquare`, `quadCov_unitSquare` — the Uniform(`[0,1]²`) specialization
  `H(x,y) = x·y`, `K = min x x' · min y y' − x y x' y'`.
* `tendsto_multivariateGaussian_jointIndicator` — **the finite-dimensional CLT**: for an i.i.d.
  Uniform(`[0,1]²`) sequence and any finite set of thresholds in `[0,1]²`, the normalized
  centered quadrant-indicator vector converges to the centred Gaussian with covariance matrix
  `quadCov unitSquareMeasure`. Obtained by specializing the existing general-*d*
  finite-dimensional limit `tendsto_multivariateGaussian_edf` at `d = 2` and the base corner
  `c0 2`; the work is the identification of `cornerLe (c0 2)` with `jointIndicator` and of
  `cornerCdf (c0 2)` with the product of the threshold coordinates.
* `margMean`, `margCov` — the one-dimensional marginal mean `F(x)` and covariance kernel
  `F(x∧x') − F(x)F(x')`, with `margCov_eq_min` and `margCov_eq_covariance`.
* `quadMean_prod` and `covariance_prod_prod` — the product-measure factorisations that make the
  independence kernel algebraic: `H(x,y) = F(x)G(y)`, and for centred functions
  `f(u)g(v)`, the covariance factors as `cov[f,f']·cov[g,g']`.
* `discrepancyFeature`, `discrepancyCov_eq_prod` — **the independence-discrepancy kernel**:
  the covariance of `J − F·S − G·T` is exactly
  `(F(x∧x') − F(x)F(x'))·(G(y∧y') − G(y)G(y'))`. This is the kernel of the Hoeffding
  linearisation `𝔾_H − F 𝔾_G − G 𝔾_F`, not the joint-EDF kernel above.

## What this file does NOT do

* No tightness / Donsker theorem for the continuum-indexed process: the finite-dimensional
  limits here are the first half only. The M4 bracketing-entropy discharge remains open by
  design (`OPEN_OBLIGATIONS.md`).
* No KL / weighted-χ² expansion of the *independence* kernel. The kernel of the joint EDF
  process `Ĥ_n − H` is `quadCov`; the kernel of the *discrepancy* process
  `(Ĥ_n − F̂_n Ĝ_n) − (H − FG)` is the Hoeffding-decomposition product kernel
  `(F(x∧x') − F(x)F(x'))(G(y∧y') − G(y)G(y'))` under independence, now identified by
  `discrepancyCov_eq_prod`. The eigenvalue expansion and weighted-χ² law are the next target.
-/
import Mathlib
import SteinGate.CvM.BivariateIndependenceCvM
import SteinGate.CvM.BivariateIndependenceCvMProcess
import SteinGate.CvM.GeneralDCvMGaussianLimitVector
import SteinGate.GineNickl.GineNicklIIDSample
import SteinGate.Lattice.CramerWold

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology Matrix

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ## The product collapse of quadrant indicators -/

private theorem ite_one_mul_ite_one (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) = if P ∧ Q then (1 : ℝ) else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- **The product collapse.** The product of the quadrant indicators at two thresholds is the
quadrant indicator at the coordinatewise minima — because `u ≤ x ∧ u ≤ x' ↔ u ≤ min x x'`. -/
theorem jointIndicator_mul_jointIndicator (x y x' y' : ℝ) (p : ℝ × ℝ) :
    jointIndicator x y p * jointIndicator x' y' p
      = jointIndicator (min x x') (min y y') p := by
  unfold jointIndicator
  rw [ite_one_mul_ite_one]
  have hiff : ((p.1 ≤ x ∧ p.2 ≤ y) ∧ (p.1 ≤ x' ∧ p.2 ≤ y'))
      ↔ (p.1 ≤ min x x' ∧ p.2 ≤ min y y') := by
    simp only [le_min_iff]
    tauto
  by_cases h : p.1 ≤ min x x' ∧ p.2 ≤ min y y'
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (hiff.mp hh))]

/-! ## The population covariance kernel -/

/-- The population mean `H(x,y) = ∫ 𝟙{p.1 ≤ x, p.2 ≤ y} dν` of the quadrant indicator under an
arbitrary law `ν` on `ℝ²`. -/
noncomputable def quadMean (ν : Measure (ℝ × ℝ)) (j : ℝ × ℝ) : ℝ :=
  ∫ p, jointIndicator j.1 j.2 p ∂ν

/-- **The quadrant covariance kernel** of the joint-EDF empirical process: the centred second
moment `∫ 𝟙_j 𝟙_l dν − (∫𝟙_j)(∫𝟙_l)`. `quadCov_eq_min` below turns it into the closed form
`H(x ∧ x', y ∧ y') − H(x,y) H(x',y')`. -/
noncomputable def quadCov (ν : Measure (ℝ × ℝ)) (j l : ℝ × ℝ) : ℝ :=
  (∫ p, jointIndicator j.1 j.2 p * jointIndicator l.1 l.2 p ∂ν)
    - quadMean ν j * quadMean ν l

/-- **The kernel closed form**: `K((x,y),(x',y')) = H(x ∧ x', y ∧ y') − H(x,y) H(x',y')`. -/
theorem quadCov_eq_min (ν : Measure (ℝ × ℝ)) (j l : ℝ × ℝ) :
    quadCov ν j l = quadMean ν (min j.1 l.1, min j.2 l.2) - quadMean ν j * quadMean ν l := by
  have hprod : (∫ p, jointIndicator j.1 j.2 p * jointIndicator l.1 l.2 p ∂ν)
      = ∫ p, jointIndicator (min j.1 l.1) (min j.2 l.2) p ∂ν := by
    apply integral_congr_ae
    filter_upwards with p
    exact jointIndicator_mul_jointIndicator j.1 j.2 l.1 l.2 p
  simp only [quadCov, quadMean, hprod]

/-- The quadrant covariance kernel is symmetric. -/
theorem quadCov_comm (ν : Measure (ℝ × ℝ)) (j l : ℝ × ℝ) :
    quadCov ν j l = quadCov ν l j := by
  rw [quadCov_eq_min, quadCov_eq_min, min_comm j.1 l.1, min_comm j.2 l.2]
  ring

/-- The quadrant indicators are square-integrable for any finite measure (bounded by `1`). -/
theorem memLp_jointIndicator (x y : ℝ) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] :
    MemLp (jointIndicator x y) 2 ν := by
  apply MemLp.of_bound (C := 1) (measurable_jointIndicator x y).aestronglyMeasurable
  filter_upwards with p
  unfold jointIndicator
  split <;> simp

/-- **The kernel is the covariance of the two quadrant indicators**: the bivariate analogue of
`GeneralDCvMProcessProjectiveFamily.cvmInd_cov`. -/
theorem quadCov_eq_covariance (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] (j l : ℝ × ℝ) :
    quadCov ν j l = cov[jointIndicator j.1 j.2, jointIndicator l.1 l.2; ν] := by
  unfold quadCov quadMean
  rw [covariance_eq_sub (memLp_jointIndicator j.1 j.2 ν) (memLp_jointIndicator l.1 l.2 ν)]
  simp only [Pi.mul_apply]

/-- **Positive semidefiniteness of every finite Gram matrix** of the quadrant covariance kernel —
the bivariate analogue of `covMatrix_posSemidef`. Route: the quadratic form is the variance of
the corresponding linear combination of quadrant indicators
(`variance_linear_combination` + `dotProduct_mulVec_eq_sum`). -/
theorem quadCovMatrix_posSemidef (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (I : Finset (ℝ × ℝ)) :
    (Matrix.of (fun j l : I => quadCov ν j l)).PosSemidef := by
  classical
  have hSherm : (Matrix.of (fun j l : I => quadCov ν j l)).IsHermitian := by
    unfold Matrix.IsHermitian
    ext j l
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    exact quadCov_comm ν l.1 j.1
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hSherm (fun x => ?_)
  have hvar : variance (fun p : ℝ × ℝ => ∑ j : I, x j * jointIndicator j.1.1 j.1.2 p) ν
      = x ⬝ᵥ (Matrix.of (fun j l : I => quadCov ν j l) *ᵥ x) := by
    rw [variance_linear_combination x (fun j p => jointIndicator j.1.1 j.1.2 p)
      (fun j => memLp_jointIndicator j.1.1 j.1.2 ν), dotProduct_mulVec_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.of_apply]
    rw [quadCov_eq_covariance]
  simp only [star_trivial]
  rw [← hvar]
  exact variance_nonneg _ ν

/-! ## The finite-sample empirical covariance identity -/

/-- **The bivariate empirical covariance identity.** On the product-space i.i.d. sample of pairs
with common law `ν`, the covariance of the normalized empirical process at two quadrant
thresholds is exactly the population kernel `quadCov ν j l`. This is the bivariate analogue of
`cvmInd_cov`, obtained from the general identity
`GineNicklIIDSample.integral_empiricalProcess_mul` by unfolding `quadCov`. -/
theorem integral_empiricalProcess_jointIndicator_mul (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (n : ℕ) (hn : 0 < n) (j l : ℝ × ℝ) :
    ∫ ω : Fin n → ℝ × ℝ,
        empiricalProcess n (iidSample (S := ℝ × ℝ) n) ν (jointIndicator j.1 j.2) ω
        * empiricalProcess n (iidSample (S := ℝ × ℝ) n) ν (jointIndicator l.1 l.2) ω
        ∂(iidMeasure ν n)
      = quadCov ν j l := by
  rw [integral_empiricalProcess_mul ν n hn (jointIndicator j.1 j.2) (jointIndicator l.1 l.2)
    (memLp_jointIndicator j.1 j.2 ν) (memLp_jointIndicator l.1 l.2 ν)]
  simp only [quadCov, quadMean]

/-! ## The joint–marginal cross-covariances

The independence discrepancy `Ĥ_n − F̂_n Ĝ_n` has a limit whose covariance is *not* the joint
kernel above: the linearisation also pairs the joint empirical process with the two marginal
processes. The two mixed second moments are
`Cov(𝔾_H(x,y), 𝔾_F(x')) = H(x∧x', y) − H(x,y)·F(x')` and its `Y` analogue; they are recorded
here because the (deliberately deferred) Hoeffding/independence-kernel KL expansion consumes
exactly them. -/

/-- The `X`-marginal threshold indicator `𝟙{p.1 ≤ x}`, as a function on the pair space. -/
noncomputable def fstIndicator (x : ℝ) (p : ℝ × ℝ) : ℝ := if p.1 ≤ x then 1 else 0

/-- The `Y`-marginal threshold indicator `𝟙{p.2 ≤ y}`, as a function on the pair space. -/
noncomputable def sndIndicator (y : ℝ) (p : ℝ × ℝ) : ℝ := if p.2 ≤ y then 1 else 0

theorem measurable_fstIndicator (x : ℝ) : Measurable (fstIndicator x) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const
    measurable_const

theorem measurable_sndIndicator (y : ℝ) : Measurable (sndIndicator y) :=
  Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const
    measurable_const

theorem memLp_fstIndicator (x : ℝ) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] :
    MemLp (fstIndicator x) 2 ν := by
  apply MemLp.of_bound (C := 1) (measurable_fstIndicator x).aestronglyMeasurable
  filter_upwards with p
  unfold fstIndicator
  split <;> simp

theorem memLp_sndIndicator (y : ℝ) (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] :
    MemLp (sndIndicator y) 2 ν := by
  apply MemLp.of_bound (C := 1) (measurable_sndIndicator y).aestronglyMeasurable
  filter_upwards with p
  unfold sndIndicator
  split <;> simp

/-- A joint quadrant indicator times an `X`-marginal indicator collapses to the quadrant
indicator with the `X`-threshold minimised. -/
theorem jointIndicator_mul_fstIndicator (x y x' : ℝ) (p : ℝ × ℝ) :
    jointIndicator x y p * fstIndicator x' p = jointIndicator (min x x') y p := by
  unfold jointIndicator fstIndicator
  rw [ite_one_mul_ite_one]
  have hiff : ((p.1 ≤ x ∧ p.2 ≤ y) ∧ p.1 ≤ x') ↔ (p.1 ≤ min x x' ∧ p.2 ≤ y) := by
    simp only [le_min_iff]
    tauto
  by_cases h : p.1 ≤ min x x' ∧ p.2 ≤ y
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (hiff.mp hh))]

/-- A joint quadrant indicator times a `Y`-marginal indicator collapses to the quadrant
indicator with the `Y`-threshold minimised. -/
theorem jointIndicator_mul_sndIndicator (x y y' : ℝ) (p : ℝ × ℝ) :
    jointIndicator x y p * sndIndicator y' p = jointIndicator x (min y y') p := by
  unfold jointIndicator sndIndicator
  rw [ite_one_mul_ite_one]
  have hiff : ((p.1 ≤ x ∧ p.2 ≤ y) ∧ p.2 ≤ y') ↔ (p.1 ≤ x ∧ p.2 ≤ min y y') := by
    simp only [le_min_iff]
    tauto
  by_cases h : p.1 ≤ x ∧ p.2 ≤ min y y'
  · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (hiff.mp hh))]

/-- **The joint–`X`-marginal cross-covariance.** On the product-space i.i.d. pair sample,
`E[Z_n(𝟙{x,y})·Z_n(𝟙{·.1 ≤ x'})] = H(x∧x', y) − H(x,y)·F(x')`. -/
theorem integral_empiricalProcess_jointIndicator_mul_fstIndicator
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] (n : ℕ) (hn : 0 < n)
    (x y x' : ℝ) :
    ∫ ω : Fin n → ℝ × ℝ,
        empiricalProcess n (iidSample (S := ℝ × ℝ) n) ν (jointIndicator x y) ω
        * empiricalProcess n (iidSample (S := ℝ × ℝ) n) ν (fstIndicator x') ω
        ∂(iidMeasure ν n)
      = (∫ p, jointIndicator (min x x') y p ∂ν)
        - quadMean ν (x, y) * (∫ p, fstIndicator x' p ∂ν) := by
  rw [integral_empiricalProcess_mul ν n hn (jointIndicator x y) (fstIndicator x')
    (memLp_jointIndicator x y ν) (memLp_fstIndicator x' ν)]
  rw [show (∫ p, jointIndicator x y p * fstIndicator x' p ∂ν)
      = ∫ p, jointIndicator (min x x') y p ∂ν from by
    apply integral_congr_ae
    filter_upwards with p
    exact jointIndicator_mul_fstIndicator x y x' p]
  simp only [quadMean]

/-- **The joint–`Y`-marginal cross-covariance.** On the product-space i.i.d. pair sample,
`E[Z_n(𝟙{x,y})·Z_n(𝟙{·.2 ≤ y'})] = H(x, y∧y') − H(x,y)·G(y')`. -/
theorem integral_empiricalProcess_jointIndicator_mul_sndIndicator
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] (n : ℕ) (hn : 0 < n)
    (x y y' : ℝ) :
    ∫ ω : Fin n → ℝ × ℝ,
        empiricalProcess n (iidSample (S := ℝ × ℝ) n) ν (jointIndicator x y) ω
        * empiricalProcess n (iidSample (S := ℝ × ℝ) n) ν (sndIndicator y') ω
        ∂(iidMeasure ν n)
      = (∫ p, jointIndicator x (min y y') p ∂ν)
        - quadMean ν (x, y) * (∫ p, sndIndicator y' p ∂ν) := by
  rw [integral_empiricalProcess_mul ν n hn (jointIndicator x y) (sndIndicator y')
    (memLp_jointIndicator x y ν) (memLp_sndIndicator y' ν)]
  rw [show (∫ p, jointIndicator x y p * sndIndicator y' p ∂ν)
      = ∫ p, jointIndicator x (min y y') p ∂ν from by
    apply integral_congr_ae
    filter_upwards with p
    exact jointIndicator_mul_sndIndicator x y y' p]
  simp only [quadMean]

/-! ## The marginal kernel and the independence discrepancy -/

private lemma ite_one_mul_ite_one' (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) = if P ∧ Q then (1 : ℝ) else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

lemma margIndicator_mul (x x' : ℝ) (u : ℝ) :
    margIndicator x u * margIndicator x' u = margIndicator (min x x') u := by
  unfold margIndicator
  rw [ite_one_mul_ite_one']
  by_cases h : u ≤ min x x'
  · have hx : u ≤ x := (le_min_iff.mp h).1
    have hx' : u ≤ x' := (le_min_iff.mp h).2
    rw [ite_eq_left (show u ≤ x ∧ u ≤ x' from ⟨hx, hx'⟩), ite_eq_left h]
  · rw [ite_eq_right (show ¬(u ≤ x ∧ u ≤ x') from fun hh => h (le_min hh.1 hh.2)),
      ite_eq_right h]

/-- The marginal mean `F(x) = ∫ 1{u ≤ x} dμ`. -/
noncomputable def margMean (μ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ u, margIndicator x u ∂μ

/-- The marginal covariance kernel `F(x∧x') − F(x)F(x')`. -/
noncomputable def margCov (μ : Measure ℝ) (x x' : ℝ) : ℝ :=
  (∫ u, margIndicator x u * margIndicator x' u ∂μ) - margMean μ x * margMean μ x'

theorem margCov_eq_min (μ : Measure ℝ) (x x' : ℝ) :
    margCov μ x x' = margMean μ (min x x') - margMean μ x * margMean μ x' := by
  unfold margCov margMean
  have h : (∫ u, margIndicator x u * margIndicator x' u ∂μ)
      = ∫ u, margIndicator (min x x') u ∂μ := by
    apply integral_congr_ae
    filter_upwards with u
    exact margIndicator_mul x x' u
  rw [h]

lemma memLp_margIndicator (x : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    MemLp (margIndicator x) 2 μ := by
  apply MemLp.of_bound (C := 1) (measurable_margIndicator x).aestronglyMeasurable
  filter_upwards with u
  unfold margIndicator
  split <;> simp

theorem margCov_eq_covariance (μ : Measure ℝ) [IsProbabilityMeasure μ] (x x' : ℝ) :
    margCov μ x x' = cov[margIndicator x, margIndicator x'; μ] := by
  unfold margCov margMean
  rw [covariance_eq_sub (memLp_margIndicator x μ) (memLp_margIndicator x' μ)]
  simp only [Pi.mul_apply]

lemma integral_margIndicator_sub (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    ∫ u, (margIndicator x u - margMean μ x) ∂μ = 0 := by
  rw [integral_sub (integrable_margIndicator x μ) (integrable_const _)]
  rw [integral_const]
  simp [margMean]

theorem margCov_eq_cov_centered (μ : Measure ℝ) [IsProbabilityMeasure μ] (x x' : ℝ) :
    margCov μ x x'
      = cov[fun u => margIndicator x u - margMean μ x,
          fun u => margIndicator x' u - margMean μ x'; μ] := by
  rw [margCov_eq_covariance]
  rw [← covariance_add_const_left (X := margIndicator x) (integrable_margIndicator x μ)
    (-margMean μ x)]
  rw [← covariance_add_const_right (Y := margIndicator x') (integrable_margIndicator x' μ)
    (-margMean μ x')]
  congr 1

lemma jointIndicator_eq_margIndicator_mul (x y : ℝ) (p : ℝ × ℝ) :
    jointIndicator x y p = margIndicator x p.1 * margIndicator y p.2 := by
  unfold jointIndicator margIndicator
  by_cases h1 : p.1 ≤ x <;> by_cases h2 : p.2 ≤ y <;> simp [h1, h2]

theorem quadMean_prod (μX μY : Measure ℝ) [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (x y : ℝ) :
    quadMean (μX.prod μY) (x, y) = margMean μX x * margMean μY y := by
  unfold quadMean margMean
  rw [show (∫ p, jointIndicator x y p ∂(μX.prod μY))
      = ∫ p, margIndicator x p.1 * margIndicator y p.2 ∂(μX.prod μY) by
    apply integral_congr_ae
    filter_upwards with p
    exact jointIndicator_eq_margIndicator_mul x y p]
  rw [integral_prod_mul]

/-- **Product-measure covariance factorisation for centred functions.** For a product law, the
covariance of `f(u)g(v)` and `f'(u)g'(v)` factors into the product of the one-dimensional
covariances when the one-dimensional functions are centred. -/
theorem covariance_prod_prod (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] (f f' : ℝ → ℝ) (g g' : ℝ → ℝ)
    (hf : MemLp f 2 μX) (hf' : MemLp f' 2 μX) (hg : MemLp g 2 μY) (hg' : MemLp g' 2 μY)
    (hfg : MemLp (fun p : ℝ × ℝ => f p.1 * g p.2) 2 (μX.prod μY))
    (hfg' : MemLp (fun p : ℝ × ℝ => f' p.1 * g' p.2) 2 (μX.prod μY))
    (hf0 : ∫ u, f u ∂μX = 0) (hf'0 : ∫ u, f' u ∂μX = 0)
    (hg0 : ∫ v, g v ∂μY = 0) (hg'0 : ∫ v, g' v ∂μY = 0) :
    cov[fun p : ℝ × ℝ => f p.1 * g p.2, fun p => f' p.1 * g' p.2; μX.prod μY]
      = cov[f, f'; μX] * cov[g, g'; μY] := by
  rw [covariance_eq_sub hfg hfg']
  simp only [Pi.mul_apply]
  have hprod : (∫ p : ℝ × ℝ, (f p.1 * g p.2) * (f' p.1 * g' p.2) ∂(μX.prod μY))
      = (∫ u, f u * f' u ∂μX) * ∫ v, g v * g' v ∂μY := by
    rw [← integral_prod_mul (fun u => f u * f' u) (fun v => g v * g' v)]
    apply integral_congr_ae
    filter_upwards with p
    ring
  rw [hprod, integral_prod_mul f g, integral_prod_mul f' g',
    covariance_eq_sub hf hf', covariance_eq_sub hg hg']
  have hff : (∫ x, (f * f') x ∂μX) = ∫ x, f x * f' x ∂μX := rfl
  have hgg : (∫ x, (g * g') x ∂μY) = ∫ x, g x * g' x ∂μY := rfl
  rw [hff, hgg, hf0, hf'0, hg0, hg'0]
  ring

/-! ## The discrepancy feature -/

/-- The centered discrepancy feature `J - F·S - G·T` whose empirical process is the limit of
`√n((Ĥ_n − F̂_nĜ_n) − (H − FG))`. -/
noncomputable def discrepancyFeature (μX μY : Measure ℝ) (x y : ℝ) (p : ℝ × ℝ) : ℝ :=
  jointIndicator x y p - margMean μX x * sndIndicator y p
    - margMean μY y * fstIndicator x p

lemma discrepancyFeature_eq (μX μY : Measure ℝ) (x y : ℝ) (p : ℝ × ℝ) :
    discrepancyFeature μX μY x y p
      = (margIndicator x p.1 - margMean μX x) * (margIndicator y p.2 - margMean μY y)
        - margMean μX x * margMean μY y := by
  unfold discrepancyFeature jointIndicator fstIndicator sndIndicator margIndicator
  by_cases h1 : p.1 ≤ x <;> by_cases h2 : p.2 ≤ y <;> simp [h1, h2] <;> ring

lemma covariance_sub_const_left' {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : Integrable X μ) (c : ℝ) :
    cov[fun ω => X ω - c, Y; μ] = cov[X, Y; μ] := by
  simpa [sub_eq_add_neg] using covariance_add_const_left (X := X) (Y := Y) hX (-c)

lemma covariance_sub_const_right' {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hY : Integrable Y μ) (c : ℝ) :
    cov[X, fun ω => Y ω - c; μ] = cov[X, Y; μ] := by
  simpa [sub_eq_add_neg] using covariance_add_const_right (X := X) (Y := Y) hY (-c)

theorem discrepancyCov_eq_prod (μX μY : Measure ℝ) [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] (x y x' y' : ℝ) :
    cov[discrepancyFeature μX μY x y, discrepancyFeature μX μY x' y'; μX.prod μY]
      = margCov μX x x' * margCov μY y y' := by
  have hfun : discrepancyFeature μX μY x y
      = fun p : ℝ × ℝ => (margIndicator x p.1 - margMean μX x)
          * (margIndicator y p.2 - margMean μY y) - margMean μX x * margMean μY y := by
    funext p
    exact discrepancyFeature_eq μX μY x y p
  have hfun' : discrepancyFeature μX μY x' y'
      = fun p : ℝ × ℝ => (margIndicator x' p.1 - margMean μX x')
          * (margIndicator y' p.2 - margMean μY y') - margMean μX x' * margMean μY y' := by
    funext p
    exact discrepancyFeature_eq μX μY x' y' p
  rw [hfun, hfun']
  have hboundX : ∀ u, |margIndicator x u - margMean μX x| ≤ 1 + |margMean μX x| := by
    intro u
    have h1 : |margIndicator x u| ≤ 1 := by
      unfold margIndicator
      split <;> simp
    calc |margIndicator x u - margMean μX x| ≤ |margIndicator x u| + |margMean μX x| :=
          abs_sub _ _
      _ ≤ 1 + |margMean μX x| := by gcongr
  have hboundY : ∀ v, |margIndicator y v - margMean μY y| ≤ 1 + |margMean μY y| := by
    intro v
    have h1 : |margIndicator y v| ≤ 1 := by
      unfold margIndicator
      split <;> simp
    calc |margIndicator y v - margMean μY y| ≤ |margIndicator y v| + |margMean μY y| :=
          abs_sub _ _
      _ ≤ 1 + |margMean μY y| := by gcongr
  have hboundX' : ∀ u, |margIndicator x' u - margMean μX x'| ≤ 1 + |margMean μX x'| := by
    intro u
    have h1 : |margIndicator x' u| ≤ 1 := by
      unfold margIndicator
      split <;> simp
    calc |margIndicator x' u - margMean μX x'| ≤ |margIndicator x' u| + |margMean μX x'| :=
          abs_sub _ _
      _ ≤ 1 + |margMean μX x'| := by gcongr
  have hboundY' : ∀ v, |margIndicator y' v - margMean μY y'| ≤ 1 + |margMean μY y'| := by
    intro v
    have h1 : |margIndicator y' v| ≤ 1 := by
      unfold margIndicator
      split <;> simp
    calc |margIndicator y' v - margMean μY y'| ≤ |margIndicator y' v| + |margMean μY y'| :=
          abs_sub _ _
      _ ≤ 1 + |margMean μY y'| := by gcongr
  have hfg : MemLp (fun p : ℝ × ℝ => (margIndicator x p.1 - margMean μX x)
      * (margIndicator y p.2 - margMean μY y)) 2 (μX.prod μY) := by
    apply MemLp.of_bound (C := (1 + |margMean μX x|) * (1 + |margMean μY y|))
    · exact ((((measurable_margIndicator x).comp measurable_fst).sub measurable_const).mul
        (((measurable_margIndicator y).comp measurable_snd).sub measurable_const)).aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hboundX p.1) (hboundY p.2) (abs_nonneg _) (by positivity)
  have hfg' : MemLp (fun p : ℝ × ℝ => (margIndicator x' p.1 - margMean μX x')
      * (margIndicator y' p.2 - margMean μY y')) 2 (μX.prod μY) := by
    apply MemLp.of_bound (C := (1 + |margMean μX x'|) * (1 + |margMean μY y'|))
    · exact ((((measurable_margIndicator x').comp measurable_fst).sub measurable_const).mul
        (((measurable_margIndicator y').comp measurable_snd).sub measurable_const)).aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hboundX' p.1) (hboundY' p.2) (abs_nonneg _) (by positivity)
  have hf : MemLp (fun u => margIndicator x u - margMean μX x) 2 μX :=
    (memLp_margIndicator x μX).sub (memLp_const _)
  have hf' : MemLp (fun u => margIndicator x' u - margMean μX x') 2 μX :=
    (memLp_margIndicator x' μX).sub (memLp_const _)
  have hg : MemLp (fun v => margIndicator y v - margMean μY y) 2 μY :=
    (memLp_margIndicator y μY).sub (memLp_const _)
  have hg' : MemLp (fun v => margIndicator y' v - margMean μY y') 2 μY :=
    (memLp_margIndicator y' μY).sub (memLp_const _)
  have hf0 : ∫ u, (margIndicator x u - margMean μX x) ∂μX = 0 :=
    integral_margIndicator_sub μX x
  have hf'0 : ∫ u, (margIndicator x' u - margMean μX x') ∂μX = 0 :=
    integral_margIndicator_sub μX x'
  have hg0 : ∫ v, (margIndicator y v - margMean μY y) ∂μY = 0 :=
    integral_margIndicator_sub μY y
  have hg'0 : ∫ v, (margIndicator y' v - margMean μY y') ∂μY = 0 :=
    integral_margIndicator_sub μY y'
  rw [covariance_sub_const_left' (X := fun p : ℝ × ℝ =>
        (margIndicator x p.1 - margMean μX x) * (margIndicator y p.2 - margMean μY y))
      (Y := fun p => (margIndicator x' p.1 - margMean μX x')
        * (margIndicator y' p.2 - margMean μY y') - margMean μX x' * margMean μY y')
      (hfg.integrable (by norm_num))]
  rw [covariance_sub_const_right' (X := fun p : ℝ × ℝ =>
        (margIndicator x p.1 - margMean μX x) * (margIndicator y p.2 - margMean μY y))
      (Y := fun p => (margIndicator x' p.1 - margMean μX x')
        * (margIndicator y' p.2 - margMean μY y')) (hfg'.integrable (by norm_num))]
  rw [covariance_prod_prod μX μY _ _ _ _ hf hf' hg hg' hfg hfg' hf0 hf'0 hg0 hg'0]
  rw [margCov_eq_cov_centered, margCov_eq_cov_centered]

/-! ## The Uniform(`[0,1]²`) specialization -/

/-- The uniform law on the unit square `[0,1]²`, as a measure on `ℝ × ℝ`. -/
noncomputable def unitSquareMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))

instance isProbabilityMeasure_unitIntervalVolume :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num

instance isProbabilityMeasure_unitSquareMeasure : IsProbabilityMeasure unitSquareMeasure := by
  unfold unitSquareMeasure
  infer_instance

/-- The one-dimensional building block: `∫_{[0,1]} 𝟙{u ≤ x} du = x` for `x ∈ [0,1]`. -/
theorem integral_Iic_indicator_unitInterval (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u, (if u ≤ x then (1 : ℝ) else 0) ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = x := by
  have hind : (fun u : ℝ => (if u ≤ x then (1 : ℝ) else 0))
      = (Set.Iic x).indicator (fun _ => (1 : ℝ)) := by
    funext u
    by_cases h : u ≤ x <;> simp [h]
  rw [hind, integral_indicator measurableSet_Iic, setIntegral_const, measureReal_def,
    Measure.restrict_apply measurableSet_Iic]
  rw [show Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 x from by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hx.2⟩]
  rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [hx.1]), smul_eq_mul, mul_one]
  ring

/-- **The Uniform(`[0,1]²`) mean**: `H(x,y) = x·y` for thresholds in the unit square. -/
theorem quadMean_unitSquare (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : quadMean unitSquareMeasure (x, y) = x * y := by
  have hpw : ∀ p : ℝ × ℝ, jointIndicator x y p
      = (if p.1 ≤ x then (1 : ℝ) else 0) * (if p.2 ≤ y then (1 : ℝ) else 0) := by
    intro p
    unfold jointIndicator
    by_cases h1 : p.1 ≤ x <;> by_cases h2 : p.2 ≤ y <;> simp [h1, h2]
  simp only [quadMean, unitSquareMeasure]
  simp_rw [hpw]
  rw [integral_prod_mul (f := fun u : ℝ => if u ≤ x then (1 : ℝ) else 0)
      (g := fun v : ℝ => if v ≤ y then (1 : ℝ) else 0),
    integral_Iic_indicator_unitInterval x hx, integral_Iic_indicator_unitInterval y hy]

/-- **The Uniform(`[0,1]²`) covariance kernel**:
`K = min x x' · min y y' − (x y)(x' y')` for thresholds in the unit square. -/
theorem quadCov_unitSquare (j l : ℝ × ℝ) (hj : j.1 ∈ Set.Icc (0 : ℝ) 1)
    (hj' : j.2 ∈ Set.Icc (0 : ℝ) 1) (hl : l.1 ∈ Set.Icc (0 : ℝ) 1)
    (hl' : l.2 ∈ Set.Icc (0 : ℝ) 1) :
    quadCov unitSquareMeasure j l
      = min j.1 l.1 * min j.2 l.2 - (j.1 * j.2) * (l.1 * l.2) := by
  have hmin1 : min j.1 l.1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min hj.1 hl.1, (min_le_left _ _).trans hj.2⟩
  have hmin2 : min j.2 l.2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min hj'.1 hl'.1, (min_le_left _ _).trans hj'.2⟩
  rw [quadCov_eq_min,
    quadMean_unitSquare (min j.1 l.1) (min j.2 l.2) hmin1 hmin2,
    quadMean_unitSquare j.1 j.2 hj hj', quadMean_unitSquare l.1 l.2 hl hl']

/-! ## The finite-dimensional CLT over quadrant indicators

The base corner `c0 2` of the general-*d* corner family is exactly the quadrant comparison, so the
already-proved finite-dimensional limit `tendsto_multivariateGaussian_edf` specializes to the
joint EDF's quadrant indicators. The work is bookkeeping: identify `cornerLe (c0 2)` with the
quadrant test, `cornerCdf (c0 2)` with the product of the two threshold coordinates, and the
general corner covariance with `quadCov unitSquareMeasure`. -/

/-- **The base corner at `d = 2` is the quadrant comparison.** -/
theorem cornerLe_c0_two (s pt : Fin 2 → ℝ) :
    cornerLe (c0 2) s pt ↔ s 0 ≤ pt 0 ∧ s 1 ≤ pt 1 := by
  unfold cornerLe c0
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · intro h k
    fin_cases k
    · simpa using h.1
    · simpa using h.2

/-- **`cornerCdf (c0 2)` is the product of the two threshold coordinates.** -/
theorem cornerCdf_c0_two (pt : Fin 2 → ℝ) : cornerCdf (c0 2) pt = pt 0 * pt 1 := by
  unfold cornerCdf c0
  rw [Fin.prod_univ_two]
  simp

/-- **The joint quadrant indicator in corner language.** -/
theorem jointIndicator_eq_cornerLe_c0 (pts s : Fin 2 → ℝ) :
    jointIndicator (pts 0) (pts 1) (s 0, s 1) = (if cornerLe (c0 2) s pts then (1 : ℝ) else 0) := by
  have hvec : (![pts 0, pts 1] : Fin 2 → ℝ) = pts := by
    funext k
    fin_cases k <;> simp
  rw [show jointIndicator (pts 0) (pts 1) (s 0, s 1)
      = (if cornerLe (c0 2) s ![pts 0, pts 1] then (1 : ℝ) else 0) from by
    unfold jointIndicator
    have hiff : (s 0 ≤ pts 0 ∧ s 1 ≤ pts 1) ↔ cornerLe (c0 2) s ![pts 0, pts 1] := by
      rw [cornerLe_c0_two]
      simp
    by_cases h : s 0 ≤ pts 0 ∧ s 1 ≤ pts 1
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hh => h (hiff.mpr hh))],
    hvec]

/-- Measurability of the quadrant-indicator sample vector. -/
private lemma measurable_jointIndicator_vec {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → Fin 2 → ℝ) (hXm : ∀ k, Measurable (X k))
    (pts : ι → Fin 2 → ℝ) (n : ℕ) :
    Measurable (fun ω => (EuclideanSpace.equiv ι ℝ).symm (fun j =>
      (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
        (jointIndicator (pts j 0) (pts j 1) (X k ω 0, X k ω 1) - pts j 0 * pts j 1)))) := by
  apply (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp
  apply measurable_pi_lambda
  intro j
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro k _
  exact Measurable.sub
    ((measurable_jointIndicator (pts j 0) (pts j 1)).comp
      (Measurable.prodMk ((measurable_pi_apply (0 : Fin 2)).comp (hXm k))
        ((measurable_pi_apply (1 : Fin 2)).comp (hXm k))))
    measurable_const

/-- **The finite-dimensional CLT for the joint EDF's quadrant indicators.** For an i.i.d.
Uniform(`[0,1]²`) sequence `X` and any finite set of thresholds `pts j ∈ [0,1]²`, the normalized
centred quadrant-indicator vector converges in distribution to the centred Gaussian with
covariance matrix `quadCov unitSquareMeasure`. This is the bivariate analogue of
`tendsto_multivariateGaussian_edf` in the paper-12 vocabulary; it is the finite-dimensional
("first half of Donsker") input for the asymptotic null law of `bkrStat`. -/
theorem tendsto_multivariateGaussian_jointIndicator
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → Fin 2 → ℝ) (hXm : ∀ i, Measurable (X i))
    (hXlaw : ∀ i, HasLaw (X i) ((volume : Measure (Fin 2 → ℝ)).restrict (unitCube 2)) P)
    (hXindep : iIndepFun X P)
    (pts : ι → Fin 2 → ℝ) (hpts : ∀ j k, pts j k ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ ι))
      (fun n : ℕ => (⟨P.map (fun ω => (EuclideanSpace.equiv ι ℝ).symm (fun j =>
          (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
            (jointIndicator (pts j 0) (pts j 1) (X k ω 0, X k ω 1)
              - pts j 0 * pts j 1)))),
          Measure.isProbabilityMeasure_map
            (measurable_jointIndicator_vec X hXm pts n).aemeasurable⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ ι)))
      atTop
      (𝓝 (⟨multivariateGaussian 0
        (Matrix.of (fun j l : ι =>
          quadCov unitSquareMeasure (pts j 0, pts j 1) (pts l 0, pts l 1))),
        inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ ι))) := by
  have hmain := tendsto_multivariateGaussian_edf (d := 2) (ι := ι) X hXm hXlaw hXindep
    (c0 2) pts hpts
  -- the sample maps agree pointwise
  have hmap : ∀ n : ℕ, (fun ω => (EuclideanSpace.equiv ι ℝ).symm (fun j =>
        (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
          ((if cornerLe (c0 2) (X k ω) (pts j) then (1 : ℝ) else 0)
            - cornerCdf (c0 2) (pts j)))))
      = (fun ω => (EuclideanSpace.equiv ι ℝ).symm (fun j =>
        (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
          (jointIndicator (pts j 0) (pts j 1) (X k ω 0, X k ω 1) - pts j 0 * pts j 1)))) := by
    intro n
    funext ω
    congr 1
    funext j
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [jointIndicator_eq_cornerLe_c0, cornerCdf_c0_two]
  -- the covariance matrices agree
  have hmat : (Matrix.of (fun j l : ι =>
        (∏ k : Fin 2, (if (c0 2) k then 1 - max (pts j k) (pts l k)
          else min (pts j k) (pts l k)))
          - cornerCdf (c0 2) (pts j) * cornerCdf (c0 2) (pts l)))
      = Matrix.of (fun j l : ι =>
          quadCov unitSquareMeasure (pts j 0, pts j 1) (pts l 0, pts l 1)) := by
    ext j l
    simp only [Matrix.of_apply]
    have hmin0 : min (pts j 0) (pts l 0) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min (hpts j 0).1 (hpts l 0).1, (min_le_left _ _).trans (hpts j 0).2⟩
    have hmin1 : min (pts j 1) (pts l 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min (hpts j 1).1 (hpts l 1).1, (min_le_left _ _).trans (hpts j 1).2⟩
    rw [Fin.prod_univ_two, cornerCdf_c0_two, cornerCdf_c0_two]
    simp only [c0, Bool.false_eq_true, ite_false]
    rw [quadCov_eq_min,
      quadMean_unitSquare (min (pts j 0) (pts l 0)) (min (pts j 1) (pts l 1)) hmin0 hmin1,
      quadMean_unitSquare (pts j 0) (pts j 1) (hpts j 0) (hpts j 1),
      quadMean_unitSquare (pts l 0) (pts l 1) (hpts l 0) (hpts l 1)]
  -- transport the limit
  have hlim : (⟨multivariateGaussian 0
        (Matrix.of (fun j l : ι =>
          (∏ k : Fin 2, (if (c0 2) k then 1 - max (pts j k) (pts l k)
            else min (pts j k) (pts l k)))
            - cornerCdf (c0 2) (pts j) * cornerCdf (c0 2) (pts l))),
        inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ ι))
      = ⟨multivariateGaussian 0
        (Matrix.of (fun j l : ι =>
          quadCov unitSquareMeasure (pts j 0, pts j 1) (pts l 0, pts l 1))),
        inferInstance⟩ := by
    rw [hmat]
  rw [hlim] at hmain
  -- transport the sample maps: first at the level of the underlying measures, where the
  -- `IsProbabilityMeasure` proof does not obstruct the rewrite
  have hmapMeasure : ∀ n : ℕ, P.map (fun ω => (EuclideanSpace.equiv ι ℝ).symm (fun j =>
        (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
          ((if cornerLe (c0 2) (X k ω) (pts j) then (1 : ℝ) else 0)
            - cornerCdf (c0 2) (pts j)))))
      = P.map (fun ω => (EuclideanSpace.equiv ι ℝ).symm (fun j =>
        (Real.sqrt n)⁻¹ * (∑ k ∈ Finset.range n,
          (jointIndicator (pts j 0) (pts j 1) (X k ω 0, X k ω 1)
            - pts j 0 * pts j 1)))) := by
    intro n
    rw [hmap n]
  refine Tendsto.congr' ?_ hmain
  filter_upwards with n
  exact Subtype.ext (hmapMeasure n)

end SteinGate
