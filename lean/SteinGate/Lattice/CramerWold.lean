/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The Cramér–Wold device and the multivariate Gaussian reduction (Tone 2010, mechanism)

`lean/SteinGate/BoundedFunctoriality.lean` documents the vector-valued extension of the
lattice blocking CLT (Tone 2010) as "research-grade, not formalized": *a
vector-valued CLT follows from the scalar CLT along every direction `a`, plus
identification of the limit.*  The missing mechanism was the **Cramér–Wold
device**, which mathlib now supports in all but name: the Lévy continuity
theorem `ProbabilityMeasure.tendsto_of_tendsto_charFun` is stated over an
arbitrary finite-dimensional real inner-product space, and
`multivariateGaussian` (with `charFun_multivariateGaussian`) supplies the limit
object.  This file assembles the device:

* `charFun_map_inner` — the directional characteristic-function identity
  `charFun (μ.map ⟪·, t⟫) s = charFun μ (s • t)`: the CF of a one-dimensional
  projection is the CF of the joint law along the ray through `t`;
* `tendsto_of_forall_map_inner_tendsto` — **the Cramér–Wold device**: if every
  one-dimensional projection `⟪·, t⟫` of `ν_n` converges weakly to the
  corresponding projection of `ν₀`, then `ν_n ⇒ ν₀` on `E`;
* `map_inner_multivariateGaussian` — the directional marginal of the centered
  multivariate Gaussian: `(multivariateGaussian 0 S).map ⟪·, t⟫
  = gaussianReal 0 (t ⬝ᵥ S ⬝ᵥ t)`;
* `tendsto_multivariateGaussian_of_forall_map_inner` — **the vector-valued CLT
  reduction**: if every projection `⟪·, t⟫` of `ν_n` converges weakly to
  `N(0, tᵀSt)`, then `ν_n ⇒ N(0, S)` on `EuclideanSpace ℝ ι`.

Consequently the vector-valued half of `BoundedFunctoriality` reduces to its
scalar half: instantiating the last theorem with `ν n = law(S_n/σ_n)` for an
`ℝ^m`-valued mixing field, the per-direction hypotheses are exactly the scalar
lattice CLT `Z2.tendsto_gaussian_of_lattice_mixing` (or
`bounded_finite_range_clt`) applied to the bounded functional
`ω ↦ ⟪X ω, a⟫` — a range-`0` bounded transform, as the Tone-2010 note in
`BoundedFunctoriality.lean` anticipated.  The per-direction variance
normalizations `σ_n(a)² / n → aᵀSa` are ALSO kernel-proved here
(`tendsto_variance_linear_combination`, `tendsto_variance_inner`, 2026-07-02):
they follow from the per-pair covariance limits `Cov(S_n^{(i)}, S_n^{(j)})/c_n
→ S i j` alone, so the only user-side inputs left are the scalar CLT per
direction and the per-pair covariance limits that define `S` (nonsingularity
is *not* needed: `S` only has to be positive semidefinite).

**Reference.** H. Cramér and H. Wold (1936), *J. London Math. Soc.* 11, 290–294;
M. Tone (2010), on vector-valued random fields on the integer lattice;
E. Bolthausen (1982), *Ann. Probab.* 10(4), 1047–1050.
-/
import Mathlib
import SteinGate.Compatibility
namespace SteinGate

open MeasureTheory ProbabilityTheory Complex Filter Topology Matrix
open scoped RealInnerProductSpace Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
/-- The one-dimensional projection `x ↦ ⟪x, t⟫` is measurable. -/
lemma measurable_inner_right (t : E) : Measurable fun x : E => ⟪x, t⟫ :=
  (continuous_id.inner continuous_const).measurable

omit [FiniteDimensional ℝ E] in
/-- **Directional characteristic-function identity.** *The CF of the projected law
`μ.map ⟪·, t⟫` at `s ∈ ℝ` is the CF of the joint law at `s • t`.*  This is the
engine of the Cramér–Wold device: knowing all one-dimensional projections means
knowing the full characteristic function. -/
lemma charFun_map_inner (μ : Measure E) (t : E) (s : ℝ) :
    charFun (μ.map fun x => ⟪x, t⟫) s = charFun μ (s • t) := by
  rw [charFun_apply_real, charFun_apply,
    integral_map (measurable_inner_right t).aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [real_inner_smul_right]
  push_cast
  ring_nf

/-- **The Cramér–Wold device** (Cramér–Wold 1936).  *If every one-dimensional
projection `⟪·, t⟫` of the sequence `ν_n` converges weakly (as a probability
measure on `ℝ`) to the corresponding projection of `ν₀`, then `ν_n ⇒ ν₀` on
the finite-dimensional inner-product space `E`.*

Proof: by the one-dimensional Lévy continuity theorem the projected CFs
converge pointwise; evaluating at `s = 1` and using `charFun_map_inner`
(`charFun ν t = charFun (ν.map ⟪·, t⟫) 1`) gives pointwise convergence of the
joint CFs; the `E`-level Lévy continuity theorem
(`ProbabilityMeasure.tendsto_of_tendsto_charFun`) concludes. -/
theorem tendsto_of_forall_map_inner_tendsto
    (ν : ℕ → ProbabilityMeasure E) (ν₀ : ProbabilityMeasure E)
    (h : ∀ t : E,
      Tendsto (fun n => (ν n).map (f := fun x => ⟪x, t⟫))
        atTop (𝓝 (ν₀.map (f := fun x => ⟪x, t⟫)))) :
    Tendsto ν atTop (𝓝 ν₀) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  have h1 := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (h t) 1
  have hbody : ∀ n : ℕ, charFun ((ν n).map (f := fun (x : E) => ⟪x, t⟫)) (1 : ℝ)
      = charFun (ν n) t := by
    intro n
    rw [ProbabilityMeasure.toMeasure_map (ν n) (f := fun (x : E) => ⟪x, t⟫),
      charFun_map_inner, one_smul]
  have hlim : charFun ((ν₀ : Measure E).map (fun (x : E) => ⟪x, t⟫)) (1 : ℝ) = charFun (ν₀ : Measure E) t := by
    rw [charFun_map_inner, one_smul]
  have h1' := h1.congr hbody
  simpa [hlim] using h1'

section MultivariateGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Directional marginal of the centered multivariate Gaussian.**
*`(N(0, S)).map ⟪·, t⟫ = N(0, tᵀSt)` for positive semidefinite `S`.*
Proof: both sides have characteristic function `s ↦ exp(−s² (tᵀSt)/2)`
(`charFun_map_inner` + `charFun_multivariateGaussian` on the left,
`charFun_gaussianReal` on the right), and `Measure.ext_of_charFun` identifies
them. -/
lemma map_inner_multivariateGaussian {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (t : EuclideanSpace ℝ ι) :
    (multivariateGaussian 0 S).map (fun x => ⟪x, t⟫)
      = gaussianReal 0 (t ⬝ᵥ S *ᵥ t).toNNReal := by
  have hnn : 0 ≤ t ⬝ᵥ S *ᵥ t := by
    simpa using hS.dotProduct_mulVec_nonneg t
  have : IsProbabilityMeasure
      ((multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map
        (fun x => ⟪x, t⟫)) :=
    Measure.isProbabilityMeasure_map (measurable_inner_right t).aemeasurable
  apply Measure.ext_of_charFun
  funext s
  rw [charFun_map_inner, charFun_multivariateGaussian hS, charFun_gaussianReal]
  have hofLp : (s • t).ofLp = s • t.ofLp := rfl
  rw [hofLp, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    inner_zero_right, Real.coe_toNNReal _ hnn]
  push_cast [smul_eq_mul]
  ring_nf

/-- **The vector-valued CLT reduction** (Cramér–Wold + Gaussian identification;
the Tone-2010 mechanism).  *If every one-dimensional projection `⟪·, t⟫` of the
laws `ν_n` on `ℝ^ι` converges weakly to `N(0, tᵀSt)`, then `ν_n ⇒ N(0, S)`.*

For an `ℝ^m`-valued bounded mixing field this reduces joint asymptotic
normality (e.g. of Moran's `I` jointly with the variogram, or multivariate
`M`-estimators) to the *scalar* lattice CLT applied direction by direction —
the per-direction hypothesis is discharged by
`Z2.tendsto_gaussian_of_lattice_mixing` / `bounded_finite_range_clt` for the
bounded range-`0` functional `⟪X ·, a⟫`. -/
theorem tendsto_multivariateGaussian_of_forall_map_inner
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι))
    (h : ∀ t : EuclideanSpace ℝ ι,
      Tendsto (fun n => (ν n).map (f := fun x => ⟪x, t⟫))
        atTop
        (𝓝 ⟨gaussianReal 0 (t ⬝ᵥ S *ᵥ t).toNNReal, inferInstance⟩)) :
    Tendsto ν atTop
      (𝓝 ⟨multivariateGaussian 0 S, inferInstance⟩) := by
  set νG : ProbabilityMeasure (EuclideanSpace ℝ ι) :=
    ⟨multivariateGaussian 0 S, inferInstance⟩ with hνG
  refine tendsto_of_forall_map_inner_tendsto ν νG fun t => ?_
  have hmap : νG.map (f := fun x => ⟪x, t⟫)
      = (⟨gaussianReal 0 (t ⬝ᵥ S *ᵥ t).toNNReal, inferInstance⟩ :
          ProbabilityMeasure ℝ) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map _ (f := fun x => ⟪x, t⟫)]
    exact map_inner_multivariateGaussian hS t
  rw [hmap]
  exact h t

end MultivariateGaussian

section VarianceBookkeeping

/-! ## Per-direction variance bookkeeping (the last Tone-2010 residual)

The module docstring above listed "per-direction variance normalizations
`σ_n(a)² / n → aᵀSa`" as the remaining user-side input.  This section
kernel-proves that bookkeeping: convergence of the *per-pair* normalized
covariances `Cov(S_n^{(i)}, S_n^{(j)}) / c_n → S i j` already implies
convergence of the normalized variance of every directional projection
`Var(⟪S_n, a⟫) / c_n → aᵀSa`.  What remains user-side after this section is
only the per-pair covariance limit itself — the same object the user must
already produce to *name* the matrix `S` — not any per-direction analysis. -/

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]

/-- **Variance of a linear combination as a covariance double sum.**
*For `X_1, …, X_m ∈ L²(μ)` and coefficients `a ∈ ℝ^m`,*
`Var(∑ i, a i • X i) = ∑ i ∑ j, a i * a j * Cov(X i, X j)`.
Bilinearity of covariance (`covariance_const_mul_left/right`) applied to
mathlib's `variance_fun_sum`. -/
lemma variance_linear_combination {μ : Measure Ω} [IsFiniteMeasure μ]
    (a : ι → ℝ) (X : ι → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 μ) :
    Var[fun ω => ∑ i, a i * X i ω; μ]
      = ∑ i, ∑ j, a i * a j * cov[X i, X j; μ] := by
  rw [variance_fun_sum (X := fun i ω => a i * X i ω)
    (fun i => (hX i).const_mul (a i))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- The quadratic form `aᵀSa` as an explicit double sum. -/
lemma dotProduct_mulVec_eq_sum (a : ι → ℝ) (S : Matrix ι ι ℝ) :
    a ⬝ᵥ S *ᵥ a = ∑ i, ∑ j, a i * a j * S i j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Per-direction variance bookkeeping** (the Tone-2010 normalization
residual).  *Let `X n : ι → Ω → ℝ` be square-integrable random vectors under
`μ n`, and suppose the normalized covariances converge per pair:*
`Cov(X n i, X n j) / c n → S i j`.  *Then for every direction `a ∈ ℝ^ι` the
normalized variance of the projection converges to the quadratic form:*
`Var(∑ i, a i • X n i) / c n → aᵀSa`.

No positivity or divergence assumption on the normalizers `c n` is needed —
the statement is pure limit algebra over the covariance double sum.  Combined
with `tendsto_multivariateGaussian_of_forall_map_inner`, this reduces the
vector-valued CLT entirely to (i) the scalar CLT per direction and (ii) the
per-pair covariance limits that define `S`. -/
theorem tendsto_variance_linear_combination
    {μ : ℕ → Measure Ω} [∀ n, IsFiniteMeasure (μ n)]
    (a : ι → ℝ) (X : ℕ → ι → Ω → ℝ) (c : ℕ → ℝ)
    (hX : ∀ n i, MemLp (X n i) 2 (μ n)) {S : Matrix ι ι ℝ}
    (hcov : ∀ i j,
      Tendsto (fun n => cov[X n i, X n j; μ n] / c n) atTop (𝓝 (S i j))) :
    Tendsto (fun n => Var[fun ω => ∑ i, a i * X n i ω; μ n] / c n) atTop
      (𝓝 (a ⬝ᵥ S *ᵥ a)) := by
  have hvar : ∀ n, Var[fun ω => ∑ i, a i * X n i ω; μ n] / c n
      = ∑ i, ∑ j, a i * a j * (cov[X n i, X n j; μ n] / c n) := by
    intro n
    rw [variance_linear_combination a _ (hX n), Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
  rw [dotProduct_mulVec_eq_sum]
  refine Tendsto.congr (fun n => (hvar n).symm) ?_
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    ((hcov i j).const_mul _)

/-- **Variance bookkeeping in projection form.**  *The same statement as
`tendsto_variance_linear_combination`, phrased for an `EuclideanSpace ℝ ι`-valued
random vector `Y n` and the directional projection `ω ↦ ⟪Y n ω, t⟫` — the exact
functional whose law appears in `tendsto_multivariateGaussian_of_forall_map_inner`.*
With this, the user's remaining inputs for the vector-valued CLT are only the
scalar CLTs per direction and the per-pair covariance limits defining `S`. -/
theorem tendsto_variance_inner {ι : Type*} [Fintype ι]
    {μ : ℕ → Measure Ω} [∀ n, IsFiniteMeasure (μ n)]
    (t : EuclideanSpace ℝ ι) (Y : ℕ → Ω → EuclideanSpace ℝ ι) (c : ℕ → ℝ)
    (hY : ∀ n i, MemLp (fun ω => Y n ω i) 2 (μ n)) {S : Matrix ι ι ℝ}
    (hcov : ∀ i j,
      Tendsto (fun n => cov[fun ω => Y n ω i, fun ω => Y n ω j; μ n] / c n)
        atTop (𝓝 (S i j))) :
    Tendsto (fun n => Var[fun ω => ⟪Y n ω, t⟫; μ n] / c n) atTop
      (𝓝 (t ⬝ᵥ S *ᵥ t)) := by
  have h := tendsto_variance_linear_combination (a := fun i => t i)
    (X := fun n i ω => Y n ω i) c hY hcov
  refine Tendsto.congr (fun n => ?_) h
  have hproj : (fun ω => ∑ i, t i * Y n ω i) = fun ω => ⟪Y n ω, t⟫ := by
    funext ω
    simp [PiLp.inner_apply, RCLike.inner_apply]
  rw [hproj]

end VarianceBookkeeping

section ScalarCLTAssembly

/-! ## The vector-valued CLT, assembled from the scalar CLT per direction (Tone 2010, closed)

The module docstring lists the vector-valued CLT as reducing to "the scalar CLT applied
direction by direction, plus identification of the limit" —
`tendsto_multivariateGaussian_of_forall_map_inner` already *is* that identification step, but
its hypothesis wants convergence to `N(0, tᵀSt)` for
every direction `t` *simultaneously with a single common normalizer*, whereas a scalar CLT
(e.g. `bounded_finite_range_clt`) naturally delivers convergence to the *standard* normal
`N(0,1)`, normalized by its own direction-dependent variance. This section is the missing
rescaling step that connects the two, closing the assembly. -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The vector-valued CLT from the scalar CLT per direction.** *Let `ν n` be probability
measures on `EuclideanSpace ℝ ι`, `c n > 0` a common normalizer, and `S` a positive-definite
matrix. If for every nonzero direction `a`, the projection `⟪·,a⟫` normalized by
`√(c_n·(a ⬝ᵥ S *ᵥ a))` converges weakly to the standard normal `N(0,1)`, then `ν n` normalized
by `√c_n` converges weakly to `N(0, S)`.*

This is the closing step of the Tone-2010 vector-valued CLT: a user with a scalar CLT
`bounded_finite_range_clt` per direction (which outputs exactly a `N(0,1)`-normalized
convergence) and the per-pair covariance limits defining `S` (`tendsto_variance_inner`) now has
every ingredient to conclude the vector-valued convergence, with no further per-direction
analysis. *Proof:* for `a ≠ 0`, `⟪x,a⟫/√c_n = (⟪x,a⟫/√(c_n·(a⬝ᵥS*ᵥa))) · √(a⬝ᵥS*ᵥa)` is the
pushforward of the hypothesis sequence under the *fixed* continuous map `y ↦ y·√(a⬝ᵥS*ᵥa)`, so
`ProbabilityMeasure.continuous_map` transports the limit `N(0,1)` to
`(gaussianReal 0 1).map (·*√(a⬝ᵥS*ᵥa)) = gaussianReal 0 (a⬝ᵥS*ᵥa)` (`gaussianReal_map_mul_const`);
for `a = 0` both sides are the constant sequence `dirac 0`. Then
`tendsto_multivariateGaussian_of_forall_map_inner` concludes. -/
theorem tendsto_multivariateGaussian_of_forall_scalar_clt
    (ν : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι)) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hscalar : ∀ a : EuclideanSpace ℝ ι, a ≠ 0 →
      Tendsto (fun n => (ν n).map (f := fun x => ⟪x, a⟫ / Real.sqrt (c n * (a ⬝ᵥ S *ᵥ a))))
        atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩)) :
    Tendsto (fun n => (ν n).map (f := fun x => (Real.sqrt (c n))⁻¹ • x))
      atTop (𝓝 ⟨multivariateGaussian 0 S, inferInstance⟩) := by
  refine tendsto_multivariateGaussian_of_forall_map_inner hS.posSemidef _ fun a => ?_
  -- Collapse the double pushforward into the single composed linear functional.
  have hcomp : ∀ n : ℕ, ((ν n).map (f := fun x : EuclideanSpace ℝ ι => (Real.sqrt (c n))⁻¹ • x)).map
        (f := fun x : EuclideanSpace ℝ ι => ⟪x, a⟫)
      = (ν n).map (f := fun x : EuclideanSpace ℝ ι => (Real.sqrt (c n))⁻¹ * ⟪x, a⟫) := by
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map _ (f := _), ProbabilityMeasure.toMeasure_map _ (f := _),
      Measure.map_map (measurable_inner_right a) (by fun_prop)]
    congr 1
    funext x
    simp [real_inner_smul_left]
  simp_rw [hcomp]
  rcases eq_or_ne a 0 with ha0 | ha0
  · subst ha0
    have hz : (0 : EuclideanSpace ℝ ι) ⬝ᵥ S *ᵥ (0 : EuclideanSpace ℝ ι) = 0 := by simp
    simp only [inner_zero_right, mul_zero, hz, Real.toNNReal_zero, gaussianReal_zero_var]
    have hconst : ∀ n : ℕ, (ν n).map (f := fun _ : EuclideanSpace ℝ ι => (0 : ℝ))
        = (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ) := by
      intro n
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map _ (f := _)]
      simp
    simp_rw [hconst]
    exact tendsto_const_nhds
  · have hSa : 0 < a ⬝ᵥ S *ᵥ a := hS.dotProduct_mulVec_pos (by simpa using ha0)
    set r := Real.sqrt (a ⬝ᵥ S *ᵥ a) with hrdef
    have hr0 : 0 < r := Real.sqrt_pos.mpr hSa
    have hrsq : r ^ 2 = a ⬝ᵥ S *ᵥ a := Real.sq_sqrt hSa.le
    have hcont : Continuous (fun y : ℝ => y * r) := by fun_prop
    have hfeq : ∀ n : ℕ, (fun x : EuclideanSpace ℝ ι => (Real.sqrt (c n))⁻¹ * ⟪x, a⟫)
        = (fun y : ℝ => y * r) ∘ (fun x => ⟪x, a⟫ / Real.sqrt (c n * (a ⬝ᵥ S *ᵥ a))) := by
      intro n
      funext x
      have hcn : (0 : ℝ) < c n := hc n
      simp only [Function.comp_apply]
      rw [Real.sqrt_mul hcn.le, ← hrdef]
      field_simp
    have hstep : ∀ n : ℕ,
        (ν n).map (f := fun x : EuclideanSpace ℝ ι => (Real.sqrt (c n))⁻¹ * ⟪x, a⟫)
        = ((ν n).map (f := fun x => ⟪x, a⟫ / Real.sqrt (c n * (a ⬝ᵥ S *ᵥ a)))).map
          (f := fun y : ℝ => y * r) := by
      intro n
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map _ (f := _), ProbabilityMeasure.toMeasure_map _ (f := _),
        ProbabilityMeasure.toMeasure_map _ (f := _), Measure.map_map hcont.measurable (by fun_prop), ← hfeq n]
    simp_rw [hstep]
    set νStd : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩ with hνStd
    have hgauss : ProbabilityMeasure.map νStd
          (f := fun y : ℝ => y * r)
        = (⟨gaussianReal 0 (a ⬝ᵥ S *ᵥ a).toNNReal, inferInstance⟩ : ProbabilityMeasure ℝ) := by
      apply ProbabilityMeasure.toMeasure_injective
      have hνStdEq : νStd.toMeasure = gaussianReal 0 1 := rfl
      rw [ProbabilityMeasure.toMeasure_map νStd (f := fun y : ℝ => y * r), hνStdEq,
        gaussianReal_map_mul_const, mul_zero]
      have hvareq : (NNReal.mk (r ^ 2) (sq_nonneg _) : NNReal) * 1
          = (a ⬝ᵥ S *ᵥ a).toNNReal := by
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal _ hSa.le]
        push_cast
        rw [hrsq]
        ring
      rw [hvareq]
      rfl
    rw [← hgauss]
    exact ((ProbabilityMeasure.continuous_map hcont).tendsto _).comp (hscalar a ha0)

end ScalarCLTAssembly

end SteinGate
