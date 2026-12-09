/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Gap A, missing piece 2: finite-dimensional convergence of the lag-`t` window process

Lean 4 artifact for the paper "A spatial Cramér–von Mises test for independence of random
fields". `docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md` lists, for the single-field lag-`t`
growing-window test, the chain *linearization (Gap A) → finite-dimensional convergence →
tightness (Gap B) → limit law (Gap C)*. Every ingredient of the **finite-dimensional** step
exists in the repository, but no file assembles them for the actual window statistic
$$\widehat H_{s,t}(x,y)-\widehat F_s(x)\widehat G_{s,t}(y)
  =\frac{1}{|s|}\sum_{a\in s}\psi_{a,x,y}-R_s(x,y)$$
(`GapAWindowSum.windowSum_discrepancy_eq_linearizedTerm_sum`). This module supplies the
assembly, at a fixed finite index set `ι` of threshold pairs `(x_i, y_i)`:

* `windowLinearizedVector` — the `ℝ^ι`-valued normalized window sum
  `((√|s|)⁻¹ Σ_{a∈s} ψ_{a,x_i,y_i})_{i∈ι}` (the leading term).
* `windowDiscrepancyVector` — `√|s| · (Ĥ_{s,t}(x_i,y_i) − F̂_s(x_i) Ĝ_{s,t}(y_i))`,
  vectorized over `i ∈ ι`. (Convention note: the scope brief writes the statistic as
  `(√|s|)⁻¹ · (Ĥ − F̂Ĝ)` with `Ĥ`, `F̂`, `Ĝ` denoting the window **sums**; with the
  repository's `windowJointIndicatorMean`/`windowIndicatorMean`, which are window
  **averages**, the same quantity is `√|s| · (Ĥ − F̂Ĝ)`. The two coincide by
  `sqrt_inv_mul_windowSum_discrepancy_eq`.)
* `windowRemainderVector` — the `ℝ^ι`-valued linearization remainder `√|s| · R_s(x_i,y_i)`.
* `windowCovariance` — the `(i,j)` window covariance
  `|s|⁻¹ Σ_{a∈s} Σ_{b∈s} ∫ ψ_{a,x_i,y_i} ψ_{b,x_j,y_j}`; the candidate `Σ_{ij}` (the
  finite-`n` object whose limit is the CLT covariance).

## What this file proves

* `windowDiscrepancyVector_eq_linearized_sub_remainder` — the **exact** vector identity
  `√|s|(Ĥ−F̂Ĝ) = (√|s|)⁻¹Σψ − √|s|R`, coordinatewise, from the existing scalar identity.
* `tendstoInMeasure_sqrt_card_mul_remainder` — `√|s_n| · R_{s_n}(x,y) → 0` in probability,
  i.e. `R = o_p(|s|⁻¹/²)`, from `RemainderNegligibility.measureReal_abs_remainder_ge_le`
  (the explicit `O_p(1/|s|)` Markov bound) plus `|s_n| → ∞`. This is the piece that makes
  the linearization *asymptotically* harmless in the CLT normalization.
* `tendstoInMeasure_windowRemainderVector` — the same statement for the whole vector
  (`EuclideanSpace ℝ ι`), by a finite-coordinate union bound.
* `covariance_windowLinearizedVector` — the exact finite-`n` covariance identification
  `cov[Z_n i, Z_n j; μ] = windowCovariance (i,j)` under the lag-`t` independence null
  (which is what makes each `ψ` exactly centered, via
  `GapALinearization.integral_linearizedTerm_eq_indicatorCov`).
* `tendsto_multivariateGaussian_windowLinearized` — Cramér–Wold assembly: convergence of
  every directional projection to `N(0, uᵀΣu)` gives joint weak convergence of the laws
  to `multivariateGaussian 0 Σ` (one-line instantiation of
  `CramerWold.tendsto_multivariateGaussian_of_forall_map_inner`).
* `windowDiscrepancy_tendsto_multivariateGaussian` — **the target statement**, in
  conditional form: given the covariance matrix `Σ`, the Cramér–Wold directional CLT
  `WindowDirectionalCLT`, and the mixing/stationarity inputs that make `R` negligible,
  the discrepancy vector converges weakly to `N(0, Σ)`.
* `windowDirectionalCLT_of_scaled_scalar_laws` — the same directional CLT reduced to the
  *rescaled scalar CLT* per direction, `windowScalarLaw n ⇒ N(0,1)`, which is exactly the
  output shape of `BoundedFunctoriality.bounded_finite_range_clt` applied to the bounded
  finite-range direction field `a ↦ Σ_i u_i ψ_{a,x_i,y_i}` at `σ_n = √(|s_n| · uᵀΣu)`.
  The rescaling `N(0,1) → N(0, uᵀΣu)` and the repackaging into Cramér–Wold form are
  performed here; the passage from the lattice-CLT hypotheses (block schedule, four rate
  conditions, exact variance identity) to `windowScalarLaw n ⇒ N(0,1)` is not.
* `comap_linearizedTerm_le_fieldSigma_box` — `ψ_{a,x,y}` is a `fieldSigma X (box a r)`-
  measurable functional whenever `a + t ∈ box a r`: the `hYloc` finite-range interface of
  `bounded_finite_range_clt` for this field.

## What this file does NOT do (honest scope boundary)

* **The block-rate inputs are not derived from α-mixing.** `bounded_finite_range_clt`
  consumes `Σ k φ(k) < ∞`, a block-radius schedule `m(n)` and the four conditions
  `hr1a/hr1b/hr2/hr3`, plus the exact variance identity at the prescribed scale
  `σ_n = √(|s_n| · uᵀΣu)`. These are *not* consequences of the mixing hypothesis alone in
  this repository (the increasing-domain rate bookkeeping is exactly what
  `docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md` records as not yet instantiated for this
  window). The discharge theorem therefore stops at the *conclusion* of
  `bounded_finite_range_clt` (the rescaled scalar CLT `windowScalarLaw n ⇒ N(0,1)`), which
  is the named missing input. In particular the main theorem is *not* a standalone
  unconditional CLT; `WindowDirectionalCLT` is the isolated missing statement.
* **Process-level (uniform-in-`(x,y)`) convergence, and hence the asymptotic law of
  `∫ Ĥ²` / the test statistic itself, is out of scope** — that is Gap B (tightness), still
  open. This file proves only the finite-dimensional distributions at a fixed finite
  threshold set.
* **`Σ` positive semidefiniteness is an input**, not derived from the covariance limit
  (the repository's existing mixing CLT likewise takes `hS : (longRunCovMatrix γ).PosSemidef`
  as a hypothesis, cf. `CvMMixingJointCLT.cvmMixingJointCLT`). Deriving it from the
  entrywise covariance limit via closedness of `Matrix.PosSemidef` is mechanical but not
  carried out here.
* **The two-leg marginals are assumed stationary across each window** (`∀ a ∈ s,
  μ.real{X_a ≤ x} = F(x)`, likewise the shifted leg), exactly as the scalar window identity
  requires. Without it the recentering constants of `linearizedTerm` differ per site and
  the window identity itself fails.

## Roadmap

* ✔ `windowLinearizedVector`, `windowDiscrepancyVector`, `windowRemainderVector`,
  `windowCovariance` — the `ℝ^ι`-valued window objects.
* ✔ `windowDiscrepancyVector_eq_linearized_sub_remainder` — exact vector linearization.
* ✔ `tendstoInMeasure_sqrt_card_mul_remainder`,
  `tendstoInMeasure_windowRemainderVector` — `√|s| R = o_p(1)`.
* ✔ `covariance_windowLinearizedVector` — the `(i,j)` covariance identification.
* ✔ `tendsto_multivariateGaussian_windowLinearized` — Cramér–Wold on the linearized vector.
* ✔ `windowDiscrepancy_tendsto_multivariateGaussian` — conditional finite-dimensional CLT
  of the discrepancy (the target, conditional on `WindowDirectionalCLT`).
* ✔ `inner_windowLinearizedVector_eq_scaled_sum`, `map_inner_windowLinearized_eq_scaled` —
  the projection/scaling identities connecting `√|s|`-normalized projections to the rescaled
  scalar window laws.
* ✔ `windowDirectionalCLT_of_scaled_scalar_laws` — that CLT from the rescaled scalar CLT per
  direction, with the residual analytic hypotheses made explicit.
* ✔ `comap_linearizedTerm_le_fieldSigma_box`, `measurable_fieldSigma_linearizedTerm` — the
  finite-range measurability interface for `ψ`.
* ✗ Unconditional derivation of the block-rate conditions from α-mixing — not formalized;
  recorded as residue in the module docstring and in `docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md`.
-/
import Mathlib
import SteinGate.CvM.GapAWindowSum
import SteinGate.CvM.GapAWindowSumVariance
import SteinGate.CvM.RemainderNegligibility
import SteinGate.Lattice.CramerWold
import SteinGate.Lattice.BoundedFunctoriality

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace Matrix

section VectorDefinitions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type*} [Fintype ι]

/-- **The normalized window sum of the lag-`t` linearized site terms**, as an
`ℝ^ι`-valued random vector indexed by the finite threshold set `ι`:
$$Z_s(\omega)_i = \frac{1}{\sqrt{|s|}}\sum_{a\in s}\psi_{a,x_i,y_i}(\omega).$$
This is the leading term of the Hájek-projected discrepancy
(`GapAWindowSum.windowSum_discrepancy_eq_linearizedTerm_sum`), normalized so that its
covariance matrix has a finite limit whenever the window covariances do
(`covariance_windowLinearizedVector`). -/
noncomputable def windowLinearizedVector (μ : Measure Ω) (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (xs ys : ι → ℝ) (ω : Ω) : EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm
    (fun i => (Real.sqrt (s.card : ℝ))⁻¹
      * ∑ a ∈ s, linearizedTerm μ X a t (xs i) (ys i) ω)

/-- **The normalized window discrepancy**, as an `ℝ^ι`-valued random vector:
$$D_s(\omega)_i = \sqrt{|s|}\Bigl(\widehat H_{s,t}(x_i,y_i)(\omega)
  - \widehat F_s(x_i)(\omega)\,\widehat G_{s,t}(y_i)(\omega)\Bigr).$$
The scope brief writes the same quantity as `(√|s|)⁻¹(Ĥ−F̂Ĝ)` with `Ĥ,F̂,Ĝ` the window
*sums*; see the module docstring and `sqrt_inv_mul_windowSum_discrepancy_eq`. -/
noncomputable def windowDiscrepancyVector (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (xs ys : ι → ℝ) (ω : Ω) : EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm
    (fun i => Real.sqrt (s.card : ℝ)
      * (windowJointIndicatorMean X s t (xs i) (ys i) ω
        - windowIndicatorMean X s 0 (xs i) ω * windowIndicatorMean X s t (ys i) ω))

/-- **The linearization remainder**, vectorized: the `i`-th coordinate is
`√|s| · R_s(x_i,y_i)` with `R_s(x,y) = (F̂_s(x) − F(x))(Ĝ_{s,t}(y) − G(y))`. -/
noncomputable def windowRemainderVector (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (xs ys Fs Gs : ι → ℝ) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm
    (fun i => Real.sqrt (s.card : ℝ)
      * ((windowIndicatorMean X s 0 (xs i) ω - Fs i)
        * (windowIndicatorMean X s t (ys i) ω - Gs i)))

/-- **The `(i,j)` window covariance**:
$$\Sigma_s(i,j) = \frac{1}{|s|}\sum_{a\in s}\sum_{b\in s}
  \int \psi_{a,x_i,y_i}\,\psi_{b,x_j,y_j}\,\mathrm d\mu.$$
Under the lag-`t` independence null each `ψ` is centered
(`integral_linearizedTerm_eq_indicatorCov`), so this is exactly the `(i,j)` covariance of
`windowLinearizedVector` — see `covariance_windowLinearizedVector`. -/
noncomputable def windowCovariance (μ : Measure Ω) (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (x₁ y₁ x₂ y₂ : ℝ) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ a ∈ s, ∑ b ∈ s,
    ∫ ω, linearizedTerm μ X a t x₁ y₁ ω * linearizedTerm μ X b t x₂ y₂ ω ∂μ

/-- **Normalization bridge: the brief's `(√|s|)⁻¹` versus this file's `√|s|`.** *If `H, F, G`
are the window **sums** of the joint and marginal indicators and `n = |s|`, then the brief's
normalization of the sum-form discrepancy equals the average-form `√|s| · (Ĥ − F̂Ĝ)` with
`Ĥ = H/n`, `F̂ = F/n`, `Ĝ = G/n`:*
$$(\sqrt n)^{-1}\Bigl(H - \frac{FG}{n}\Bigr)
  = \sqrt n\Bigl(\frac{H}{n} - \frac{F}{n}\cdot\frac{G}{n}\Bigr).$$
Pure algebra. -/
theorem sqrt_inv_mul_windowSum_discrepancy_eq
    (s : Finset (ℤ × ℤ)) (hs : s.Nonempty) (H F G : ℝ) :
    (Real.sqrt (s.card : ℝ))⁻¹ * (H - F * G / (s.card : ℝ))
      = Real.sqrt (s.card : ℝ)
          * (H / (s.card : ℝ) - F / (s.card : ℝ) * (G / (s.card : ℝ))) := by
  have hn : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  field_simp
  rw [Real.sq_sqrt hn.le]

@[simp]
theorem windowLinearizedVector_apply (μ : Measure Ω) (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (xs ys : ι → ℝ) (ω : Ω) (i : ι) :
    windowLinearizedVector μ X s t xs ys ω i
      = (Real.sqrt (s.card : ℝ))⁻¹
        * ∑ a ∈ s, linearizedTerm μ X a t (xs i) (ys i) ω := rfl

@[simp]
theorem windowDiscrepancyVector_apply (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (xs ys : ι → ℝ) (ω : Ω) (i : ι) :
    windowDiscrepancyVector X s t xs ys ω i
      = Real.sqrt (s.card : ℝ)
        * (windowJointIndicatorMean X s t (xs i) (ys i) ω
          - windowIndicatorMean X s 0 (xs i) ω * windowIndicatorMean X s t (ys i) ω) := rfl

@[simp]
theorem windowRemainderVector_apply (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (xs ys Fs Gs : ι → ℝ) (ω : Ω) (i : ι) :
    windowRemainderVector X s t xs ys Fs Gs ω i
      = Real.sqrt (s.card : ℝ)
        * ((windowIndicatorMean X s 0 (xs i) ω - Fs i)
          * (windowIndicatorMean X s t (ys i) ω - Gs i)) := rfl

end VectorDefinitions

section Linearization

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type*} [Fintype ι]

/-- **Exact algebraic scalar bridge.** *For a nonempty window `s`, under stationarity of the
two marginals across `s`,*
$$\sqrt{|s|}\Bigl(\widehat H_{s,t}(x,y)-\widehat F_s(x)\widehat G_{s,t}(y)\Bigr)
  = \frac{1}{\sqrt{|s|}}\sum_{a\in s}\psi_{a,x,y}
    - \sqrt{|s|}\,R_s(x,y),$$
*the `√|s|`-normalized form of `windowSum_discrepancy_eq_linearizedTerm_sum`.* Pure
algebra: multiply the exact identity by `√|s|` and use `√|s|·|s|⁻¹ = (√|s|)⁻¹`. -/
theorem sqrt_card_mul_windowDiscrepancy_eq
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty) (t : ℤ × ℤ)
    (x y F_x F_y : ℝ)
    (hFx : ∀ a ∈ s, μ.real {ω' | X a ω' ≤ x} = F_x)
    (hFy : ∀ a ∈ s, μ.real {ω' | X (a + t) ω' ≤ y} = F_y) (ω : Ω) :
    Real.sqrt (s.card : ℝ)
        * (windowJointIndicatorMean X s t x y ω
          - windowIndicatorMean X s 0 x ω * windowIndicatorMean X s t y ω)
      = (Real.sqrt (s.card : ℝ))⁻¹ * ∑ a ∈ s, linearizedTerm μ X a t x y ω
        - Real.sqrt (s.card : ℝ)
          * ((windowIndicatorMean X s 0 x ω - F_x) * (windowIndicatorMean X s t y ω - F_y)) := by
  have hn : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hsq : Real.sqrt (s.card : ℝ) * Real.sqrt (s.card : ℝ) = (s.card : ℝ) :=
    Real.mul_self_sqrt hn.le
  have hsqrt_ne : Real.sqrt (s.card : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hcoef : Real.sqrt (s.card : ℝ) * (s.card : ℝ)⁻¹ = (Real.sqrt (s.card : ℝ))⁻¹ := by
    nth_rewrite 2 [hsq.symm]
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  have hstep : Real.sqrt (s.card : ℝ) * ((s.card : ℝ)⁻¹
        * ∑ a ∈ s, linearizedTerm μ X a t x y ω)
      = (Real.sqrt (s.card : ℝ))⁻¹ * ∑ a ∈ s, linearizedTerm μ X a t x y ω := by
    rw [← mul_assoc, hcoef]
  have hmain := windowSum_discrepancy_eq_linearizedTerm_sum X s hs t x y F_x F_y hFx hFy ω
  calc Real.sqrt (s.card : ℝ)
        * (windowJointIndicatorMean X s t x y ω
          - windowIndicatorMean X s 0 x ω * windowIndicatorMean X s t y ω)
      = Real.sqrt (s.card : ℝ)
          * ((s.card : ℝ)⁻¹ * ∑ a ∈ s, linearizedTerm μ X a t x y ω
            - (windowIndicatorMean X s 0 x ω - F_x) * (windowIndicatorMean X s t y ω - F_y)) := by
        rw [hmain]
    _ = Real.sqrt (s.card : ℝ) * ((s.card : ℝ)⁻¹ * ∑ a ∈ s, linearizedTerm μ X a t x y ω)
          - Real.sqrt (s.card : ℝ)
            * ((windowIndicatorMean X s 0 x ω - F_x) * (windowIndicatorMean X s t y ω - F_y)) := by
        ring
    _ = (Real.sqrt (s.card : ℝ))⁻¹ * ∑ a ∈ s, linearizedTerm μ X a t x y ω
          - Real.sqrt (s.card : ℝ)
            * ((windowIndicatorMean X s 0 x ω - F_x) * (windowIndicatorMean X s t y ω - F_y)) := by
        rw [hstep]

/-- **The exact vector linearization identity.** *Under stationarity of the two marginals
across `s`, the normalized discrepancy vector is the normalized linearized vector minus the
normalized remainder vector:*
`windowDiscrepancyVector = windowLinearizedVector − windowRemainderVector`,
coordinatewise, exactly, with no asymptotics. -/
theorem windowDiscrepancyVector_eq_linearized_sub_remainder
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty) (t : ℤ × ℤ)
    (xs ys Fs Gs : ι → ℝ)
    (hFx : ∀ i a, a ∈ s → μ.real {ω' | X a ω' ≤ xs i} = Fs i)
    (hFy : ∀ i a, a ∈ s → μ.real {ω' | X (a + t) ω' ≤ ys i} = Gs i) (ω : Ω) :
    windowDiscrepancyVector X s t xs ys ω
      = windowLinearizedVector μ X s t xs ys ω
        - windowRemainderVector X s t xs ys Fs Gs ω := by
  ext i
  rw [windowDiscrepancyVector_apply, PiLp.sub_apply, windowLinearizedVector_apply,
    windowRemainderVector_apply]
  exact sqrt_card_mul_windowDiscrepancy_eq X s hs t (xs i) (ys i) (Fs i) (Gs i)
    (fun a ha => hFx i a ha) (fun a ha => hFy i a ha) ω

end Linearization

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type*} [Fintype ι]

/-- **Coordinate measurability of the normalized window sum.** -/
theorem measurable_windowLinearizedVector (X : (ℤ × ℤ) → Ω → ℝ)
    (hXm : ∀ a, Measurable (X a)) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (xs ys : ι → ℝ) :
    Measurable (windowLinearizedVector μ X s t xs ys) := by
  unfold windowLinearizedVector
  refine (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp ?_
  apply Measurable.of_eval
  intro i
  apply Measurable.const_mul
  exact Finset.measurable_sum s
    (fun a _ => measurable_linearizedTerm X a t (xs i) (ys i) (hXm a) (hXm (a + t)))

/-- **Measurability of the window-averaged joint empirical CDF** (the two-leg indicator
product), for later use in the measurability of `windowDiscrepancyVector`. -/
theorem measurable_windowJointIndicatorMean (X : (ℤ × ℤ) → Ω → ℝ)
    (hXm : ∀ a, Measurable (X a)) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (x y : ℝ) :
    Measurable (windowJointIndicatorMean X s t x y) := by
  unfold windowJointIndicatorMean
  refine measurable_const.mul (Finset.measurable_sum s (fun a _ => ?_))
  exact (measurable_const.indicator (hXm a measurableSet_Iic)).mul
    (measurable_const.indicator (hXm (a + t) measurableSet_Iic))

/-- **Coordinate measurability of the normalized window discrepancy.** -/
theorem measurable_windowDiscrepancyVector (X : (ℤ × ℤ) → Ω → ℝ)
    (hXm : ∀ a, Measurable (X a)) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (xs ys : ι → ℝ) :
    Measurable (windowDiscrepancyVector X s t xs ys) := by
  unfold windowDiscrepancyVector
  refine (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp ?_
  apply Measurable.of_eval
  intro i
  apply Measurable.const_mul
  refine ((measurable_windowJointIndicatorMean X hXm s t (xs i) (ys i)).sub
    ((measurable_windowIndicatorMean X hXm s 0 (xs i)).mul
      (measurable_windowIndicatorMean X hXm s t (ys i))))

/-- **Measurability of the normalized remainder vector.** -/
theorem measurable_windowRemainderVector (X : (ℤ × ℤ) → Ω → ℝ)
    (hXm : ∀ a, Measurable (X a)) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ)
    (xs ys Fs Gs : ι → ℝ) :
    Measurable (windowRemainderVector X s t xs ys Fs Gs) := by
  unfold windowRemainderVector
  refine (EuclideanSpace.equiv ι ℝ).symm.continuous.measurable.comp ?_
  apply Measurable.of_eval
  intro i
  apply Measurable.const_mul
  exact ((measurable_windowIndicatorMean X hXm s 0 (xs i)).sub measurable_const).mul
    ((measurable_windowIndicatorMean X hXm s t (ys i)).sub measurable_const)

end Measurability

section RemainderNegligible

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **`√|s| · R_s(x,y) → 0` in probability** (`R_s = O_p(|s|⁻¹)`, hence `o_p(|s|⁻¹ᐟ²)`).

Uses the explicit Markov bound `measureReal_abs_remainder_ge_le` at the scaled threshold
`ε/√|s|`: the probability that `√|s| |R_s| ≥ ε` is at most
`C / (|s| · ε/√|s|) = C / (√|s| · ε)`, where
`C = √((1+32T_x)(1+32T_y))` is the mixing envelope of
`RemainderNegligibility.remainder_expectation_le`. As `|s_n| → ∞` this vanishes. -/
theorem tendstoInMeasure_sqrt_card_mul_remainder
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ a, Measurable (X a))
    (s : ℕ → Finset (ℤ × ℤ)) (hs : ∀ n, (s n).Nonempty)
    (hcard : Tendsto (fun n => ((s n).card : ℝ)) atTop atTop)
    (t : ℤ × ℤ) (x y F_x F_y : ℝ)
    (hFx : ∀ n a, a ∈ s n → μ.real {ω' | X a ω' ≤ x} = F_x)
    (hFy : ∀ n a, a ∈ s n → μ.real {ω' | X (a + t) ω' ≤ y} = F_y)
    (αx : ℕ → ℝ) (hαx0 : ∀ k, 0 ≤ αx k)
    (hαxsum : Summable (fun k : ℕ => (k : ℝ) * αx k))
    (hmixx : ∀ n a, a ∈ s n → ∀ b, b ∈ s n → a ≠ b →
      @alphaMixCoef Ω m0 μ (fieldSigma X ({a} : Set (ℤ × ℤ)))
        (fieldSigma X ({b} : Set (ℤ × ℤ))) ≤ αx (distInf a b))
    (αy : ℕ → ℝ) (hαy0 : ∀ k, 0 ≤ αy k)
    (hαysum : Summable (fun k : ℕ => (k : ℝ) * αy k))
    (hmixy : ∀ n a, a ∈ s n → ∀ b, b ∈ s n → a ≠ b →
      @alphaMixCoef Ω m0 μ (fieldSigma X ({a + t} : Set (ℤ × ℤ)))
        (fieldSigma X ({b + t} : Set (ℤ × ℤ))) ≤ αy (distInf a b)) :
    TendstoInMeasure μ (fun n ω => Real.sqrt ((s n).card : ℝ)
      * ((windowIndicatorMean X (s n) 0 x ω - F_x)
        * (windowIndicatorMean X (s n) t y ω - F_y))) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  set C : ℝ := Real.sqrt ((1 + 32 * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * αx k else 0))
    * (1 + 32 * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * αy k else 0))) with hCdef
  have hbound : ∀ n, μ.real {ω | ε ≤ ‖Real.sqrt ((s n).card : ℝ)
      * ((windowIndicatorMean X (s n) 0 x ω - F_x)
        * (windowIndicatorMean X (s n) t y ω - F_y)) - 0‖}
      ≤ C / (Real.sqrt ((s n).card : ℝ) * ε) := by
    intro n
    have hn : (0 : ℝ) < ((s n).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (hs n)
    have hcpos : (0 : ℝ) < Real.sqrt ((s n).card : ℝ) := Real.sqrt_pos.mpr hn
    have hcne : Real.sqrt ((s n).card : ℝ) ≠ 0 := hcpos.ne'
    have hset : {ω | ε ≤ ‖Real.sqrt ((s n).card : ℝ)
        * ((windowIndicatorMean X (s n) 0 x ω - F_x)
          * (windowIndicatorMean X (s n) t y ω - F_y)) - 0‖}
        = {ω | ε / Real.sqrt ((s n).card : ℝ)
          ≤ |(windowIndicatorMean X (s n) 0 x ω - F_x)
            * (windowIndicatorMean X (s n) t y ω - F_y)|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos hcpos]
      rw [div_le_iff₀ hcpos]
      constructor <;> intro h <;> linarith
    rw [hset]
    have hmarkov := measureReal_abs_remainder_ge_le X hXm (s n) (hs n) t x y F_x F_y
      (hFx n) (hFy n) αx hαx0 hαxsum (hmixx n) αy hαy0 hαysum (hmixy n)
      (div_pos hε hcpos)
    have hsqrt_div : ((s n).card : ℝ) / Real.sqrt ((s n).card : ℝ)
        = Real.sqrt ((s n).card : ℝ) := by
      rw [div_eq_iff hcne]
      exact (Real.mul_self_sqrt hn.le).symm
    have harg : ((s n).card : ℝ) * (ε / Real.sqrt ((s n).card : ℝ))
        = Real.sqrt ((s n).card : ℝ) * ε := by
      rw [show ((s n).card : ℝ) * (ε / Real.sqrt ((s n).card : ℝ))
            = (((s n).card : ℝ) / Real.sqrt ((s n).card : ℝ)) * ε by ring,
        hsqrt_div]
    rw [harg] at hmarkov
    exact hmarkov
  refine squeeze_zero (fun n => measureReal_nonneg) hbound ?_
  have hsqrt : Tendsto (fun n => Real.sqrt ((s n).card : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hcard
  have hden : Tendsto (fun n => Real.sqrt ((s n).card : ℝ) * ε) atTop atTop :=
    hsqrt.atTop_mul_const hε
  exact hden.const_div_atTop C

end RemainderNegligible

section VectorRemainder

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type*} [Fintype ι]

/-- **Coordinatewise convergence in measure implies vector convergence in measure** for
`ℝ^ι`-valued random vectors. Finite union bound: `‖x‖ ≤ ∑ i |x i|`, so
`{ε ≤ ‖v_n‖} ⊆ ⋃_i {ε/|ι| ≤ |v_n i|}`, and a finite union has measure at most the sum of
the coordinate measures (`measureReal_iUnion_fintype_le`). -/
theorem tendstoInMeasure_euclideanSpace_of_forall_coordinate
    {v : ℕ → Ω → EuclideanSpace ℝ ι}
    (h : ∀ i, TendstoInMeasure μ (fun n ω => v n ω i) atTop 0) :
    TendstoInMeasure μ v atTop 0 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- Empty index set: every `ℝ^ι`-vector is zero.
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    have hzero : ∀ (n : ℕ) (ω : Ω), v n ω = 0 := by
      intro n ω
      ext i
      exact isEmptyElim i
    have hz : ∀ n, μ.real {ω | ε ≤ ‖v n ω - 0‖} = 0 := by
      intro n
      have hset : {ω | ε ≤ ‖v n ω - 0‖} = ∅ := by
        ext ω
        have h0 : ‖v n ω - 0‖ = 0 := by rw [hzero n ω]; simp
        rw [Set.mem_ofPred_eq, h0, Set.mem_empty_iff_false, iff_false, not_le]
        exact hε
      rw [hset, measureReal_empty]
    exact squeeze_zero (g := fun _ : ℕ => (0 : ℝ)) (fun n => measureReal_nonneg)
      (fun n => le_of_eq (hz n)) tendsto_const_nhds
  · -- Nonempty index set: `k = |ι| ≥ 1`.
    have hkpos : 0 < Fintype.card ι := Fintype.card_pos
    set k : ℝ := (Fintype.card ι : ℝ) with hk
    have hk0 : 0 < k := by rw [hk]; exact_mod_cast hkpos
    have hkne : k ≠ 0 := hk0.ne'
    -- norm bounded by the coordinate ℓ¹-norm
    have hnorm_le : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ ∑ i, |x i| := by
      intro x
      rw [EuclideanSpace.norm_eq]
      calc √(∑ i, ‖x i‖ ^ 2) ≤ √((∑ i, |x i|) ^ 2) := by
            apply Real.sqrt_le_sqrt
            simpa [Real.norm_eq_abs, sq_abs] using
              Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
                (f := fun i : ι => |x i|) (fun i _ => abs_nonneg _)
        _ = ∑ i, |x i| := Real.sqrt_sq (Finset.sum_nonneg (fun i _ => abs_nonneg _))
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    have hεk : 0 < ε / k := div_pos hε hk0
    have hcoord : ∀ i : ι,
        Tendsto (fun n => μ.real {ω | ε / k ≤ |v n ω i|}) atTop (𝓝 0) := by
      intro i
      have hi := (tendstoInMeasure_iff_measureReal_norm.mp (h i)) (ε / k) hεk
      simpa [Real.norm_eq_abs] using hi
    have hbound : ∀ n, μ.real {ω | ε ≤ ‖v n ω - 0‖}
        ≤ ∑ i, μ.real {ω | ε / k ≤ |v n ω i|} := by
      intro n
      have hsub : {ω | ε ≤ ‖v n ω - 0‖} ⊆ ⋃ i, {ω | ε / k ≤ |v n ω i|} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, sub_zero] at hω
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        by_contra hcon
        push Not at hcon
        have hlt : ∑ i : ι, |v n ω i| < ∑ _i : ι, ε / k := by
          apply Finset.sum_lt_sum
          · intro i _
            exact le_of_lt (hcon i)
          · exact ⟨Classical.arbitrary ι, Finset.mem_univ _, hcon (Classical.arbitrary ι)⟩
        have hsumconst : ∑ _i : ι, ε / k = k * (ε / k) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hk]
        have hkε : k * (ε / k) = ε := by
          calc k * (ε / k) = k * (ε * k⁻¹) := by rw [div_eq_mul_inv]
            _ = (k * k⁻¹) * ε := by ring
            _ = ε := by rw [mul_inv_cancel₀ hkne, one_mul]
        have := hnorm_le (v n ω)
        rw [hsumconst, hkε] at hlt
        linarith
      calc μ.real {ω | ε ≤ ‖v n ω - 0‖}
          ≤ μ.real (⋃ i, {ω | ε / k ≤ |v n ω i|}) :=
            measureReal_mono hsub (measure_ne_top μ _)
        _ ≤ ∑ i, μ.real {ω | ε / k ≤ |v n ω i|} := measureReal_iUnion_fintype_le _
    refine squeeze_zero (fun n => measureReal_nonneg) hbound ?_
    have hsum : Tendsto (fun n => ∑ i, μ.real {ω | ε / k ≤ |v n ω i|}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun i _ => hcoord i)
    exact hsum

/-- **Coordinatewise `√|s_n| R_{s_n} = o_p(1)` gives the vector statement.** The `i`-th
coordinate of `windowRemainderVector` is exactly `tendstoInMeasure_sqrt_card_mul_remainder`'s
scalar function, so the finite-coordinate union bound
(`tendstoInMeasure_euclideanSpace_of_forall_coordinate`) applies. -/
theorem tendstoInMeasure_windowRemainderVector
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ a, Measurable (X a))
    (s : ℕ → Finset (ℤ × ℤ)) (hs : ∀ n, (s n).Nonempty)
    (hcard : Tendsto (fun n => ((s n).card : ℝ)) atTop atTop)
    (t : ℤ × ℤ) (xs ys Fs Gs : ι → ℝ)
    (hFx : ∀ i n a, a ∈ s n → μ.real {ω' | X a ω' ≤ xs i} = Fs i)
    (hFy : ∀ i n a, a ∈ s n → μ.real {ω' | X (a + t) ω' ≤ ys i} = Gs i)
    (αx : ℕ → ℝ) (hαx0 : ∀ k, 0 ≤ αx k)
    (hαxsum : Summable (fun k : ℕ => (k : ℝ) * αx k))
    (hmixx : ∀ n a, a ∈ s n → ∀ b, b ∈ s n → a ≠ b →
      @alphaMixCoef Ω m0 μ (fieldSigma X ({a} : Set (ℤ × ℤ)))
        (fieldSigma X ({b} : Set (ℤ × ℤ))) ≤ αx (distInf a b))
    (αy : ℕ → ℝ) (hαy0 : ∀ k, 0 ≤ αy k)
    (hαysum : Summable (fun k : ℕ => (k : ℝ) * αy k))
    (hmixy : ∀ n a, a ∈ s n → ∀ b, b ∈ s n → a ≠ b →
      @alphaMixCoef Ω m0 μ (fieldSigma X ({a + t} : Set (ℤ × ℤ)))
        (fieldSigma X ({b + t} : Set (ℤ × ℤ))) ≤ αy (distInf a b)) :
    TendstoInMeasure μ (fun n ω => windowRemainderVector X (s n) t xs ys Fs Gs ω) atTop 0 := by
  apply tendstoInMeasure_euclideanSpace_of_forall_coordinate
    (v := fun n ω => windowRemainderVector X (s n) t xs ys Fs Gs ω)
  intro i
  have hscalar := tendstoInMeasure_sqrt_card_mul_remainder X hXm s hs hcard t
    (xs i) (ys i) (Fs i) (Gs i)
    (fun n a ha => hFx i n a ha) (fun n a ha => hFy i n a ha)
    αx hαx0 hαxsum hmixx αy hαy0 hαysum hmixy
  have hfun : (fun n ω => windowRemainderVector X (s n) t xs ys Fs Gs ω i)
      = (fun n ω => Real.sqrt ((s n).card : ℝ)
          * ((windowIndicatorMean X (s n) 0 (xs i) ω - Fs i)
            * (windowIndicatorMean X (s n) t (ys i) ω - Gs i))) := by
    funext n ω
    exact windowRemainderVector_apply X (s n) t xs ys Fs Gs ω i
  rw [hfun]
  exact hscalar

end VectorRemainder

section CovarianceIdentification

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type*} [Fintype ι]

/-- **`L²`-membership of a linearized site term** (bounded by `1`). -/
theorem memLp_linearizedTerm (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ a, Measurable (X a))
    (a t : ℤ × ℤ) (x y : ℝ) :
    MemLp (linearizedTerm μ X a t x y) 2 μ := by
  apply MemLp.of_bound (C := 1)
  · exact (measurable_linearizedTerm X a t x y (hXm a) (hXm (a + t))).aestronglyMeasurable
  · filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact abs_linearizedTerm_le_one X a t x y ω

/-- **The finite-`n` covariance identification (scalar form).** *Under the lag-`t`
independence null (which makes each `ψ` exactly centered via
`integral_linearizedTerm_eq_indicatorCov`),*
$$\operatorname{cov}\Bigl(\frac{1}{\sqrt{|s|}}\sum_{a\in s}\psi_{a,x_1,y_1},
  \frac{1}{\sqrt{|s|}}\sum_{b\in s}\psi_{b,x_2,y_2}\Bigr)
  = \frac{1}{|s|}\sum_{a\in s}\sum_{b\in s}
    \int \psi_{a,x_1,y_1}\,\psi_{b,x_2,y_2}\,\mathrm d\mu
  = \Sigma_s(x_1,y_1;x_2,y_2).$$
Proof: pull out the two `(√|s|)⁻¹` factors
(`covariance_const_mul_left/right`), expand the covariance of the two finite sums
(`covariance_fun_sum_fun_sum'`), use `covariance_eq_sub` termwise and kill the two means. -/
theorem covariance_windowLinearized_sum
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ a, Measurable (X a)) (s : Finset (ℤ × ℤ))
    (t : ℤ × ℤ) (x₁ y₁ x₂ y₂ : ℝ)
    (hindep₁ : ∀ a ∈ s,
      indicatorCov μ {ω' | X a ω' ≤ x₁} {ω' | X (a + t) ω' ≤ y₁} = 0)
    (hindep₂ : ∀ b ∈ s,
      indicatorCov μ {ω' | X b ω' ≤ x₂} {ω' | X (b + t) ω' ≤ y₂} = 0) :
    cov[fun ω => (Real.sqrt (s.card : ℝ))⁻¹
          * ∑ a ∈ s, linearizedTerm μ X a t x₁ y₁ ω,
        fun ω => (Real.sqrt (s.card : ℝ))⁻¹
          * ∑ b ∈ s, linearizedTerm μ X b t x₂ y₂ ω; μ]
      = windowCovariance μ X s t x₁ y₁ x₂ y₂ := by
  set c : ℝ := (Real.sqrt (s.card : ℝ))⁻¹ with hc
  have hmem₁ : ∀ a ∈ s, MemLp (linearizedTerm μ X a t x₁ y₁) 2 μ :=
    fun a _ => memLp_linearizedTerm X hXm a t x₁ y₁
  have hmem₂ : ∀ b ∈ s, MemLp (linearizedTerm μ X b t x₂ y₂) 2 μ :=
    fun b _ => memLp_linearizedTerm X hXm b t x₂ y₂
  have hzero₁ : ∀ a ∈ s, ∫ ω, linearizedTerm μ X a t x₁ y₁ ω ∂μ = 0 := by
    intro a ha
    rw [integral_linearizedTerm_eq_indicatorCov X a t x₁ y₁ (hXm a) (hXm (a + t))]
    exact hindep₁ a ha
  have hzero₂ : ∀ b ∈ s, ∫ ω, linearizedTerm μ X b t x₂ y₂ ω ∂μ = 0 := by
    intro b hb
    rw [integral_linearizedTerm_eq_indicatorCov X b t x₂ y₂ (hXm b) (hXm (b + t))]
    exact hindep₂ b hb
  have hc2 : c * c = (s.card : ℝ)⁻¹ := by
    rw [hc, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg s.card)]
  calc cov[fun ω => c * ∑ a ∈ s, linearizedTerm μ X a t x₁ y₁ ω,
        fun ω => c * ∑ b ∈ s, linearizedTerm μ X b t x₂ y₂ ω; μ]
      = c * c * cov[fun ω => ∑ a ∈ s, linearizedTerm μ X a t x₁ y₁ ω,
          fun ω => ∑ b ∈ s, linearizedTerm μ X b t x₂ y₂ ω; μ] := by
        rw [covariance_const_mul_left, covariance_const_mul_right]
        ring
    _ = c * c * ∑ a ∈ s, ∑ b ∈ s,
          cov[linearizedTerm μ X a t x₁ y₁, linearizedTerm μ X b t x₂ y₂; μ] := by
        rw [covariance_fun_sum_fun_sum' (s := s) (t := s) hmem₁ hmem₂]
    _ = c * c * ∑ a ∈ s, ∑ b ∈ s,
          ∫ ω, linearizedTerm μ X a t x₁ y₁ ω
            * linearizedTerm μ X b t x₂ y₂ ω ∂μ := by
        congr 1
        apply Finset.sum_congr rfl
        intro a ha
        apply Finset.sum_congr rfl
        intro b hb
        rw [covariance_eq_sub (hmem₁ a ha) (hmem₂ b hb), hzero₁ a ha, hzero₂ b hb]
        simp
    _ = windowCovariance μ X s t x₁ y₁ x₂ y₂ := by
        unfold windowCovariance
        rw [hc2]

/-- **The finite-`n` covariance identification (vector form)**: the `(i,j)` covariance of the
normalized window-sum vector equals the window covariance at the corresponding threshold
pairs. -/
theorem covariance_windowLinearizedVector
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ a, Measurable (X a)) (s : Finset (ℤ × ℤ))
    (t : ℤ × ℤ) (xs ys : ι → ℝ)
    (hindep : ∀ i a, a ∈ s →
      indicatorCov μ {ω' | X a ω' ≤ xs i} {ω' | X (a + t) ω' ≤ ys i} = 0)
    (i j : ι) :
    cov[fun ω => windowLinearizedVector μ X s t xs ys ω i,
        fun ω => windowLinearizedVector μ X s t xs ys ω j; μ]
      = windowCovariance μ X s t (xs i) (ys i) (xs j) (ys j) := by
  have h := covariance_windowLinearized_sum X hXm s t (xs i) (ys i) (xs j) (ys j)
    (fun a ha => hindep i a ha) (fun b hb => hindep j b hb)
  simpa using h

end CovarianceIdentification

section DirectionalCLT

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The law of the normalized window-sum vector `windowLinearizedVector`. -/
noncomputable def windowLinearizedLaw (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (xs ys : ι → ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ ι) :=
  ⟨μ.map (windowLinearizedVector μ X s t xs ys), inferInstance⟩

/-- The law of the normalized window discrepancy vector `windowDiscrepancyVector`. -/
noncomputable def windowDiscrepancyLaw (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (xs ys : ι → ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ ι) :=
  ⟨μ.map (windowDiscrepancyVector X s t xs ys), inferInstance⟩

/-- **The missing scalar CLT, isolated as a named proposition.**

For every direction `u ∈ ℝ^ι`, the `u`-projection of the normalized window sum converges to
`N(0, uᵀΣu)`:
$$\Bigl\langle \frac{1}{\sqrt{|s_n|}}\sum_{a\in s_n}\psi_{a,x_i,y_i},\ u\Bigr\rangle
  \ \Rightarrow\ N\bigl(0,\ u^\top\Sigma u\bigr).$$
By `inner_windowLinearizedVector` the projection is
`(∑_{i} u_i ∑_{a ∈ s_n} ψ_{a,x_i,y_i}) / √|s_n|`, i.e. exactly a scalar CLT for the
bounded finite-range field `a ↦ ∑_i u_i ψ_{a,x_i,y_i}` at the common scale `√|s_n|`.

*This is the one statement the repository does not yet prove from the α-mixing hypothesis
alone.* `windowDirectionalCLT_of_scaled_scalar_laws` below derives it from the rescaled
scalar CLT per direction — the conclusion of `bounded_finite_range_clt` — once the block
schedule, its four rate conditions and the exact variance identity are supplied;
`windowDiscrepancy_tendsto_multivariateGaussian` consumes it to produce the
finite-dimensional convergence of the discrepancy. It is a genuine mathematical
proposition (a `∀`-statement over directions of a `Tendsto` of actual laws, not an opaque
`Prop` field), so it cannot be discharged by `True`. -/
def WindowDirectionalCLT (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ)
    (s : ℕ → Finset (ℤ × ℤ)) (t : ℤ × ℤ) (xs ys : ι → ℝ) (S : Matrix ι ι ℝ) : Prop :=
  ∀ u : EuclideanSpace ℝ ι,
    Tendsto (fun n => (windowLinearizedLaw μ X (s n) t xs ys).map (fun x => ⟪x, u⟫))
      atTop (𝓝 (⟨gaussianReal 0 (u ⬝ᵥ S *ᵥ u).toNNReal, inferInstance⟩ :
        ProbabilityMeasure ℝ))

/-- **The projection identity behind `WindowDirectionalCLT`**:
`⟪windowLinearizedVector, u⟫ = ∑ i, u i * (√|s|)⁻¹ ∑_{a∈s} ψ_{a,x_i,y_i}`. -/
theorem inner_windowLinearizedVector (μ : Measure Ω) (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (xs ys : ι → ℝ)
    (u : EuclideanSpace ℝ ι) (ω : Ω) :
    ⟪windowLinearizedVector μ X s t xs ys ω, u⟫
      = ∑ i, u i * ((Real.sqrt (s.card : ℝ))⁻¹
          * ∑ a ∈ s, linearizedTerm μ X a t (xs i) (ys i) ω) := by
  rw [PiLp.inner_apply]
  simp [windowLinearizedVector_apply]

/-- **Cramér–Wold assembly.** *If every directional projection of the normalized window sum
converges to `N(0, uᵀSu)` (`WindowDirectionalCLT`) and `S` is positive semidefinite, then the
law of the normalized window-sum vector converges weakly to `multivariateGaussian 0 S`.*
One-line instantiation of `CramerWold.tendsto_multivariateGaussian_of_forall_map_inner`. -/
theorem tendsto_multivariateGaussian_windowLinearized
    (X : (ℤ × ℤ) → Ω → ℝ) (s : ℕ → Finset (ℤ × ℤ)) (t : ℤ × ℤ) (xs ys : ι → ℝ)
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (hdir : WindowDirectionalCLT μ X s t xs ys S) :
    Tendsto (fun n => windowLinearizedLaw μ X (s n) t xs ys) atTop
      (𝓝 (⟨multivariateGaussian 0 S, inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ ι))) := by
  have hdir' : ∀ u : EuclideanSpace ℝ ι,
      Tendsto (fun n => (windowLinearizedLaw μ X (s n) t xs ys).map (fun x => ⟪x, u⟫))
        atTop (𝓝 (⟨gaussianReal 0 (u ⬝ᵥ S *ᵥ u).toNNReal, inferInstance⟩ :
          ProbabilityMeasure ℝ)) := hdir
  exact tendsto_multivariateGaussian_of_forall_map_inner hS _ hdir'

/-- **Finite-dimensional convergence of the lag-`t` window discrepancy process**
(the target statement, in conditional form).

Let `ι` be a finite set of threshold pairs `(x_i, y_i)`, `s_n` a growing window with
`|s_n| → ∞`, and suppose
* the two marginals are stationary across each window (`hFx`, `hFy`);
* the two marginal indicator fields are α-mixing over each window with summable weights
  `k α_x(k)`, `k α_y(k)` (`hαxsum`, `hαysum`, `hmixx`, `hmixy`) — the exact inputs of the
  `O_p(1/|s|)` remainder bound;
* `S` is positive semidefinite and the directional CLT `WindowDirectionalCLT` holds.

Then
$$\Bigl(\sqrt{|s_n|}\bigl(\widehat H_{s_n,t}(x_i,y_i)-\widehat F_{s_n}(x_i)
  \widehat G_{s_n,t}(y_i)\bigr)\Bigr)_{i\in\iota}
  \ \Longrightarrow\ N(0,\Sigma).$$
Proof route: exact linearization
(`windowDiscrepancyVector_eq_linearized_sub_remainder`), `√|s_n| R_{s_n} → 0` in
probability (`tendstoInMeasure_windowRemainderVector`), Cramér–Wold on the linearized vector
(`tendsto_multivariateGaussian_windowLinearized`), and Slutsky
(`tendstoInDistribution_of_tendstoInMeasure_sub`). -/
theorem windowDiscrepancy_tendsto_multivariateGaussian
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ a, Measurable (X a))
    (s : ℕ → Finset (ℤ × ℤ)) (hs : ∀ n, (s n).Nonempty)
    (hcard : Tendsto (fun n => ((s n).card : ℝ)) atTop atTop)
    (t : ℤ × ℤ) (xs ys Fs Gs : ι → ℝ)
    (hFx : ∀ i n a, a ∈ s n → μ.real {ω' | X a ω' ≤ xs i} = Fs i)
    (hFy : ∀ i n a, a ∈ s n → μ.real {ω' | X (a + t) ω' ≤ ys i} = Gs i)
    (αx : ℕ → ℝ) (hαx0 : ∀ k, 0 ≤ αx k)
    (hαxsum : Summable (fun k : ℕ => (k : ℝ) * αx k))
    (hmixx : ∀ n a, a ∈ s n → ∀ b, b ∈ s n → a ≠ b →
      @alphaMixCoef Ω _ μ (fieldSigma X ({a} : Set (ℤ × ℤ)))
        (fieldSigma X ({b} : Set (ℤ × ℤ))) ≤ αx (distInf a b))
    (αy : ℕ → ℝ) (hαy0 : ∀ k, 0 ≤ αy k)
    (hαysum : Summable (fun k : ℕ => (k : ℝ) * αy k))
    (hmixy : ∀ n a, a ∈ s n → ∀ b, b ∈ s n → a ≠ b →
      @alphaMixCoef Ω _ μ (fieldSigma X ({a + t} : Set (ℤ × ℤ)))
        (fieldSigma X ({b + t} : Set (ℤ × ℤ))) ≤ αy (distInf a b))
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef)
    (hdir : WindowDirectionalCLT μ X s t xs ys S) :
    Tendsto (fun n => windowDiscrepancyLaw μ X (s n) t xs ys) atTop
      (𝓝 (⟨multivariateGaussian 0 S, inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ ι))) := by
  have hlin := tendsto_multivariateGaussian_windowLinearized X s t xs ys S hS hdir
  have htid : TendstoInDistribution
      (fun n ω => windowLinearizedVector μ X (s n) t xs ys ω) atTop
      (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (fun _ => μ)
      (multivariateGaussian 0 S) :=
    ⟨fun n => (measurable_windowLinearizedVector X hXm (s n) t xs ys).aemeasurable,
      aemeasurable_id, by simpa [windowLinearizedLaw, Measure.map_id] using hlin⟩
  have hrem := tendstoInMeasure_windowRemainderVector X hXm s hs hcard t xs ys Fs Gs
    hFx hFy αx hαx0 hαxsum hmixx αy hαy0 hαysum hmixy
  have hsub : TendstoInMeasure μ
      (fun n ω => windowDiscrepancyVector X (s n) t xs ys ω
        - windowLinearizedVector μ X (s n) t xs ys ω) atTop 0 := by
    have hneg : TendstoInMeasure μ
        (fun n ω => - windowRemainderVector X (s n) t xs ys Fs Gs ω) atTop 0 := by
      rw [tendstoInMeasure_iff_measureReal_norm] at hrem ⊢
      intro ε hε
      simpa [norm_neg] using hrem ε hε
    have hfun : (fun n ω => - windowRemainderVector X (s n) t xs ys Fs Gs ω)
        = (fun n ω => windowDiscrepancyVector X (s n) t xs ys ω
            - windowLinearizedVector μ X (s n) t xs ys ω) := by
      funext n ω
      have hid := windowDiscrepancyVector_eq_linearized_sub_remainder X (s n) (hs n) t xs ys
        Fs Gs (fun i a ha => hFx i n a ha) (fun i a ha => hFy i n a ha) ω
      rw [hid]
      abel
    rw [hfun] at hneg
    exact hneg
  have hmain := tendstoInDistribution_of_tendstoInMeasure_sub
    (X := fun n ω => windowLinearizedVector μ X (s n) t xs ys ω)
    (Y := fun n ω => windowDiscrepancyVector X (s n) t xs ys ω)
    (Z := id) htid hsub
    (fun n => (measurable_windowDiscrepancyVector X hXm (s n) t xs ys).aemeasurable)
  have := hmain.tendsto
  simpa [windowDiscrepancyLaw, Measure.map_id] using this

end DirectionalCLT

section LocalRange

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **`ψ_{a,x,y}` is measurable against the site-local σ-algebra
`fieldSigma X {a, a+t}`** (sharper than `measurable_linearizedTerm`, which gives only ambient
measurability). Same proof as `VarianceScaledMixingCovariance.measurable_fieldSigma_linearizedTermDiff`,
without the differencing. -/
theorem measurable_fieldSigma_linearizedTerm (X : (ℤ × ℤ) → Ω → ℝ) (a t : ℤ × ℤ)
    (x y : ℝ) :
    @Measurable Ω ℝ (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) _
      (linearizedTerm μ X a t x y) := by
  have hXa : @Measurable Ω ℝ (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) _ (X a) :=
    measurable_fieldSigma_apply X (Set.mem_insert _ _)
  have hXat : @Measurable Ω ℝ (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) _ (X (a + t)) :=
    measurable_fieldSigma_apply X (Set.mem_insert_of_mem _ rfl)
  show @Measurable Ω ℝ (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) _
    (fun ω => ({ω | X a ω ≤ x}.indicator (1 : Ω → ℝ) ω - μ.real {ω | X a ω ≤ x})
      * ({ω | X (a + t) ω ≤ y}.indicator (1 : Ω → ℝ) ω
        - μ.real {ω | X (a + t) ω ≤ y}))
  exact ((measurable_const.indicator (hXa measurableSet_Iic)).sub measurable_const).mul
    ((measurable_const.indicator (hXat measurableSet_Iic)).sub measurable_const)

/-- **Finite-range localization.** *If `a + t ∈ box a r`, then `ψ_{a,t,x,y}` is a measurable
functional of the field restricted to `box a r`:*
`comap ψ_{a,t,x,y} ≤ fieldSigma X (box a r)`. This is the `hYloc` interface of
`BoundedFunctoriality.bounded_finite_range_clt` at range `r` (for the trivial case of a
*bounded* field index, the range is supplied by `hbox`). -/
theorem comap_linearizedTerm_le_fieldSigma_box
    (X : (ℤ × ℤ) → Ω → ℝ) (a t : ℤ × ℤ) {r : ℕ}
    (hbox : a + t ∈ box a r) (x y : ℝ) :
    MeasurableSpace.comap (linearizedTerm μ X a t x y) inferInstance
      ≤ fieldSigma X (↑(box a r) : Set (ℤ × ℤ)) := by
  have hsub : ({a, a + t} : Set (ℤ × ℤ)) ⊆ (↑(box a r) : Set (ℤ × ℤ)) := by
    intro b hb
    rcases hb with rfl | rfl
    · rw [Finset.mem_coe, mem_box]
      simp [distInf]
    · rw [Finset.mem_coe]
      exact hbox
  calc MeasurableSpace.comap (linearizedTerm μ X a t x y) inferInstance
      ≤ fieldSigma X ({a, a + t} : Set (ℤ × ℤ)) :=
        measurable_iff_comap_le.mp (measurable_fieldSigma_linearizedTerm X a t x y)
    _ ≤ fieldSigma X (↑(box a r) : Set (ℤ × ℤ)) := fieldSigma_mono X hsub

end LocalRange

section ScalarToVector

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The rescaled scalar window law in direction `u`**:
the law of `(∑_a ∑_i u_i ψ_{a,x_i,y_i}) / √(|s| · uᵀΣu)`. This is exactly the object
`BoundedFunctoriality.bounded_finite_range_clt` produces for the bounded finite-range field
`a ↦ ∑_i u_i ψ_{a,x_i,y_i}` when run at `σ_n = √(|s_n| · uᵀΣu)`. -/
noncomputable def windowScalarLaw (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (xs ys : ι → ℝ)
    (u : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) : ProbabilityMeasure ℝ :=
  ⟨μ.map (fun ω =>
      (∑ a ∈ s, ∑ i, u i * linearizedTerm μ X a t (xs i) (ys i) ω)
        / Real.sqrt ((s.card : ℝ) * (u ⬝ᵥ S *ᵥ u))), inferInstance⟩

/-- **Scaling identity for the directional projection.** *For `ρ > 0` with
`ρ² = uᵀSu`,*
$$\Bigl\langle \frac{1}{\sqrt{|s|}}\sum_{a\in s}\psi_{a,x_i,y_i},\,u\Bigr\rangle
  = \frac{\sum_{a\in s}\sum_i u_i\,\psi_{a,x_i,y_i}}{\sqrt{|s|\cdot u^\top\Sigma u}}\cdot\rho.$$
This is the bridge between the *rescaled scalar* CLT (`bounded_finite_range_clt` output,
normalized by `√(|s|·uᵀΣu)`) and the *direction-fixed* normalization `√|s|` used by the
vector CLT. -/
theorem inner_windowLinearizedVector_eq_scaled_sum
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty) (t : ℤ × ℤ)
    (xs ys : ι → ℝ) (u : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ^ 2 = u ⬝ᵥ S *ᵥ u) (ω : Ω) :
    ⟪windowLinearizedVector μ X s t xs ys ω, u⟫
      = ((∑ a ∈ s, ∑ i, u i * linearizedTerm μ X a t (xs i) (ys i) ω)
          / Real.sqrt ((s.card : ℝ) * (u ⬝ᵥ S *ᵥ u))) * ρ := by
  have hnpos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hρeq : ρ = Real.sqrt (u ⬝ᵥ S *ᵥ u) := by
    rw [← hρ2, Real.sqrt_sq hρ0.le]
  have hsqrt : Real.sqrt ((s.card : ℝ) * (u ⬝ᵥ S *ᵥ u))
      = Real.sqrt (s.card : ℝ) * ρ := by
    rw [hρeq, Real.sqrt_mul hnpos.le]
  rw [inner_windowLinearizedVector]
  calc ∑ i, u i * ((Real.sqrt (s.card : ℝ))⁻¹
        * ∑ a ∈ s, linearizedTerm μ X a t (xs i) (ys i) ω)
      = (Real.sqrt (s.card : ℝ))⁻¹
          * ∑ i, u i * ∑ a ∈ s, linearizedTerm μ X a t (xs i) (ys i) ω := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = (Real.sqrt (s.card : ℝ))⁻¹
          * ∑ i, ∑ a ∈ s, u i * linearizedTerm μ X a t (xs i) (ys i) ω := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
    _ = (Real.sqrt (s.card : ℝ))⁻¹
          * ∑ a ∈ s, ∑ i, u i * linearizedTerm μ X a t (xs i) (ys i) ω := by
        rw [Finset.sum_comm]
    _ = ((∑ a ∈ s, ∑ i, u i * linearizedTerm μ X a t (xs i) (ys i) ω)
          / Real.sqrt ((s.card : ℝ) * (u ⬝ᵥ S *ᵥ u))) * ρ := by
        rw [hsqrt, div_eq_mul_inv, mul_inv]
        field_simp

/-- **Law identity for the directional projection.** The law of the `u`-projection of the
normalized window sum is the law of the rescaled scalar window sum. -/
theorem map_inner_windowLinearized_eq_scaled
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ a, Measurable (X a)) (s : Finset (ℤ × ℤ))
    (hs : s.Nonempty) (t : ℤ × ℤ) (xs ys : ι → ℝ) (u : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ ^ 2 = u ⬝ᵥ S *ᵥ u) :
    ProbabilityMeasure.map (windowLinearizedLaw μ X s t xs ys) (fun x => ⟪x, u⟫)
      = ProbabilityMeasure.map (windowScalarLaw μ X s t xs ys u S) (fun y => y * ρ) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (fun x => ⟪x, u⟫) (μ.map (windowLinearizedVector μ X s t xs ys))
      = Measure.map (fun y => y * ρ)
          (μ.map (fun ω =>
            (∑ a ∈ s, ∑ i, u i * linearizedTerm μ X a t (xs i) (ys i) ω)
              / Real.sqrt ((s.card : ℝ) * (u ⬝ᵥ S *ᵥ u))))
  rw [Measure.map_map (measurable_inner_right u)
    (measurable_windowLinearizedVector X hXm s t xs ys)]
  rw [Measure.map_map (by fun_prop : Measurable fun y : ℝ => y * ρ)
    (by
      apply Measurable.div_const
      exact Finset.measurable_sum s (fun a _ => Finset.measurable_sum Finset.univ
        (fun i _ => measurable_const.mul
          (measurable_linearizedTerm X a t (xs i) (ys i) (hXm a) (hXm (a + t))))))]
  rw [show ((fun x => ⟪x, u⟫) ∘ windowLinearizedVector μ X s t xs ys)
      = ((fun y => y * ρ) ∘ fun ω =>
          ((∑ a ∈ s, ∑ i, u i * linearizedTerm μ X a t (xs i) (ys i) ω)
            / Real.sqrt ((s.card : ℝ) * (u ⬝ᵥ S *ᵥ u)))) from by
    funext ω
    simp only [Function.comp_apply]
    exact inner_windowLinearizedVector_eq_scaled_sum X s hs t xs ys u S hρ0 hρ2 ω]

/-- **From rescaled scalar CLTs to the vector CLT.** *Suppose that for every nonzero
direction `u` the rescaled scalar window law `windowScalarLaw` converges to `N(0,1)` — exactly
the output of `BoundedFunctoriality.bounded_finite_range_clt` for the bounded finite-range
field `a ↦ ∑_i u_i ψ_{a,x_i,y_i}` at `σ_n = √(|s_n|·uᵀΣu)`. If `Σ` is positive on directions
(`∀ u ≠ 0, 0 < uᵀΣu`), then the normalized window-sum vector satisfies the directional CLT
`WindowDirectionalCLT`.*

This is the bridge that makes the named missing CLT *exactly* a scalar lattice CLT per
direction: it performs the rescaling from the standard normal to `N(0, uᵀΣu)` and repackages
the per-direction limits as the `map ⟪·,u⟫` convergence consumed by Cramér–Wold. -/
theorem windowDirectionalCLT_of_scaled_scalar_laws
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ a, Measurable (X a))
    (s : ℕ → Finset (ℤ × ℤ)) (hs : ∀ n, (s n).Nonempty)
    (t : ℤ × ℤ) (xs ys : ι → ℝ) (S : Matrix ι ι ℝ)
    (hquad : ∀ u : EuclideanSpace ℝ ι, u ≠ 0 → 0 < u ⬝ᵥ S *ᵥ u)
    (hlaw : ∀ u : EuclideanSpace ℝ ι, u ≠ 0 →
      Tendsto (fun n => windowScalarLaw μ X (s n) t xs ys u S) atTop
        (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ))) :
    WindowDirectionalCLT μ X s t xs ys S := by
  intro u
  by_cases hu : u = 0
  · subst hu
    have hzero : (0 : EuclideanSpace ℝ ι) ⬝ᵥ S *ᵥ (0 : EuclideanSpace ℝ ι) = 0 := by simp
    simp only [inner_zero_right, hzero, Real.toNNReal_zero, gaussianReal_zero_var]
    have hconst : ∀ n, ProbabilityMeasure.map (windowLinearizedLaw μ X (s n) t xs ys)
        (fun _ : EuclideanSpace ℝ ι => (0 : ℝ))
        = (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ) := by
      intro n
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map (fun _ : EuclideanSpace ℝ ι => (0 : ℝ))
          (μ.map (windowLinearizedVector μ X (s n) t xs ys)) = (Measure.dirac 0 : Measure ℝ)
      rw [Measure.map_const]
      simp
    simp_rw [hconst]
    exact tendsto_const_nhds
  · have hq : 0 < u ⬝ᵥ S *ᵥ u := hquad u hu
    set ρ : ℝ := Real.sqrt (u ⬝ᵥ S *ᵥ u) with hρdef
    have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hq
    have hρ2 : ρ ^ 2 = u ⬝ᵥ S *ᵥ u := Real.sq_sqrt hq.le
    have hmap : ∀ n, ProbabilityMeasure.map (windowLinearizedLaw μ X (s n) t xs ys)
          (fun x => ⟪x, u⟫)
        = ProbabilityMeasure.map (windowScalarLaw μ X (s n) t xs ys u S) (fun y => y * ρ) :=
      fun n => map_inner_windowLinearized_eq_scaled X hXm (s n) (hs n) t xs ys u S hρ0 hρ2
    simp_rw [hmap]
    have hgauss : ProbabilityMeasure.map
        (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ) (fun y => y * ρ)
        = ⟨gaussianReal 0 (u ⬝ᵥ S *ᵥ u).toNNReal, inferInstance⟩ := by
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map (fun y : ℝ => y * ρ) (gaussianReal 0 1)
        = (gaussianReal 0 (u ⬝ᵥ S *ᵥ u).toNNReal : Measure ℝ)
      rw [gaussianReal_map_mul_const]
      simp only [mul_zero]
      congr 1
      apply NNReal.coe_injective
      simp [hρ2, Real.coe_toNNReal _ hq.le]
    rw [← hgauss]
    have hcont : Continuous (fun y : ℝ => y * ρ) := by fun_prop
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (νs := fun n => windowScalarLaw μ X (s n) t xs ys u S)
      (ν := ⟨gaussianReal 0 1, inferInstance⟩) (L := atTop)
      (hlaw u hu) (f := fun y : ℝ => y * ρ) hcont

end ScalarToVector
