/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
-/
import Mathlib

namespace SteinGate

open MeasureTheory

/-! **Handbook of Spatial Statistics, Ch. 6 (Michael Stein), §6.1.**
Roadmap:
- ✔ `predictorSpan`: the finite-dimensional subspace of `L²(P)` spanned by the
  constant (intercept, for the unbiasedness / unknown-mean case illustrated in the
  chapter) together with the finitely many observations `Y(s₁), …, Y(sₙ)`.
- ✔ `blup`: the orthogonal projection of the predictand onto `predictorSpan` —
  the best linear unbiased predictor (BLUP) / universal-kriging predictor.
- ✔ `predError`, `mse`: the prediction error and its second moment (`E[e²]`),
  matching the book's `e_j(s₀,n)` and `E_j e_j(s₀,n)²` notation.
-/

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- The span of the constant (for the unknown-mean/intercept case) and the finitely
many observations `Y(s)` for `s ∈ s`, inside `L²(P)`. This is the space of linear
unbiased predictors the BLUP minimizes over. -/
noncomputable def predictorSpan (Y : ι → Lp ℝ 2 P) (s : Finset ι) :
    Submodule ℝ (Lp ℝ 2 P) :=
  Submodule.span ℝ (insert (Lp.const 2 P (1 : ℝ)) (Y '' (s : Set ι)))

instance predictorSpan_finiteDimensional (Y : ι → Lp ℝ 2 P) (s : Finset ι) :
    FiniteDimensional ℝ (predictorSpan Y s) := by
  apply FiniteDimensional.span_of_finite
  exact (s.finite_toSet.image Y).insert _

instance predictorSpan_completeSpace (Y : ι → Lp ℝ 2 P) (s : Finset ι) :
    CompleteSpace (predictorSpan Y s) :=
  FiniteDimensional.complete ℝ _

instance predictorSpan_hasOrthogonalProjection (Y : ι → Lp ℝ 2 P) (s : Finset ι) :
    (predictorSpan Y s).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (predictorSpan Y s)

/-- The best linear unbiased predictor (BLUP) of `s₀` given `Y(s)` for `s ∈ s`, under
covariance/measure `P`: the orthogonal projection of `s₀` onto `predictorSpan Y s`. -/
noncomputable def blup (Y : ι → Lp ℝ 2 P) (s : Finset ι) (s₀ : Lp ℝ 2 P) :
    Lp ℝ 2 P :=
  (predictorSpan Y s).starProjection s₀

/-- The BLUP prediction error, `e(s₀,n)` in the book's notation. -/
noncomputable def predError (Y : ι → Lp ℝ 2 P) (s : Finset ι) (s₀ : Lp ℝ 2 P) :
    Lp ℝ 2 P :=
  s₀ - blup Y s s₀

/-- The mean squared error, `E[e²]` in the book's notation — the squared `L²(P)`-norm
of the prediction error. -/
noncomputable def mse (e : Lp ℝ 2 P) : ℝ := ‖e‖ ^ 2

/-- The **cross-measure** mean squared error: integrate `f ^ 2` against a *specified*
measure `Q`, for `f` a plain function `Ω → ℝ` — not tied to whichever `Lp` space `f`
happened to originate from. Needed because Theorem 1's `E₀[e₁²]` mixes the `P₁`-BLUP
prediction error (an element of `Lp ℝ 2 P₁`) with a `P₀`-expectation: `mse` alone can't
express this, since `mse` requires its argument to already live in `Lp ℝ 2 Q`. -/
noncomputable def crossMse (Q : Measure Ω) (f : Ω → ℝ) : ℝ := ∫ x, (f x) ^ 2 ∂Q

omit [IsProbabilityMeasure P] in
/-- `mse` agrees with `crossMse` at the "home" measure: for `e : Lp ℝ 2 P`, `mse e` is
literally `∫ x, (e x) ^ 2 ∂P`, i.e. `crossMse P e`. This lets the cross-measure
machinery interoperate with same-measure `mse` facts (e.g. `Submodule.starProjection`
minimality) throughout `SteinAsymptoticEquivalence.lean`. -/
theorem mse_eq_crossMse (e : Lp ℝ 2 P) : mse e = crossMse P (e : Ω → ℝ) := by
  unfold mse crossMse
  rw [← real_inner_self_eq_norm_sq e, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only []
  rw [real_inner_self_eq_norm_sq (e x), Real.norm_eq_abs, sq_abs]

end SteinGate
