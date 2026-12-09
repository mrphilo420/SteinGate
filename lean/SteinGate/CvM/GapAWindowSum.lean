/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Gap A, item 1: the window-summed linearization identity

`GapALinearization.lean` built the per-site leading term `linearizedTerm` (`ψ_{a,x,y}`) and
showed it is exactly centered under the lag-`t` independence null at each site `a`. That
file's own "what is NOT done" list named the missing piece: instantiate
`sample_cov_recenter_identity` over a *growing finite window* `s : Finset (ℤ×ℤ)` to get the
actual finite-`n` discrepancy statistic
$$D_{n,t}(x,y) = \widehat H_{n,t}(x,y) - \widehat F_n(x)\widehat G_n(y)$$
(the window-averaged joint indicator minus the product of window-averaged marginal
indicators — the natural finite-sample estimator of `gammaField`) decomposed *exactly* as
$$D_{n,t}(x,y) = \frac{1}{n}\sum_{a \in s} \psi_{a,x,y} - R_n(x,y), \qquad
  R_n(x,y) = \bigl(\widehat F_n(x) - F(x)\bigr)\bigl(\widehat G_n(y) - F(y)\bigr).$$

This file supplies exactly that, as a direct instantiation of
`sample_cov_recenter_identity` — no new algebra beyond substitution, and (unlike the
per-site facts in `GapALinearization.lean`, which needed no stationarity hypothesis at all)
this step *does* need stationarity of the marginal across the window: the constants `c, d`
`sample_cov_recenter_identity` recenters by must be the *same* real number for every site
`a ∈ s`, matching the classical statistic's single (window-wide, not per-site) marginal CDF.

* `windowIndicatorMean` — `F̂_n(z)(ω) := n⁻¹ Σ_{a∈s} 1{X_{a+shift}(ω) ≤ z}`, the
  window-averaged empirical CDF at a fixed shift (`shift = 0` gives the "left-leg" marginal
  `F̂_n(x)`, `shift = t` gives the "right-leg" marginal `Ĝ_n(y)`).
* `windowJointIndicatorMean` — `Ĥ_{n,t}(x,y)(ω) := n⁻¹ Σ_{a∈s} 1{X_a≤x}(ω)·1{X_{a+t}≤y}(ω)`.
* `windowSum_discrepancy_eq_linearizedTerm_sum` — **the exact window-summed identity**: under
  stationarity of the marginal across the window (`∀ a ∈ s, μ.real{X_a≤x} = F(x)` and
  `∀ a ∈ s, μ.real{X_{a+t}≤y} = F(y)`),
  $$\widehat H_{n,t}(x,y)(\omega) - \widehat F_n(x)(\omega)\widehat G_n(y)(\omega)
    = \frac{1}{n}\sum_{a\in s} \psi_{a,x,y}(\omega)
      - \bigl(\widehat F_n(x)(\omega) - F(x)\bigr)\bigl(\widehat G_n(y)(\omega) - F(y)\bigr),$$
  pointwise in `ω`, exactly (no `o_p(1)`, no expectation, no measurability needed at all —
  this is pure algebra, the same character as `sample_cov_recenter_identity` itself).

## What this still does not do

The remainder `R_n(x,y) = (F̂_n(x)-F(x))(Ĝ_n(y)-F(y))` is *exactly* identified here, but its
probabilistic negligibility (`R_n = O_p(1/n)`, needing `Var(F̂_n(x)) = O(1/n)` from
`MixingGC.lean`'s `variance_sum_indicator_le_mixing`) is not wired in — that is a genuinely
separate, quantitative step this file does not attempt.
-/
import Mathlib
import SteinGate.CvM.GapALinearization

namespace SteinGate

open MeasureTheory Set Finset

section WindowSum

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Window-averaged empirical CDF at a fixed shift.**
`windowIndicatorMean X s shift z ω = n⁻¹ Σ_{a∈s} 1{X_{a+shift}(ω) ≤ z}`, `n = |s|`.
`shift = 0` gives the "left-leg" empirical marginal `F̂_n(x)`; `shift = t` gives the
"right-leg" empirical marginal `Ĝ_n(y)` (the empirical CDF of `{X_{a+t} : a ∈ s}`, which is
just a relabelling of the same window, not a separately-sampled quantity). -/
noncomputable def windowIndicatorMean (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (shift : ℤ × ℤ) (z : ℝ) (ω : Ω) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ a ∈ s, ({ω' | X (a + shift) ω' ≤ z}.indicator (1 : Ω → ℝ) ω)

/-- **Window-averaged joint empirical CDF.**
`windowJointIndicatorMean X s t x y ω = n⁻¹ Σ_{a∈s} 1{X_a(ω)≤x}·1{X_{a+t}(ω)≤y}`, `n = |s|`
— the empirical estimator of `H_t(x,y) = P(X_0≤x, X_t≤y)`. -/
noncomputable def windowJointIndicatorMean (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (t : ℤ × ℤ) (x y : ℝ) (ω : Ω) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ a ∈ s,
    ({ω' | X a ω' ≤ x}.indicator (1 : Ω → ℝ) ω) * ({ω' | X (a + t) ω' ≤ y}.indicator (1 : Ω → ℝ) ω)

/-- **The exact window-summed linearization identity.** *Under stationarity of the marginal
across the window `s` (`F(x)` is the common value of `μ.real{X_a≤x}` for every `a ∈ s`,
`F(y)` likewise for `μ.real{X_{a+t}≤y}`),*
$$\widehat H_{n,t}(x,y)(\omega) - \widehat F_n(x)(\omega)\widehat G_n(y)(\omega)
  = \frac{1}{n}\sum_{a \in s} \psi_{a,x,y}(\omega)
    - \bigl(\widehat F_n(x)(\omega)-F(x)\bigr)\bigl(\widehat G_n(y)(\omega)-F(y)\bigr),$$
*exactly, for every `ω` — no asymptotics, no expectation.* Direct instantiation of
`sample_cov_recenter_identity` with `p a := 1{X_a≤x}(ω)`, `q a := 1{X_{a+t}≤y}(ω)`,
`c := F(x)`, `d := F(y)`: the stationarity hypotheses identify `(p a - c)(q a - d)` with
`linearizedTerm μ X a t x y ω` exactly (`linearizedTerm`'s own centering constants
`μ.real{X_a≤x}, μ.real{X_{a+t}≤y}` collapse to the window-wide `F(x), F(y)` by hypothesis). -/
theorem windowSum_discrepancy_eq_linearizedTerm_sum
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty) (t : ℤ × ℤ) (x y F_x F_y : ℝ)
    (hFx : ∀ a ∈ s, μ.real {ω' | X a ω' ≤ x} = F_x)
    (hFy : ∀ a ∈ s, μ.real {ω' | X (a + t) ω' ≤ y} = F_y) (ω : Ω) :
    windowJointIndicatorMean X s t x y ω
        - windowIndicatorMean X s 0 x ω * windowIndicatorMean X s t y ω
      = (s.card : ℝ)⁻¹ * ∑ a ∈ s, linearizedTerm μ X a t x y ω
        - (windowIndicatorMean X s 0 x ω - F_x) * (windowIndicatorMean X s t y ω - F_y) := by
  have hshift0 : ∀ a : ℤ × ℤ, a + (0 : ℤ × ℤ) = a := fun a => add_zero a
  have hleft : windowIndicatorMean X s 0 x ω
      = (s.card : ℝ)⁻¹ * ∑ a ∈ s, ({ω' | X a ω' ≤ x}.indicator (1 : Ω → ℝ) ω) := by
    unfold windowIndicatorMean
    simp_rw [hshift0]
  have hright : windowIndicatorMean X s t y ω
      = (s.card : ℝ)⁻¹ * ∑ a ∈ s, ({ω' | X (a + t) ω' ≤ y}.indicator (1 : Ω → ℝ) ω) := rfl
  have hkey := sample_cov_recenter_identity s hs
    (fun a => {ω' | X a ω' ≤ x}.indicator (1 : Ω → ℝ) ω)
    (fun a => {ω' | X (a + t) ω' ≤ y}.indicator (1 : Ω → ℝ) ω)
    F_x F_y
  have hptw : ∀ a ∈ s,
      ({ω' | X a ω' ≤ x}.indicator (1 : Ω → ℝ) ω - F_x)
        * ({ω' | X (a + t) ω' ≤ y}.indicator (1 : Ω → ℝ) ω - F_y)
      = linearizedTerm μ X a t x y ω := by
    intro a ha
    show ({ω' | X a ω' ≤ x}.indicator (1 : Ω → ℝ) ω - F_x)
        * ({ω' | X (a + t) ω' ≤ y}.indicator (1 : Ω → ℝ) ω - F_y)
      = ({ω' | X a ω' ≤ x}.indicator (1 : Ω → ℝ) ω - μ.real {ω' | X a ω' ≤ x})
        * ({ω' | X (a + t) ω' ≤ y}.indicator (1 : Ω → ℝ) ω - μ.real {ω' | X (a + t) ω' ≤ y})
    rw [hFx a ha, hFy a ha]
  rw [Finset.sum_congr rfl hptw] at hkey
  unfold windowJointIndicatorMean
  rw [hleft, hright]
  linarith [hkey]

end WindowSum

end SteinGate
