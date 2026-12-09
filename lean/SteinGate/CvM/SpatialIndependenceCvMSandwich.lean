/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The paper-12 grid sandwich transferred to the spatial lag-`t` window

`docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md` (2026-11-02 addendum) records one explicit
follow-up: paper 12's `hD` route is closed for the *two-field* bivariate independence
statistic (`BivariateIndependenceCvMGridCornerTail.bivariateIndependenceCvM_sandwich_of_budget`),
and it is a "one-session transfer check" whether that closure also serves this note's
*single-field, lag-`t`* discrepancy

$$\widehat H_{n,t}(x,y) - \widehat F_n(x)\,\widehat G_n(y),
\qquad \widehat H_{n,t} = \text{joint EDF of } (X_a, X_{a+t})_{a \in s},$$

where `F̂_n`/`Ĝ_n` are the two *marginal* window EDFs (`GapAWindowSum.lean`'s
`windowJointIndicatorMean`/`windowIndicatorMean`).

The answer this module records, kernel-checked:

* ✔ **The deterministic half transfers exactly.** The paired sample is
  `(X a, X (a + t))_{a ∈ s}`, so paper 12's `jointEdf X (fun a => X (a+t)) s` *is* the
  spatial joint EDF and its `margEdfX`/`margEdfY` *are* the two window marginals
  (`windowJointIndicatorMean_eq_jointEdf`, `windowIndicatorMean_zero_eq_margEdfX`,
  `windowIndicatorMean_eq_margEdfY`). Hence the grid sandwich holds verbatim for the
  spatial discrepancy: `windowIndependenceCvM_sandwich_of_grid_hD` — the `hD` hypothesis is
  the *same* finite grid-corner hypothesis, at the paired sample's own order statistics —
  and, unconditionally, `windowIndependenceCvM_sandwich_quarter`
  (`|F̂_n(x)Ĝ_n(y) - Ĥ_{n,t}(x,y)| ≤ 1/4 + 2/|s|` for every field, window and lag).
* ✗ **The probabilistic half does not transfer, and cannot be made to transfer by
  re-instantiation.** `exists_good_grid_hD` is proved on paper 12's product space
  `EfronOmega n = (Fin (n+n) → ℝ)` under `efronMeasure n` (`uniformOnUnitInterval` i.i.d.
  coordinates), and its concentration input is Efron–Stein bounded differences over
  *independent* coordinates. The spatial window has one dependent field sample
  (`X_a`, `X_{a+t}` at overlapping sites); no product structure and no independent
  resampling. See the "does not transfer" section below for the exact statement of what
  the spatial `hD` reduces to.
* ⏳ The one remaining question — a uniform-in-threshold concentration of the joint window
  EDF under α-mixing — is *the same object* as Gap B's missing maximal inequality, not a
  cheap corollary of paper 12. This module proves the logical reduction
  (`windowGrid_hD_of_uniform_bound`) instead of claiming a closure.

## Roadmap

- ✔ `windowJointIndicatorMean_eq_jointEdf` — the joint window mean is `jointEdf` of the
  paired sample.
- ✔ `windowIndicatorMean_zero_eq_margEdfX`, `windowIndicatorMean_eq_margEdfY` — the two
  window marginals are `margEdfX`/`margEdfY` of the paired sample.
- ✔ `windowIndependenceCvM_sandwich_of_grid_hD` — the sharp grid sandwich for the spatial
  discrepancy, `hD` as the only probabilistic input.
- ✔ `windowIndependenceCvM_sandwich_quarter` — the unconditional `1/4 + 2/|s|` weak
  sandwich (Fréchet–Hoeffding).
- ✔ `windowGrid_hD_of_uniform_bound` — `hD` follows from a uniform-in-threshold bound on
  the joint-EDF discrepancy, i.e. from a Glivenko–Cantelli/oscillation statement for the
  joint window EDF. This identifies the spatial `hD` with a Gap B object.
- ✗ Not formalized here: any mixing concentration for `hD`. Recorded in
  `docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md` (2026-11-03 section).
-/

import SteinGate.CvM.BivariateIndependenceCvMGridCornerTail
import SteinGate.CvM.GapAWindowSum

namespace SteinGate

open MeasureTheory Set Finset

section Bridge

/-- **The joint window mean is the paired sample's `jointEdf`.**
`windowJointIndicatorMean X s t x y ω = jointEdf X (fun a => X (a + t)) s x y ω`: the two
definitions differ only in writing the indicator as `if · then 1 else 0`. -/
theorem windowJointIndicatorMean_eq_jointEdf {Ω : Type*} (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (x y : ℝ) (ω : Ω) :
    windowJointIndicatorMean X s t x y ω
      = jointEdf X (fun a => X (a + t)) s x y ω := by
  simp [windowJointIndicatorMean, jointEdf, Set.indicator_apply, Set.mem_setOf_eq]

/-- **The left window marginal is the paired sample's `margEdfX`.** -/
theorem windowIndicatorMean_zero_eq_margEdfX {Ω : Type*} (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (x : ℝ) (ω : Ω) :
    windowIndicatorMean X s 0 x ω = margEdfX X s x ω := by
  simp [windowIndicatorMean, margEdfX, Set.indicator_apply, Set.mem_setOf_eq]

/-- **The right window marginal is the paired sample's `margEdfY`.** -/
theorem windowIndicatorMean_eq_margEdfY {Ω : Type*} (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (y : ℝ) (ω : Ω) :
    windowIndicatorMean X s t y ω = margEdfY (fun a => X (a + t)) s y ω := by
  simp [windowIndicatorMean, margEdfY, Set.indicator_apply, Set.mem_setOf_eq]

end Bridge

section Sandwich

/-- **The spatial grid sandwich: paper 12's `hD` theorem instantiated at the lag-`t`
paired sample.** For a field `X`, a window `s`, a lag `t` and an outcome `ω` at which both
coordinate samples are injective, if every corner of the *paired* sample's own
order-statistic grid satisfies the discrepancy bound `hD`, then the spatial discrepancy
satisfies `|F̂_n(x)Ĝ_n(y) - Ĥ_{n,t}(x,y)| < D + 2/|s|` at *every* real threshold pair —
not only at grid points. The proof is a verbatim instantiation of
`bivariateIndependenceCvM_sandwich_of_hD` with `Y := fun a => X (a + t)` plus the three
bridge lemmas above; no new analysis. -/
theorem windowIndependenceCvM_sandwich_of_grid_hD
    {Ω : Type*} (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (ω : Ω)
    (hXinj : Set.InjOn (fun a => X a ω) s)
    (hYinj : Set.InjOn (fun a => X (a + t) ω) s)
    (hs : s.Nonempty) {D : ℝ}
    (hD : ∀ k l, 1 ≤ k → k ≤ s.card + 1 → 1 ≤ l → l ≤ s.card + 1 →
      |margEdfX X s (xGrid hXinj hs k) ω
          * margEdfY (fun a => X (a + t)) s (yGrid hYinj hs l) ω
        - jointEdf X (fun a => X (a + t)) s
            (xGrid hXinj hs k) (yGrid hYinj hs l) ω| < D)
    (x y : ℝ) :
    |windowIndicatorMean X s 0 x ω * windowIndicatorMean X s t y ω
        - windowJointIndicatorMean X s t x y ω| < D + 2 * (s.card : ℝ)⁻¹ := by
  have h := bivariateIndependenceCvM_sandwich_of_hD (X := X) (Y := fun a => X (a + t))
    (s := s) (ω := ω) hXinj hYinj hs hD x y
  rw [windowIndicatorMean_zero_eq_margEdfX, windowIndicatorMean_eq_margEdfY,
    windowJointIndicatorMean_eq_jointEdf]
  exact h

/-- **Unconditional weak spatial sandwich.** With no probability at all — only
`Set.InjOn` of the two coordinate samples and `s.Nonempty` — the spatial discrepancy is at
most `1/4 + 2/|s|` at every threshold pair, by Fréchet–Hoeffding at the grid corners.
Direct transfer of `bivariateIndependenceCvM_sandwich_quarter`. -/
theorem windowIndependenceCvM_sandwich_quarter
    {Ω : Type*} (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (ω : Ω)
    (hXinj : Set.InjOn (fun a => X a ω) s)
    (hYinj : Set.InjOn (fun a => X (a + t) ω) s)
    (hs : s.Nonempty) (x y : ℝ) :
    |windowIndicatorMean X s 0 x ω * windowIndicatorMean X s t y ω
        - windowJointIndicatorMean X s t x y ω| ≤ 1 / 4 + 2 * (s.card : ℝ)⁻¹ := by
  have h := bivariateIndependenceCvM_sandwich_quarter (X := X) (Y := fun a => X (a + t))
    (s := s) (ω := ω) hXinj hYinj hs x y
  rw [windowIndicatorMean_zero_eq_margEdfX, windowIndicatorMean_eq_margEdfY,
    windowJointIndicatorMean_eq_jointEdf]
  exact h

/-- **`hD` follows from a uniform-in-threshold discrepancy bound.** If the joint-EDF
discrepancy is below `D` at *every* real threshold pair, then in particular it is below `D`
at the finitely many grid corners — so the sharp sandwich's only probabilistic input is
implied by a uniform bound. This is the precise logical relation between paper 12's `hD`
and the Glivenko–Cantelli / oscillation statement for the joint window EDF: `hD` is
*weaker*, and under mixing the uniform bound is a Gap B object. -/
theorem windowGrid_hD_of_uniform_bound
    {Ω : Type*} (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (ω : Ω)
    (hXinj : Set.InjOn (fun a => X a ω) s)
    (hYinj : Set.InjOn (fun a => X (a + t) ω) s)
    (hs : s.Nonempty) {D : ℝ}
    (h : ∀ x y : ℝ,
      |margEdfX X s x ω * margEdfY (fun a => X (a + t)) s y ω
        - jointEdf X (fun a => X (a + t)) s x y ω| < D) :
    ∀ k l, 1 ≤ k → k ≤ s.card + 1 → 1 ≤ l → l ≤ s.card + 1 →
      |margEdfX X s (xGrid hXinj hs k) ω
          * margEdfY (fun a => X (a + t)) s (yGrid hYinj hs l) ω
        - jointEdf X (fun a => X (a + t)) s
            (xGrid hXinj hs k) (yGrid hYinj hs l) ω| < D :=
  fun _ _ _ _ _ _ => h _ _

end Sandwich

end SteinGate
