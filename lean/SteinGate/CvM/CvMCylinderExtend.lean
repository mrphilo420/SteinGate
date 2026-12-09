/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Cylinder-function machinery for Step 8's final assembly

Packaging step for the Gaussian-chaining route's final assembly
(`docs/superpowers/specs/2026-07-21-obligation11-outer-probability-framework-design.md`
§7.4): `h ∘ cvmPathNet`/`h ∘ (limit-side coarse rounding)` are both, structurally, `h`
applied to a function determined by finitely many coordinate values via a lookup along a
rounding map — a *cylinder* function. `cylinderExtend J π hπ x` packages "extend the
`J`-tuple `x` to a full function by looking up `π j`'s value" (matching both
`cvmPathNet`'s and the limit-side rounding's shape).

`h`'s hypothesis is only sup-norm *uniform continuity* on the full, uncountable-index
space `CvMIndex d → ℝ` — §7.4 found this does **not** make `h` itself measurable there.
But `h ∘ cylinderExtend`, viewed as a function on the *finite*-dimensional space `J → ℝ`,
inherits genuine topological continuity from that same hypothesis (via the Pi-metric
characterization of uniform continuity on a finite product) — and continuous functions on
finite-dimensional spaces are always Borel measurable. This is what lets `h ∘ cvmPathNet`
(and its limit-side analogue) connect to Step 6's already-proven, genuinely measurable
cylinder-function convergence.
-/
import Mathlib
import SteinGate.CvM.CvMFixedDyadicNet

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- **The cylinder-extension map**: given a `J`-indexed tuple `x`, extend it to a full
`CvMIndex d → ℝ` function via lookup along a rounding map `π : CvMIndex d → CvMIndex d`
whose image lies in `J`. -/
noncomputable def cylinderExtend {d : ℕ} (J : Finset (CvMIndex d)) (π : CvMIndex d → CvMIndex d)
    (hπ : ∀ j, π j ∈ J) (x : J → ℝ) : CvMIndex d → ℝ :=
  fun j => x ⟨π j, hπ j⟩

/-- **`h` restricted to a cylinder (via `cylinderExtend`) is uniformly continuous** w.r.t.
the sup-norm metric on `J → ℝ`, inherited directly from `h`'s own sup-norm uniform
continuity — `cylinderExtend`'s pointwise gap is bounded by the tuple's own sup-norm gap. -/
theorem uniformContinuous_h_comp_cylinderExtend {d : ℕ} {J : Finset (CvMIndex d)}
    {π : CvMIndex d → CvMIndex d} (hπ : ∀ j, π j ∈ J)
    (h : (CvMIndex d → ℝ) → ℝ)
    (hh_uc : ∀ ε_h > 0, ∃ ρ > 0, ∀ f g, (∀ j, |f j - g j| ≤ ρ) → |h f - h g| ≤ ε_h) :
    ∀ ε_h > 0, ∃ ρ > 0, ∀ x y : J → ℝ, (∀ a, |x a - y a| ≤ ρ) →
      |h (cylinderExtend J π hπ x) - h (cylinderExtend J π hπ y)| ≤ ε_h := by
  intro ε_h hε_h
  obtain ⟨ρ, hρ, hρspec⟩ := hh_uc ε_h hε_h
  refine ⟨ρ, hρ, fun x y hxy => hρspec _ _ (fun j => hxy ⟨π j, hπ j⟩)⟩

theorem measurable_cylinderExtend {d : ℕ} (J : Finset (CvMIndex d))
    (π : CvMIndex d → CvMIndex d) (hπ : ∀ j, π j ∈ J) :
    Measurable (cylinderExtend J π hπ) := by
  unfold cylinderExtend
  exact measurable_pi_iff.mpr (fun j => measurable_pi_apply _)

/-- **`h ∘ cylinderExtend` is continuous** on the finite-dimensional space `J → ℝ`, hence
Borel measurable — derived directly from `h`'s own sup-norm uniform continuity via the
Pi-metric characterization `dist_pi_le_iff`/`Metric.continuous_iff`. -/
theorem continuous_h_comp_cylinderExtend {d : ℕ} {J : Finset (CvMIndex d)}
    {π : CvMIndex d → CvMIndex d} (hπ : ∀ j, π j ∈ J)
    (h : (CvMIndex d → ℝ) → ℝ)
    (hh_uc : ∀ ε_h > 0, ∃ ρ > 0, ∀ f g, (∀ j, |f j - g j| ≤ ρ) → |h f - h g| ≤ ε_h) :
    Continuous (fun x : J → ℝ => h (cylinderExtend J π hπ x)) := by
  rw [Metric.continuous_iff]
  intro y ε hε
  obtain ⟨ρ, hρ, hρspec⟩ := uniformContinuous_h_comp_cylinderExtend hπ h hh_uc (ε / 2) (by linarith)
  refine ⟨ρ, hρ, fun x hxy => ?_⟩
  have hxy' : dist x y ≤ ρ := hxy.le
  rw [dist_pi_le_iff hρ.le] at hxy'
  have hclose : ∀ a : J, |x a - y a| ≤ ρ := fun a => by
    have := hxy' a
    rwa [Real.dist_eq] at this
  have hval := hρspec x y hclose
  rw [Real.dist_eq]
  calc |h (cylinderExtend J π hπ x) - h (cylinderExtend J π hπ y)| ≤ ε / 2 := hval
    _ < ε := by linarith

end SteinGate
