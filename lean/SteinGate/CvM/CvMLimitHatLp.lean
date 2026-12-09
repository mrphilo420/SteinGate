/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The total `Lp ℝ 2 μ` representative `cvmLimitHatLp`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6 (the
`prop:hilbert-clt` gap; `preprints/13_dependence_robust_cvm/lean_support_index.md`). This
file closes item 5 of the finer step-5 packaging plan: package `cvmLimitHatMeas G`
(`CvMLimitHatJointMeasurable.lean`) as an honest element of `Lp ℝ 2 μ`, defined for
*every* `G` (not just on the a.e.-good `MemLp` event from item 4,
`CvMLimitHatMemLp.lean`), together with the almost-sure identity recovering the original
pointwise function from its `Lp` coercion.

## Route

`MemLp.toLp` already packages a `MemLp`-witnessed function as an `Lp` element, with
`MemLp.coeFn_toLp` recovering it a.e. To get a *total* function of `G` (needed so
`cvmLimitHatLp` can later be examined for measurability in `G`, Work Package 6's next
open item), branch on the decidable-in-principle (classical) proposition
`MemLp (cvmLimitHatMeas G) 2 μ`: use `MemLp.toLp` on the good event from item 4, and the
zero element of `Lp ℝ 2 μ` off it. Since item 4 already shows this event has full
`cvmLimitProcess d`-measure, the two definitions agree a.e., and the coercion identity
transfers along `MemLp.coeFn_toLp` unchanged.

## What this closes

* **`cvmLimitHatLp`** — the total map `(CvMIndex d → ℝ) → Lp ℝ 2 μ`, `G ↦
  cvmLimitHatMeas G` packaged as an `Lp` element where defined, `0` otherwise.
* **`cvmLimitHatLp_coeFn_ae`** — item 5's a.e. coefficient identity:
  `∀ᵐ G ∂(cvmLimitProcess d), cvmLimitHatLp μ G =ᵐ[μ] cvmLimitHatMeas G` (equality of the
  `Lp` element's a.e.-equivalence class with the original pointwise function).

## What remains open

Measurability of `cvmLimitHatLp` as a map into the Hilbert space `Lp ℝ 2 μ` (Work
Package 6's Hilbert-valued-measurability step) is not attempted here — the classical `if`
branch used to make `cvmLimitHatLp` total is not obviously measurable in `G` by this
construction alone; that step needs the finite-dyadic-approximant route flagged in the
plan document.
-/
import Mathlib
import SteinGate.CvM.CvMLimitHatMemLp

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-- **The total `Lp ℝ 2 μ` representative.** `cvmLimitHatMeas G` packaged as an `Lp`
element where `MemLp` holds, `0` otherwise (a classical `if`, since `MemLp` is not known
decidable). Item 4 (`cvmLimitHatMeas_memLp_two`) shows the `else` branch is never taken
`cvmLimitProcess d`-a.e. -/
noncomputable def cvmLimitHatLp (G : CvMIndex d → ℝ) : Lp ℝ 2 μ :=
  if h : MemLp (cvmLimitHatMeas G) 2 μ then h.toLp (cvmLimitHatMeas G) else 0

/-- **Item 5: the a.e. coefficient identity.** On the a.e.-good event from item 4, the
`Lp` element `cvmLimitHatLp μ G` coerces back to the original pointwise function
`cvmLimitHatMeas G`. -/
theorem cvmLimitHatLp_coeFn_ae {hd : 1 ≤ d} [Nonempty (CvMIndex d)] :
    ∀ᵐ G ∂(cvmLimitProcess d), (cvmLimitHatLp μ G : CvMIndex d → ℝ) =ᵐ[μ] cvmLimitHatMeas G := by
  filter_upwards [cvmLimitHatMeas_memLp_two μ (hd := hd)] with G hG
  unfold cvmLimitHatLp
  rw [dite_eq_left hG]
  exact hG.coeFn_toLp

end SteinGate
