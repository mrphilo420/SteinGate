/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# A genuine homogeneous Poisson point process on `[0,1]^d`

`PoissonThinning.lean` (Part V) closed both halves of van Lieshout (2010)'s Example 16.2 at
the level of *scalar count identities* — `N(A)` is Poisson, `N(A)`/`N(B)` are independent
for disjoint `A, B` — but explicitly left "the actual point-process construction (random
configurations, not just scalar-count identities)" as the one remaining, genuinely
substantial gap, repeatedly flagged as "OBSTRUCTED: mathlib has zero spatial point-process
infrastructure."

**This file supplies exactly that construction**, for the bounded region `D = [0,1]^d`
(the region this whole codebase already works over via `cvmP d`) — not a general Polish-
space point-process theory (void probabilities, Campbell measures, `N_lf` — van Lieshout's
§16.1.2–16.1.7 machinery), but the concrete object Example 16.2 itself builds: draw
`N ~ Poisson(μ)`, then `N` iid `Uniform([0,1]^d)` points.

**The configuration space.** A random point configuration with an unbounded-but-finite
count is naturally a dependent pair `(n, x)` with `x : Fin n → (Fin d → ℝ)` — i.e. an
element of the *sigma type* `Σ n : ℕ, Fin n → (Fin d → ℝ)`. Mathlib already equips `Σ a, β a`
with a canonical `MeasurableSpace` (`Sigma.instMeasurableSpace`, the finest space making
every `Sigma.mk a` measurable) — but, checked 2026-07-18, mathlib supplies no lemma that
`Sigma.mk a` is actually measurable for it, the single missing brick needed to push a fiber
measure into the Sigma type at all. `measurable_sigmaMk` below closes exactly that gap
(three lines, via `comap_le_iff_le_map` and `iInf_le`), and is the reason a spatial
point-process construction was previously judged to have "zero infrastructure": the
individual pieces (a Poisson count, iid uniform fibers) all already existed in mathlib: what
was missing was the connective tissue letting them combine into one measure on one space.

**The measure.** `poissonProcessMeasure μ d`, a genuine `Measure (PointConfig d)`, is built
exactly as `Measure.sum` already builds `poissonMeasure` itself (`Poisson/Basic.lean`) —
weight the `n`-th fiber's pushed-forward measure by the Poisson pmf at `n`:
$$\text{poissonProcessMeasure}\ \mu\ d
  \;=\; \sum_n e^{-\mu}\frac{\mu^n}{n!}\cdot(\text{Sigma.mk}\ n)_*\bigl((\text{cvmP}\ d)^{\otimes n}\bigr).$$

**What this closes.** `isProbabilityMeasure_poissonProcessMeasure` (total mass `1`) and
`map_count_poissonProcessMeasure_eq` (the count, pushed forward, is exactly `Po(μ)` —
literally the object `poisson_thinning_hasSum`/`poisson_thinning_indep*` were computing
scalar facts *about*, now realized as a genuine random configuration's marginal law) close
the construction for the base case (`A = D`, no sub-region restriction yet).

**What remains open.** Restricting the process to a sub-region `A ⊆ D` and re-deriving
`poisson_thinning`/`poisson_thinning_indep_general` as genuine pushforward/independence
facts *about this measure* (rather than the free-standing scalar identities Part V proved)
is real further work, not attempted here — it needs a measurable "restrict a configuration
to `A`" map `PointConfig d → PointConfig d` (dropping points outside `A`, relabeling), whose
measurability and pushforward law would need to be established from scratch. The general
Polish-space theory (void probabilities, Campbell measures, arbitrary point processes) is
still out of scope, as it has been throughout this project.
-/
import Mathlib
import SteinGate.CvM.PoissonThinning
import SteinGate.CvM.GeneralDCvMProcessProjectiveFamily

namespace SteinGate

open MeasureTheory Real ProbabilityTheory
open scoped NNReal Nat

/-! ## The missing brick: `Sigma.mk a` is measurable -/

/-- **`Sigma.mk a` is measurable.** Mathlib equips `Σ a, β a` with the finest
`MeasurableSpace` making every `Sigma.mk a` measurable (`Sigma.instMeasurableSpace :=
⨅ a, (m a).map (Sigma.mk a)`), but does not supply this immediate consequence of that
definition as a standalone lemma — the single missing brick that made pushing a fiber
measure into a sigma-type-indexed configuration space previously unavailable. Proved
directly: `Sigma.instMeasurableSpace ≤ (m a).map (Sigma.mk a)` is `iInf_le` applied to the
defining family, and `comap_le_iff_le_map`/`measurable_iff_comap_le` translate that
inequality into measurability of `Sigma.mk a` itself. -/
theorem measurable_sigmaMk {α : Type*} {β : α → Type*} [m : ∀ a, MeasurableSpace (β a)]
    (a : α) : Measurable (Sigma.mk a : β a → Sigma β) :=
  measurable_iff_comap_le.mpr
    (MeasurableSpace.comap_le_iff_le_map.mpr (iInf_le (fun a => (m a).map (Sigma.mk a)) a))

/-! ## The configuration space and the process measure -/

/-- **A finite point configuration in `[0,1]^d`**: a dependent pair of a count `n` and an
`n`-tuple of points. -/
abbrev PointConfig (d : ℕ) : Type := Σ n : ℕ, Fin n → (Fin d → ℝ)

/-- **The homogeneous Poisson process on `[0,1]^d` with rate `μ`**, as a genuine measure on
`PointConfig d`: `N ~ Poisson(μ)`, then `N` iid `Uniform([0,1]^d)` points — Example 16.2 of
van Lieshout (2010), realized as an actual random configuration rather than a scalar count
identity. -/
noncomputable def poissonProcessMeasure (μ : ℝ≥0) (d : ℕ) : Measure (PointConfig d) :=
  Measure.sum (fun n =>
    (ENNReal.ofReal (Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / n !)) •
      (Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) n)
        (Measure.pi (fun _ : Fin n => cvmP d))))

/-- **`poissonProcessMeasure μ d` is a genuine probability measure.** Total mass `1`, by the
same computation `poissonMeasure`'s own `IsProbabilityMeasure` instance uses
(`hasSum_one_poissonMeasure`), since each fiber's pushed-forward measure
`Measure.map (Sigma.mk n) (Measure.pi (fun _ => cvmP d))` already has total mass `1`
(`Measure.pi` of probability measures is a probability measure, and `Measure.map` along a
measurable map preserves total mass). -/
instance isProbabilityMeasure_poissonProcessMeasure (μ : ℝ≥0) (d : ℕ) :
    IsProbabilityMeasure (poissonProcessMeasure μ d) := by
  constructor
  unfold poissonProcessMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ n : ℕ,
      ((ENNReal.ofReal (Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / n !)) •
          (Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) n) (Measure.pi (fun _ : Fin n => cvmP d)))) Set.univ
        = ENNReal.ofReal (Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / n !) := by
    intro n
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_sigmaMk n) MeasurableSet.univ, Set.preimage_univ,
      measure_univ, mul_one]
  simp_rw [hterm]
  have hpo : ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / n !)
      = (Po(μ) : Measure ℕ) Set.univ := by
    conv_rhs => rw [poissonMeasure, Measure.sum_apply _ MeasurableSet.univ]
    congr 1
    funext n
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' n MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
  rw [hpo, measure_univ]

/-! ## The count marginal is exactly `Poisson(μ)` -/

/-- **`Sigma.fst` is measurable.** The companion fact to `measurable_sigmaMk`: for a
countable-index sigma type, the first-coordinate projection is measurable regardless of
which subset of the index type is chosen — `Sigma.mk a ⁻¹' (Sigma.fst ⁻¹' s)` is `univ` if
`a ∈ s` and `∅` otherwise, both trivially measurable, so `measurableSet_iInf` closes every
constituent of `Sigma.instMeasurableSpace` at once. -/
theorem measurable_sigmaFst {α : Type*} {β : α → Type*} [m : ∀ a, MeasurableSpace (β a)]
    [MeasurableSpace α] : Measurable (Sigma.fst : Sigma β → α) := by
  intro s _
  rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf]
  intro a
  show MeasurableSet[m a] ((Sigma.mk a : β a → Sigma β) ⁻¹' ((Sigma.fst : Sigma β → α) ⁻¹' s))
  by_cases has : a ∈ s
  · have heq : (Sigma.mk a : β a → Sigma β) ⁻¹' ((Sigma.fst : Sigma β → α) ⁻¹' s) = Set.univ := by
      ext x; simp [has]
    rw [heq]; exact MeasurableSet.univ
  · have heq : (Sigma.mk a : β a → Sigma β) ⁻¹' ((Sigma.fst : Sigma β → α) ⁻¹' s) = ∅ := by
      ext x; simp [has]
    rw [heq]; exact MeasurableSet.empty

/-- **The count, pushed forward, is exactly `Poisson(μ)`.** The genuine payoff of realizing
`poissonProcessMeasure` as an actual configuration measure rather than a scalar identity:
`N(D) := Sigma.fst`, and its law under `poissonProcessMeasure μ d` is `Po(μ)` on the nose —
not merely "the marginal count satisfies the Poisson pmf" (already known from `PoissonThinning.lean`'s scalar
identities) but a literal equality of measures, `Measure.map Sigma.fst (poissonProcessMeasure
μ d) = Po(μ)`. Proof: push `Measure.sum`/`Measure.smul` through the map
(`Measure.map_sum`/`Measure.map_smul`), compose `Sigma.fst ∘ Sigma.mk n = const n`
(`Measure.map_map`), and note the pushforward of a probability measure along a constant map
is exactly `dirac n` — matching `poissonMeasure`'s own definition termwise. -/
theorem map_sigmaFst_poissonProcessMeasure (μ : ℝ≥0) (d : ℕ) :
    Measure.map Sigma.fst (poissonProcessMeasure μ d) = Po(μ) := by
  unfold poissonProcessMeasure poissonMeasure
  rw [Measure.map_sum measurable_sigmaFst.aemeasurable]
  congr 1
  funext n
  rw [Measure.map_smul _ measurable_sigmaFst.aemeasurable, Measure.map_map measurable_sigmaFst (measurable_sigmaMk n)]
  have hconst : (Sigma.fst : PointConfig d → ℕ) ∘
      (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) n) = fun _ => n := by
    funext x
    simp
  rw [hconst, Measure.map_const, measure_univ, one_smul]

end SteinGate
