/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Lag-weighted Cramér–von Mises statistic: measurability

Plan-id: SB-SAC-HYBRID-6 (hybrid block-spatial randomization plan, Phase VI)

**Purpose.** The hybrid exact-calibration theorem
(`HybridBlockSpatialCalibration.lean`, SB-SAC-HYBRID-5) is statistic-agnostic:
it applies to every measurable statistic `Ψ`. This file instantiates the plan's
recommended finite-index lag-weighted CvM statistic and proves its
measurability, so that it can be fed into the abstract hybrid theorem. No
asymptotic distribution, covariance kernel, or compact-operator spectral
theorem is needed for randomization validity.

**Definition.** Let `Lag` be a finite type of lags and let `pairs h` be the
finite set of admissible ordered observation-index pairs for lag `h` (within-
block lags, cross-block lags, missing hours, and later diurnal restrictions
all fit this API without changing the statistic). For data `X : α → ℝ` and
`Y : β → ℝ`, the joint and marginal empirical distribution functions are the
finite counts
`F̂_h(u,v) = |{(a,b) ∈ pairs h : X_a ≤ u, Y_b ≤ v}| / |pairs h|`,
`F̂_{X,h}(u) = |{(a,b) ∈ pairs h : X_a ≤ u}| / |pairs h|`,
`F̂_{Y,h}(v) = |{(a,b) ∈ pairs h : Y_b ≤ v}| / |pairs h|`,
and the statistic is
`Ψ(X,Y) = ∑_h w_h ∫_{[0,1]²} (F̂_h − F̂_{X,h}·F̂_{Y,h})²`.

**Positivity requirement.** The statistical reading uses the normalization by
`|pairs h|`; for a genuine empirical distribution function one requires
`0 < (pairs h).card` for every lag appearing with nonzero weight. The
measurability theorem below does not need this hypothesis (division by zero is
total on ℝ), so the requirement is recorded here rather than in the
statements.

## Roadmap
* `jointEDF`, `marginalXEDF`, `marginalYEDF` — finite-count empirical
  distribution functions per admissible-pair set — ✔
* `lagCvMIntegrand`, `lagCvMStat`, `lagWeightedCvM` — the weighted statistic — ✔
* `measurable_lagWeightedCvM` — the target measurability theorem — ✔
-/
import Mathlib
import SteinGate.CvM.GeneralDCvM

open MeasureTheory
open SteinGate

namespace SteinGate

/-- Data for the `X`-series of a lag pair: one real observation per index in
`α`. -/
abbrev XData (α : Type*) := α → ℝ

/-- Data for the `Y`-series of a lag pair: one real observation per index in
`β`. -/
abbrev YData (β : Type*) := β → ℝ

/-- The joint empirical distribution function of `(X, Y)` at `(u, v)` over the
admissible pairs `pairs`: the fraction of pairs with `X_a ≤ u` and `Y_b ≤ v`. -/
noncomputable def jointEDF {α β : Type*} (pairs : Finset (α × β))
    (X : α → ℝ) (Y : β → ℝ) (u v : ℝ) : ℝ :=
  (((pairs.filter fun ab => X ab.1 ≤ u ∧ Y ab.2 ≤ v).card : ℕ) : ℝ) /
    ((pairs.card : ℕ) : ℝ)

/-- The marginal empirical distribution function of the `X`-coordinate over the
admissible pairs, evaluated at `u`. -/
noncomputable def marginalXEDF {α β : Type*} (pairs : Finset (α × β))
    (X : α → ℝ) (u : ℝ) : ℝ :=
  (((pairs.filter fun ab => X ab.1 ≤ u).card : ℕ) : ℝ) / ((pairs.card : ℕ) : ℝ)

/-- The marginal empirical distribution function of the `Y`-coordinate over the
admissible pairs, evaluated at `v`. -/
noncomputable def marginalYEDF {α β : Type*} (pairs : Finset (α × β))
    (Y : β → ℝ) (v : ℝ) : ℝ :=
  (((pairs.filter fun ab => Y ab.2 ≤ v).card : ℕ) : ℝ) / ((pairs.card : ℕ) : ℝ)

/-- The per-lag CvM integrand at the point `z ∈ [0,1]²`: the squared difference
between the joint empirical CDF and the product of the two marginals. -/
noncomputable def lagCvMIntegrand {α β : Type*} (pairs : Finset (α × β))
    (X : α → ℝ) (Y : β → ℝ) (z : Fin 2 → ℝ) : ℝ :=
  (jointEDF pairs X Y (z 0) (z 1) -
      marginalXEDF pairs X (z 0) * marginalYEDF pairs Y (z 1)) ^ 2

/-- The per-lag Cramér–von Mises functional over the unit square `[0,1]²`. -/
noncomputable def lagCvMStat {α β : Type*} (pairs : Finset (α × β))
    (X : α → ℝ) (Y : β → ℝ) : ℝ :=
  ∫ z in unitCube 2, lagCvMIntegrand pairs X Y z

/-- **Lag-weighted Cramér–von Mises statistic.** The weighted sum over the
finite lag type `Lag` of the per-lag functionals. This is the concrete
statistic `Ψ` that the abstract hybrid calibration theorem
(`hybridBlockSpatial_calibration`, SB-SAC-HYBRID-5) accepts as a measurable
input. -/
noncomputable def lagWeightedCvM {Lag α β : Type*} [Fintype Lag]
    (pairs : Lag → Finset (α × β)) (weights : Lag → ℝ)
    (X : α → ℝ) (Y : β → ℝ) : ℝ :=
  ∑ h : Lag, weights h * lagCvMStat (pairs h) X Y

/-- **Measurability of the lag-weighted CvM statistic.** The map
`(X, Y) ↦ lagWeightedCvM pairs weights X Y` is measurable in the data. Feeding
this into the abstract hybrid calibration theorem (SB-SAC-HYBRID-5) yields
randomization validity for the concrete statistic. The proof is
finite-dimensional: each comparison event `{X_a ≤ u}` / `{Y_b ≤ v}` is
measurable, finite indicator sums make the three empirical distribution
functions measurable in (data, integration point), and the parameterized
integral over the unit square is handled by
`StronglyMeasurable.integral_prod_right'` as in `measurable_omegaBarSqD`
(`ToroidalShiftBootstrap.lean`). -/
theorem measurable_lagWeightedCvM {Lag α β : Type*} [Fintype Lag]
    (pairs : Lag → Finset (α × β)) (weights : Lag → ℝ) :
    Measurable (fun p : XData α × YData β => lagWeightedCvM pairs weights p.1 p.2) := by
  have hStat : ∀ h : Lag,
      Measurable (fun p : XData α × YData β => lagCvMStat (pairs h) p.1 p.2) := by
    intro h
    unfold lagCvMStat
    -- single-coordinate threshold events are measurable in (data, integration point)
    have hleX : ∀ ab : α × β, MeasurableSet
        {q : (XData α × YData β) × (Fin 2 → ℝ) | q.1.1 ab.1 ≤ q.2 0} := by
      intro ab
      exact measurableSet_le
        ((measurable_pi_apply ab.1).comp (measurable_fst.comp measurable_fst))
        ((measurable_pi_apply (0 : Fin 2)).comp measurable_snd)
    have hleY : ∀ ab : α × β, MeasurableSet
        {q : (XData α × YData β) × (Fin 2 → ℝ) | q.1.2 ab.2 ≤ q.2 1} := by
      intro ab
      exact measurableSet_le
        ((measurable_pi_apply ab.2).comp (measurable_snd.comp measurable_fst))
        ((measurable_pi_apply (1 : Fin 2)).comp measurable_snd)
    have hleXY : ∀ ab : α × β, MeasurableSet
        {q : (XData α × YData β) × (Fin 2 → ℝ) |
          q.1.1 ab.1 ≤ q.2 0 ∧ q.1.2 ab.2 ≤ q.2 1} := by
      intro ab
      exact (hleX ab).inter (hleY ab)
    have hjoint : Measurable (fun q : (XData α × YData β) × (Fin 2 → ℝ) =>
        jointEDF (pairs h) q.1.1 q.1.2 (q.2 0) (q.2 1)) := by
      unfold jointEDF
      refine Measurable.div_const ?_ _
      have heq : (fun q : (XData α × YData β) × (Fin 2 → ℝ) =>
          (((pairs h).filter
            (fun ab => q.1.1 ab.1 ≤ q.2 0 ∧ q.1.2 ab.2 ≤ q.2 1)).card : ℝ))
          = fun q => ∑ ab ∈ pairs h,
              if q.1.1 ab.1 ≤ q.2 0 ∧ q.1.2 ab.2 ≤ q.2 1 then (1 : ℝ) else 0 := by
        funext q
        rw [Finset.card_filter]
        push_cast
        rfl
      rw [heq]
      exact Finset.measurable_sum (pairs h) (fun ab _ =>
        Measurable.ite (hleXY ab) measurable_const measurable_const)
    have hmargX : Measurable (fun q : (XData α × YData β) × (Fin 2 → ℝ) =>
        marginalXEDF (pairs h) q.1.1 (q.2 0)) := by
      unfold marginalXEDF
      refine Measurable.div_const ?_ _
      have heq : (fun q : (XData α × YData β) × (Fin 2 → ℝ) =>
          (((pairs h).filter (fun ab => q.1.1 ab.1 ≤ q.2 0)).card : ℝ))
          = fun q => ∑ ab ∈ pairs h,
              if q.1.1 ab.1 ≤ q.2 0 then (1 : ℝ) else 0 := by
        funext q
        rw [Finset.card_filter]
        push_cast
        rfl
      rw [heq]
      exact Finset.measurable_sum (pairs h) (fun ab _ =>
        Measurable.ite (hleX ab) measurable_const measurable_const)
    have hmargY : Measurable (fun q : (XData α × YData β) × (Fin 2 → ℝ) =>
        marginalYEDF (pairs h) q.1.2 (q.2 1)) := by
      unfold marginalYEDF
      refine Measurable.div_const ?_ _
      have heq : (fun q : (XData α × YData β) × (Fin 2 → ℝ) =>
          (((pairs h).filter (fun ab => q.1.2 ab.2 ≤ q.2 1)).card : ℝ))
          = fun q => ∑ ab ∈ pairs h,
              if q.1.2 ab.2 ≤ q.2 1 then (1 : ℝ) else 0 := by
        funext q
        rw [Finset.card_filter]
        push_cast
        rfl
      rw [heq]
      exact Finset.measurable_sum (pairs h) (fun ab _ =>
        Measurable.ite (hleY ab) measurable_const measurable_const)
    have hF : Measurable (fun q : (XData α × YData β) × (Fin 2 → ℝ) =>
        lagCvMIntegrand (pairs h) q.1.1 q.1.2 q.2) := by
      unfold lagCvMIntegrand
      exact (hjoint.sub (hmargX.mul hmargY)).pow_const 2
    have hSM := hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (unitCube 2))
    exact hSM.measurable
  unfold lagWeightedCvM
  refine Finset.measurable_sum Finset.univ (fun h _ => ?_)
  exact Measurable.mul measurable_const (hStat h)

end SteinGate
