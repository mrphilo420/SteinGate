/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# WP5 compactness, step 1: joint continuity of `CvMCov`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 5
(`OPEN_OBLIGATIONS.md` Obligation #13). WP5's boundedness/measurability/`ContinuousLinearMap`
construction, self-adjointness, and positivity are all closed (`CvMIntegralOperatorLp.lean`,
`CvMCovOperatorMeasurable.lean`, `CvMCovOperatorContinuous.lean`,
`CvMCovOperatorSelfAdjoint.lean`, `CvMCovOperatorPositive.lean`). This file is the first
piece of the compactness task, kept in its own module since — per the plan's own risk
assessment — compactness is a separate, larger undertaking than the four items already
closed.

## Mathlib audit (compactness)

Confirms and extends `OPEN_OBLIGATIONS.md`'s Obligation #12 verdict: **no Hilbert–Schmidt or
trace-class API exists** in this pin (zero hits for both names). What *does* exist and is
directly usable:

* `IsCompactOperator` (`Mathlib/Analysis/Normed/Operator/Compact/Basic.lean`), with
  `isCompactOperator_of_tendsto` (operator-norm limits of compact operators are compact —
  the tool a finite-rank/Galerkin approximation route would need) and
  `isCompactOperator_of_locallyCompactSpace_dom`/`_rng` (a continuous linear map to/from a
  finite-dimensional — hence locally compact — space is automatically compact — the tool a
  finite-rank piece's own compactness would come from).
* Arzelà–Ascoli, fully present in three forms (`arzela_ascoli`,
  `ArzelaAscoli.compactSpace_of_isClosedEmbedding`, `Mathlib/Topology/UniformSpace/Ascoli.lean`)
  — confirming the design-pass finding already recorded for a different obligation
  (Obligation #11) that this machinery exists in the tree.

## The chosen route: Mercer/Arzelà–Ascoli, not Galerkin truncation

The plan's own WP7 write-up defaults to a finite-rank kernel-truncation argument
(`Σ u_r ⊗ v_r` approximating `CvMCov` in `L²(μ⊗μ)`, `isCompactOperator_of_tendsto` on the
resulting finite-rank operators). That route needs a genuine *rate* estimate for the
kernel truncation error, which is nontrivial work with no natural truncation scheme handed
to it.

**This file establishes the ingredient for a cleaner, classical alternative.** `CvMIndex d`
is already a `CompactSpace` (`instCompactSpaceCvMIndex`, `CvMEigenTensorGeneralD.lean`).
`continuous_CvMCov` proves `CvMCov` is jointly **continuous** on `CvMIndex d × CvMIndex d`
(not just measurable) — reusing exactly the reindexing trick that closed
`measurable_CvMCov` (`CvMCovOperatorMeasurable.lean`): `Corner d × Corner d` is a finite,
hence `DiscreteTopology`, type, so `continuous_prod_of_discrete_left` reduces joint
continuity to continuity *for each fixed corner pair* — where `crossFactorPair`'s branches
are ordinary continuous `min`/`max`/affine functions once the corners are fixed constants,
exactly mirroring `continuous_CvMCov_slice`'s measurability counterpart
`measurable_CvMCov_slice`.

With continuity (hence, since `CvMIndex d × CvMIndex d` is compact, *uniform* continuity —
`CompactSpace.uniformContinuous_of_continuous`) in hand, the classical Mercer argument
becomes available and needs no rate estimate to be invented from scratch:

1. For `f` in the `L²(μ)` unit ball, `|Tf(j₁) − Tf(j₂)| ≤ ‖CvMCov(j₁,·) − CvMCov(j₂,·)‖_{L²(μ)}
   ≤ ‖CvMCov(j₁,·) − CvMCov(j₂,·)‖_∞` (Cauchy–Schwarz, then sup ≥ L² on a probability
   measure) — and the right side `→ 0` as `j₁ → j₂` *uniformly in `f`*, by uniform
   continuity of `CvMCov`. This is genuine **equicontinuity** of `T(unit ball)` in
   `C(CvMIndex d, ℝ)`.
2. `T(unit ball)` is also uniformly bounded in sup norm (`abs_cvmIntegralOperator_le`,
   already proved).
3. Arzelà–Ascoli ⟹ `T(unit ball)` has compact closure in `C(CvMIndex d, ℝ)` (sup norm).
4. The inclusion `C(CvMIndex d, ℝ) ↪ L²(μ)` is continuous (`μ` a probability measure, sup
   norm dominates `L²` norm) ⟹ the image of a compact set under it is compact ⟹
   `T(unit ball)` has compact closure in `L²(μ)` ⟹ `IsCompactOperator (cvmCovOperator μ)`.

None of steps 1–4 needs new Mathlib infrastructure beyond what the audit above already
confirms is present; each is a routine (if somewhat long) formalization once `Tf`'s
continuity itself is established from `continuous_CvMCov`. **Not attempted here** — left
as the next well-scoped step, now that the audit is done and the route is locked in.

## Roadmap
* `continuous_CvMCov_slice` — ✔ per-fixed-corner-pair continuity
* `continuous_CvMCov` — ✔ **joint continuity, the compactness prerequisite**
* the four-step Mercer/Arzelà–Ascoli argument above — ✗ open, next
-/
import Mathlib
import SteinGate.CvM.CvMCovOperatorPositive
import SteinGate.CvM.CvMEigenTensorGeneralD

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter

/-- `CvMCov`, restricted to a single **fixed** corner pair, is continuous in the two
remaining (continuous) point-arguments — the topological counterpart of
`measurable_CvMCov_slice`. -/
theorem continuous_CvMCov_slice {d : ℕ} (cc : Corner d × Corner d) :
    Continuous (fun pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
      CvMCov (cc.1, pts.1) (cc.2, pts.2)) := by
  unfold CvMCov crossPairProb cornerCdf CvMIndex.pt
  apply Continuous.sub
  · refine continuous_finsetProd Finset.univ
      (f := fun k (pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1)) =>
        crossFactorPair (cc.1 k) (cc.2 k) (pts.1 k : ℝ) (pts.2 k : ℝ))
      fun k _ => ?_
    show Continuous (fun pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
        crossFactorPair (cc.1 k) (cc.2 k) ((pts.1 k : ℝ)) ((pts.2 k : ℝ)))
    have h1 : Continuous (fun pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
        (pts.1 k : ℝ)) := continuous_subtype_val.comp ((continuous_apply k).comp continuous_fst)
    have h2 : Continuous (fun pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
        (pts.2 k : ℝ)) := continuous_subtype_val.comp ((continuous_apply k).comp continuous_snd)
    rcases Bool.eq_false_or_eq_true (cc.1 k) with h1k | h1k <;> rw [h1k] <;>
      rcases Bool.eq_false_or_eq_true (cc.2 k) with h2k | h2k <;> rw [h2k] <;>
      simp only [crossFactorPair] <;> norm_num <;> fun_prop
  · apply Continuous.mul
    · refine continuous_finsetProd Finset.univ
        (f := fun k (pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1)) =>
          if cc.1 k then 1 - (pts.1 k : ℝ) else (pts.1 k : ℝ))
        fun k _ => ?_
      have h1 : Continuous (fun pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
          (pts.1 k : ℝ)) := continuous_subtype_val.comp ((continuous_apply k).comp continuous_fst)
      show Continuous (fun pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
          if cc.1 k then 1 - (pts.1 k : ℝ) else (pts.1 k : ℝ))
      rcases Bool.eq_false_or_eq_true (cc.1 k) with hck | hck <;> rw [hck] <;>
        norm_num <;> fun_prop
    · refine continuous_finsetProd Finset.univ
        (f := fun k (pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1)) =>
          if cc.2 k then 1 - (pts.2 k : ℝ) else (pts.2 k : ℝ))
        fun k _ => ?_
      have h2 : Continuous (fun pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
          (pts.2 k : ℝ)) := continuous_subtype_val.comp ((continuous_apply k).comp continuous_snd)
      show Continuous (fun pts : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
          if cc.2 k then 1 - (pts.2 k : ℝ) else (pts.2 k : ℝ))
      rcases Bool.eq_false_or_eq_true (cc.2 k) with hck | hck <;> rw [hck] <;>
        norm_num <;> fun_prop

/-- **Joint continuity of `CvMCov`** on `CvMIndex d × CvMIndex d` — the prerequisite for the
Mercer/Arzelà–Ascoli compactness argument (see module docstring). Since `Corner d × Corner d`
is finite (hence `DiscreteTopology`), `continuous_prod_of_discrete_left` reduces this to
`continuous_CvMCov_slice`, exactly mirroring how `measurable_CvMCov`
(`CvMCovOperatorMeasurable.lean`) was assembled from `measurable_CvMCov_slice`. -/
theorem continuous_CvMCov {d : ℕ} :
    Continuous (fun p : CvMIndex d × CvMIndex d => CvMCov p.1 p.2) := by
  have hfin : Continuous (fun p :
      (Corner d × Corner d) × ((Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1)) =>
      CvMCov (p.1.1, p.2.1) (p.1.2, p.2.2)) := by
    rw [continuous_prod_of_discrete_left (α := Corner d × Corner d)]
    intro cc
    exact continuous_CvMCov_slice cc
  have heq : (fun p : CvMIndex d × CvMIndex d => CvMCov p.1 p.2)
      = (fun p :
          (Corner d × Corner d) × ((Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1)) =>
          CvMCov (p.1.1, p.2.1) (p.1.2, p.2.2))
        ∘ (fun p : CvMIndex d × CvMIndex d => ((p.1.1, p.2.1), (p.1.2, p.2.2))) := rfl
  rw [heq]
  exact hfin.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
    |>.prodMk ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))

end SteinGate
