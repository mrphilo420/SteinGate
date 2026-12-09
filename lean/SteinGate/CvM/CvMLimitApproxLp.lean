/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The level-`K` dyadic approximants, packaged as `Lp`-valued and measurable in `G`

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, Work Package 6, the
Hilbert-valued-measurability step (item 5 of the recommended-implementation-order table,
`GeneralDCvMLedgerPlan.tex`). This file starts the "hybrid route" flagged as open in
`CvMLimitHatJointMeasurable.lean`'s header: package the finite approximants
`cvmLimitApprox K` (`CvMLimitHatJointMeasurable.lean`) directly as `Lp ℝ 2 μ`-valued
functions of `G`, and show *that* map is measurable (indeed `AEStronglyMeasurable`) in `G`
— the ingredient the limit argument (a follow-up file) needs to transfer
`AEStronglyMeasurable`-ness to `cvmLimitHatLp` (`CvMLimitHatLp.lean`) itself.

## Route

`cvmLimitApprox K G j = G (fixedRound (4^K) j)` depends on `G` only through its values at
the *finitely* many points of the level-`K` net `fixedNet d (4^K)`. So package it as a
finite linear combination of `indicatorConstLp` step functions,
`cvmLimitApproxCombine K : (fixedNet d (4^K) → ℝ) → Lp ℝ 2 μ`, with domain a genuinely
*finite*-dimensional (hence second-countable, hence separable) space — regardless of
`CvMIndex d` itself being uncountable. `cvmLimitApproxLp K G` is this combination applied
to `G`'s restriction to the net, so its range is contained in the range of the continuous
map `cvmLimitApproxCombine K`, giving `AEStronglyMeasurable` via
`aestronglyMeasurable_iff_aemeasurable_separable` — no assumption about separability of
the ambient `Lp ℝ 2 μ` (or of `CvMIndex d → ℝ`) is ever needed.

## What this closes

* **`cvmLimitApproxCombine`** — the finite-dimensional combination map; **
  `continuous_cvmLimitApproxCombine`** — it is continuous (finite sum of `continuous_apply`
  composed with continuous scalar multiplication by a fixed vector).
* **`cvmLimitApproxLp`** — `cvmLimitApprox K G`, packaged as an `Lp ℝ 2 μ` element, for
  every `K` and `G` (no `MemLp` side condition needed: finite-range functions on a
  probability space are automatically in every `Lp`).
* **`measurable_cvmLimitApproxLp`** — measurable in `G`, for each fixed `K`.
* **`aestronglyMeasurable_cvmLimitApproxLp`** — `AEStronglyMeasurable` in `G`, for each
  fixed `K`, via the finite-dimensional range argument above.
* **`cvmLimitApproxLp_coeFn_ae`** — the coefficient identity: `cvmLimitApproxLp K G`
  coerces back (a.e.) to the original pointwise approximant `cvmLimitApprox K G`.

## What remains open

Transferring `AEStronglyMeasurable`-ness across the `K → ∞` limit to `cvmLimitHatLp`
itself (via `aestronglyMeasurable_of_tendsto_ae` and the already-closed uniform
distance bound `cvmLimitHat_dist_le`, `CvMLimitHatDistBound.lean`) is a follow-up file.
-/
import Mathlib
import SteinGate.CvM.CvMLimitHatJointMeasurable
import SteinGate.CvM.CvMLimitHatDistBound
import SteinGate.CvM.CvMLimitHatLp

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal Classical

variable {d : ℕ} (μ : Measure (CvMIndex d)) [IsProbabilityMeasure μ]

/-- The Borel `MeasurableSpace` structure on `Lp ℝ 2 μ`, from its norm topology — not a
global instance (to avoid clashing with any other `MeasurableSpace` one might register on
an `Lp` space), but needed locally to even state measurability of `Lp`-valued functions. -/
noncomputable local instance : MeasurableSpace (Lp ℝ 2 μ) := borel (Lp ℝ 2 μ)

local instance : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩

/-- **The finite-dimensional combination map.** Given real coefficients indexed by the
level-`K` net (as a `Finset`-coerced `Fintype`), build the corresponding finite linear
combination of unit step functions. -/
noncomputable def cvmLimitApproxCombine (K : ℕ) (c : (fixedNet d (4 ^ K) : Finset (CvMIndex d)) → ℝ) :
    Lp ℝ 2 μ :=
  ∑ a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)),
    c a • indicatorConstLp 2 (measurableSet_fixedRound_eq (4 ^ K) (a : CvMIndex d))
      (measure_ne_top μ _) (1 : ℝ)

/-- **`cvmLimitApproxCombine` is continuous** — a finite sum of (coordinate evaluation) ×
(scalar multiplication by a fixed vector), both continuous. -/
theorem continuous_cvmLimitApproxCombine (K : ℕ) :
    Continuous (cvmLimitApproxCombine μ K) := by
  unfold cvmLimitApproxCombine
  exact continuous_finsetSum _ (fun a _ => (continuous_apply a).smul continuous_const)

/-- **The level-`K` dyadic approximant, packaged as an `Lp` element.** -/
noncomputable def cvmLimitApproxLp (K : ℕ) (G : CvMIndex d → ℝ) : Lp ℝ 2 μ :=
  cvmLimitApproxCombine μ K (fun a => G (a : CvMIndex d))

/-- **Measurability in `G`, for fixed `K`.** `cvmLimitApproxLp K` factors through the
finitely-many coordinate evaluations at the level-`K` net, composed with the continuous
finite-dimensional combination map. -/
theorem measurable_cvmLimitApproxLp (K : ℕ) : Measurable (cvmLimitApproxLp μ K) :=
  (continuous_cvmLimitApproxCombine μ K).measurable.comp
    (Measurable.of_eval (fun a => measurable_pi_apply (a : CvMIndex d)))

/-- **`AEStronglyMeasurable` in `G`, for fixed `K`.** The range of `cvmLimitApproxLp K`
lies in the range of the continuous finite-dimensional combination map, whose domain
(finitely many copies of `ℝ`) is second-countable — hence separable — regardless of the
ordinary uncountability of `CvMIndex d`. -/
theorem aestronglyMeasurable_cvmLimitApproxLp (K : ℕ) :
    AEStronglyMeasurable (cvmLimitApproxLp μ K) (cvmLimitProcess d) := by
  rw [aestronglyMeasurable_iff_aemeasurable_separable]
  refine ⟨(measurable_cvmLimitApproxLp μ K).aemeasurable,
    Set.range (cvmLimitApproxCombine μ K),
    TopologicalSpace.isSeparable_range (continuous_cvmLimitApproxCombine μ K), ?_⟩
  filter_upwards with G
  exact ⟨_, rfl⟩

/-- **A finite `Finset` sum of `Lp` elements coerces (a.e.) to the pointwise sum of
coercions.** General-purpose helper, proved by induction on the finset. -/
theorem Lp_coeFn_finsetSum {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    (⇑(∑ i ∈ s, f i) : CvMIndex d → ℝ) =ᵐ[μ] fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ (2 : ℝ≥0∞) μ] with x hx
    simp only [hx, Pi.zero_apply]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2]

/-- **The coefficient identity**: `cvmLimitApproxLp K G` coerces back (a.e.) to the
original pointwise approximant `cvmLimitApprox K G`. -/
theorem cvmLimitApproxLp_coeFn_ae (K : ℕ) (G : CvMIndex d → ℝ) :
    (cvmLimitApproxLp μ K G : CvMIndex d → ℝ) =ᵐ[μ] cvmLimitApprox K G := by
  unfold cvmLimitApproxLp cvmLimitApproxCombine
  have hstep := Lp_coeFn_finsetSum μ (Finset.univ : Finset (fixedNet d (4 ^ K) : Finset (CvMIndex d)))
    (fun a => G (a : CvMIndex d) •
      indicatorConstLp 2 (measurableSet_fixedRound_eq (4 ^ K) (a : CvMIndex d))
        (measure_ne_top μ _) (1 : ℝ))
  have hterm : ∀ a : (fixedNet d (4 ^ K) : Finset (CvMIndex d)),
      ∀ᵐ x ∂μ, (⇑(G (a : CvMIndex d) •
        indicatorConstLp 2 (measurableSet_fixedRound_eq (4 ^ K) (a : CvMIndex d))
          (measure_ne_top μ _) (1 : ℝ)) : CvMIndex d → ℝ) x =
        if fixedRound (4 ^ K) x = (a : CvMIndex d) then G (a : CvMIndex d) else 0 := by
    intro a
    filter_upwards [Lp.coeFn_smul (G (a : CvMIndex d))
      (indicatorConstLp 2 (measurableSet_fixedRound_eq (4 ^ K) (a : CvMIndex d))
        (measure_ne_top μ _) (1 : ℝ)),
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_fixedRound_eq (4 ^ K) (a : CvMIndex d))
        (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with x hsmul hind
    simp only [hsmul, Pi.smul_apply, hind, Set.indicator_apply, Set.mem_ofPred_eq, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  filter_upwards [hstep, ae_all_iff.2 hterm] with x hx hterms
  simp only [hx]
  rw [Finset.sum_congr rfl (fun a _ => hterms a),
    Finset.sum_coe_sort (fixedNet d (4 ^ K))
      (fun a => if fixedRound (4 ^ K) x = a then G a else 0)]
  exact (cvmLimitApprox_eq_sum K G x).symm

end SteinGate
