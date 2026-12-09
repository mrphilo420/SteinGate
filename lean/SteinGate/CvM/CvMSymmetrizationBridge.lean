/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The direct (textbook-form) symmetrization inequality for `cvmProcessRel`

`OPEN_OBLIGATIONS.md` Obligation #11 (the residual's continuum-sup vanishing as `K → ∞`)
needs to convert a tail bound on the *Rademacher-conditional* process `radCvmProcessRel`
(which is genuinely sub-Gaussian for all `t ∈ ℝ`, via
`CvMSymmetrization.lean::hasSubgaussianMGF_radCvmProcessRel`) into a tail bound on the
*original* process `cvmProcessRel`. The two-copy outer-probability form
`lean/SteinGate/GineNickl/Symmetrization.lean::symmetrization_chebyshev_outer` takes *two
independent processes* on two separate sample-space factors — structurally different
from the *conditional Rademacher* symmetrization `radCvmProcessRel` actually encodes
(which uses the *same* sample `ω` with an independent fair-coin sign `ε` layered on top,
*not* a fresh copy `ω'` of the data). This file builds the **direct textbook route**
instead (Pollard 1984 Ch. II §3 / van der Vaart & Wellner 1996 Lemma 2.3.6 / Giné-Nickl
2016 Thm 3.1.21).

**Status: complete, `lake build`-clean, zero `sorry`.** The end-to-end result is
`cvmProcessRel_finiteSup_le_radCvmProcessRel` (bottom of the file): for any `l0`, finite
`J : Finset (CvMIndex d)`, and `t > 0` with the half-Chebyshev condition,
```
  (cvmSampleMeasure d n) {∃ j ∈ J, t < |cvmProcessRel l0 n j|}
    ≤ 4 |J| · (cvmSampleMeasure d n).prod (radSampleMeasure n)
        {r | ∃ j ∈ J, t/4 < |radCvmProcessRel l0 j r.1 r.2|}.
```

**Proof outline (4 steps, chained by the end-to-end wiring at the bottom).**

0. **The `J`-restricted sup-tail symmetrization inequality**
   (`cvmProcessRel_finiteSup_symmetrization_finset`): `cvmProcessRel`'s sup-tail over `J`
   is `≤ 2|J| ·` the sup-tail (also over `J`) of the **2-copy empirical process**
   `cvmProcessRel_diff` (with an independent copy `ω'` of the data,
   `cvmProcessRel_diff l0 n j (ω, ω') = (1/√n) ∑ᵢ [cvmIncrement(j,l0,ωᵢ) -
   cvmIncrement(j,l0,ω'ᵢ)]`, on `cvmSampleMeasure d n × cvmSampleMeasure d n`), from the
   elementary set inclusion `{|X|>t} ×ˢ {|X'|≤t/2} ⊆ {|X-X'|>t/2}` plus the half-Chebyshev
   condition `P{|X|>t/2}≤1/2`, unioned over `J`.

1. **The exact law equality, sup-event form**
   (`cvmProcessRel_diff_finiteSup_eq_signedDiff_measure`): `cvmProcessRel_diff`'s sup-tail
   over `J` equals the sup-tail of the Rademacher-*difference* process `∑ᵢεᵢ(Dᵢ-D'ᵢ)`
   over the product `cvmSampleMeasure d n × cvmSampleMeasure d n × radSampleMeasure n`.
   Proved via three composed `MeasurePreserving` maps (`bridgeΦ`, `bridgeΨ`, `bridgeE'`) —
   none depend on `j`, so the marginal (fixed-`j`) law equality
   (`cvmProcessRel_diff_eq_signedDiff_law`) generalizes to the whole sup-event for free,
   via `Set.preimage`/`Measure.map_apply` in place of `Measure.map_map`.

2. **The triangle-inequality split**
   (`signedDiff_finiteSup_le_radCvmProcessRel`): the Rademacher-difference summand is
   *literally* `radCvmProcessRel l0 j ω ε - radCvmProcessRel l0 j ω' ε` (same sign
   sequence `ε`), so `|a-b|≤|a|+|b|` plus a union bound gives its sup-tail `≤ 2 ·`
   `radCvmProcessRel`'s own (unconditional, joint-in-`(ω,ε)`) sup-tail at a halved
   threshold.

Steps 0-2 chain (with a `t/2`, then a further halving to `t/4`, and the `2 · 2 = 4`
constant) into the end-to-end bound above.

**What this does NOT do.** This is the symmetrization *bridge* — the inequality
connecting `cvmProcessRel`'s and `radCvmProcessRel`'s tail behaviors. It does not itself
bound the Rademacher sup-tail *quantitatively* (that needs a genuine sub-Gaussian maximal
inequality applied to `radCvmProcessRel`'s data-dependent parameter, uniformly over a
growing net — the still-open "localization" obstruction documented in
`OPEN_OBLIGATIONS.md` Obligation #11) and does not lift to the continuum (that uses
`cvmProcessRel_le_of_ratPoint_le_unconstrained`, already in the tree).
-/

import Mathlib
import SteinGate.CvM.CvMSymmetrization
import SteinGate.CvM.CvMChainingTelescope
import SteinGate.CvM.CvMChainingResidual
import SteinGate.CvM.CvMChainingResidualTailProbability

namespace SteinGate

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞)` — half-numeral identity, isolated so
the rest of the file can use `gcongr`/`calc` instead of `rw`-ing through it. -/
private lemma ofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
  norm_num

/-! ## The 2-copy empirical process -/

/-- **The 2-copy empirical process** at base point `l0`, target `j`, sample size `n`: the
difference between the empirical means of two independent `n`-samples, defined on the
product measure `cvmSampleMeasure d n × cvmSampleMeasure d n`. The natural intermediate
in the direct symmetrization proof — its law conditional on the data equals the
Rademacher-conditional process's law (by symmetry of the differences). -/
noncomputable def cvmProcessRel_diff {d : ℕ} (l0 j : CvMIndex d) (n : ℕ)
    (p : (Fin n → (Fin d → ℝ)) × (Fin n → (Fin d → ℝ))) : ℝ :=
  cvmProcessRel l0 n j p.1 - cvmProcessRel l0 n j p.2

/-- **`cvmProcessRel_diff` is measurable** — it's a difference of measurable functions
of the two factors separately. -/
theorem cvmProcessRel_diff_meas {d : ℕ} (l0 j : CvMIndex d) {n : ℕ} :
    Measurable (fun p : (Fin n → (Fin d → ℝ)) × (Fin n → (Fin d → ℝ)) =>
      cvmProcessRel_diff l0 j n p) := by
  unfold cvmProcessRel_diff
  have h1 : Measurable fun p : (Fin n → (Fin d → ℝ)) × (Fin n → (Fin d → ℝ)) =>
      cvmProcessRel l0 n j p.1 := (cvmProcessRel_meas l0 n j) |>.comp measurable_fst
  have h2 : Measurable fun p : (Fin n → (Fin d → ℝ)) × (Fin n → (Fin d → ℝ)) =>
      cvmProcessRel l0 n j p.2 := (cvmProcessRel_meas l0 n j) |>.comp measurable_snd
  exact h1.sub h2

/-! ## The per-`j` elementary set inclusion -/

/-- **Per-`j` elementary set inclusion**: on the event `{ω | t < |cvmProcessRel l0 n j
ω|} ∩ {ω' | |cvmProcessRel l0 n j ω'| ≤ t / 2}`, the 2-copy difference exceeds `t/2`
(triangle inequality: `|a - a'| ≥ |a| - |a'| > t - t/2 = t/2`). -/
theorem cvmProcessRel_diff_inclusion_perJ {d : ℕ} (l0 j : CvMIndex d) (n : ℕ) (t : ℝ) :
    {ω | t < |cvmProcessRel l0 n j ω|} ×ˢ {ω' | |cvmProcessRel l0 n j ω'| ≤ t / 2}
      ⊆ {p | t / 2 < |cvmProcessRel_diff l0 j n p|} := by
  rintro ⟨ω, ω'⟩ ⟨hω, hω'⟩
  simp only [Set.mem_ofPred_eq] at hω hω' ⊢
  unfold cvmProcessRel_diff
  have htri : |cvmProcessRel l0 n j ω| - |cvmProcessRel l0 n j ω'|
      ≤ |cvmProcessRel l0 n j ω - cvmProcessRel l0 n j ω'| :=
    abs_sub_abs_le_abs_sub _ _
  linarith

/-! ## The per-`j` elementary inequality (centered form) -/

/-- **The per-`j` elementary inequality** (centered form, with the vdV-W `2` factor). For
iid copies of `cvmProcessRel l0 n j` (the second on a fresh sample `ω'`), and any `t > 0`
such that the half-Chebyshev condition `E[X²] ≤ (t/2)²/2` holds (a `t ≥ 2√(2·Var(X))`
condition),
```
  (cvmSampleMeasure d n) {|cvmProcessRel l0 n j| > t}
    ≤ 2 · (cvmSampleMeasure d n).prod (cvmSampleMeasure d n)
        {|cvmProcessRel_diff l0 n j| > t/2}.
```

**Proof.** Step 1: by the set inclusion `cvmProcessRel_diff_inclusion_perJ`,
`{|X| > t} ×ˢ {|X'| ≤ t/2} ⊆ {|X - X'| > t/2}`. Step 2: the product measure
`μ.prod μ` of the LHS is `μ{|X| > t} · μ{|X'| ≤ t/2}` (using `Measure.prod_prod` on the
two measurable sets). Step 3: the half-Chebyshev condition gives
`μ{|X'| > t/2} ≤ E[X²]/(t/2)² ≤ 1/2`, hence `μ{|X'| ≤ t/2} ≥ 1/2`. Step 4: combine to get
`μ{|X| > t} / 2 ≤ (μ.prod μ) {|X - X'| > t/2}`, multiply by 2. -/
theorem cvmProcessRel_perJ_symmetrization {d : ℕ} (l0 j : CvMIndex d) {n : ℕ} (hn : 1 ≤ n)
    (t : ℝ) (ht : 0 < t)
    (hCheby_half : cvmDist j l0 ^ 2 ≤ (t / 2) ^ 2 / 2) :
    (cvmSampleMeasure d n) {ω | t < |cvmProcessRel l0 n j ω|}
      ≤ 2 * (cvmSampleMeasure d n).prod (cvmSampleMeasure d n)
          {p | t / 2 < |cvmProcessRel_diff l0 j n p|} := by
  set μ := cvmSampleMeasure d n with hμdef
  set X : (Fin n → (Fin d → ℝ)) → ℝ := cvmProcessRel l0 n j with hXdef
  -- `E[X²] ≤ (t/2)²/2` from the L² moment bound and the half-Chebyshev hypothesis.
  have hXVar_le : (μ)[fun ω => (X ω) ^ 2] ≤ cvmDist j l0 ^ 2 := by
    exact cvmProcessRel_sq_mean_le l0 j hn
  have hXVar_half : (μ)[fun ω => (X ω) ^ 2] ≤ (t / 2) ^ 2 / 2 := hXVar_le.trans hCheby_half
  -- The Chebyshev half: `μ{t/2 < |X|} ≤ 1/2`. From the standard `meas_ge_le_variance_div_sq`
  -- (since `E[X] = 0`, the LHS reduces to `|X|`), with the variance bound coming from
  -- the L² moment and the half-Chebyshev hypothesis.
  have hMemLp : MemLp X 2 μ := cvmProcessRel_memLp l0 j
  have hmean : (μ)[X] = 0 := cvmProcessRel_mean l0 j n
  have hVar_eq : Var[X; μ] = (μ)[fun ω => (X ω) ^ 2] := by
    rw [variance_eq_integral hMemLp.aestronglyMeasurable.aemeasurable, hmean]
    simp
  -- `meas_ge_le_variance_div_sq` gives `μ{t/2 ≤ |X - E[X]|} ≤ ENNReal.ofReal (Var/t/2²)`.
  -- Since `E[X] = 0`, the LHS is `μ{t/2 ≤ |X|}`. And `μ{t/2 < |X|} ≤ μ{t/2 ≤ |X|}` (strict ⊆
  -- non-strict). The bound on `Var/t/2²` becomes `1/2` from `hXVar_half`.
  have hcheb : μ {ω | t / 2 ≤ |X ω - (μ)[X]|}
      ≤ ENNReal.ofReal (Var[X; μ] / (t / 2) ^ 2) := by
    have hc : (0 : ℝ) < t / 2 := by positivity
    exact meas_ge_le_variance_div_sq hMemLp hc
  simp only [hmean, sub_zero] at hcheb
  have hkey_div : Var[X; μ] / (t / 2) ^ 2 ≤ 1 / 2 := by
    rw [hVar_eq]
    have h1 : (∫ (x : Fin n → Fin d → ℝ), (fun ω => X ω ^ 2) x ∂μ) / (t / 2) ^ 2
        ≤ ((t / 2) ^ 2 / 2) / (t / 2) ^ 2 :=
      div_le_div_of_nonneg_right hXVar_half (sq_nonneg (t / 2 : ℝ))
    have h2 : ((t / 2 : ℝ) ^ 2 / 2) / (t / 2) ^ 2 = 1 / 2 := by field_simp
    linarith [h1, h2]
  have hCheby : μ {ω | t / 2 < |X ω|} ≤ (1 / 2 : ℝ≥0∞) := by
    have hsub : {ω | t / 2 < |X ω|} ⊆ {ω | t / 2 ≤ |X ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact le_of_lt hω
    calc μ {ω | t / 2 < |X ω|}
        ≤ μ {ω | t / 2 ≤ |X ω|} := measure_mono hsub
      _ ≤ ENNReal.ofReal (Var[X; μ] / (t / 2) ^ 2) := hcheb
      _ ≤ ENNReal.ofReal (1 / 2 : ℝ) := ENNReal.ofReal_le_ofReal hkey_div
      _ = (1 / 2 : ℝ≥0∞) := ofReal_half
  -- Good-event: `μ{|X| ≤ t/2} = 1 - μ{t/2 < |X|} ≥ 1 - 1/2 = 1/2`.
  -- We use `μ{t/2 < |X|} ≤ 1/2` to get the half, then take the complement.
  have hGood : (1 / 2 : ℝ≥0∞) ≤ μ {ω | |X ω| ≤ t / 2} := by
    -- Measurability of the strict-Lt set.
    have hMeas : MeasurableSet {ω | t / 2 < |X ω|} :=
      measurableSet_lt continuous_const.measurable
        (continuous_abs.measurable.comp (cvmProcessRel_meas l0 n j))
    have hcompl : {ω | |X ω| ≤ t / 2} = {ω | t / 2 < |X ω|}ᶜ := by
      ext ω; simp [not_lt]
    rw [hcompl, measure_compl hMeas (measure_ne_top μ _), measure_univ]
    -- `1/2 ≤ 1 - μ{...}` iff `1/2 + μ{...} ≤ 1`. `μ{...} ≤ 1/2` from `hCheby`.
    exact ENNReal.le_sub_of_add_le_left (measure_ne_top _ _)
      (by calc μ {ω | t / 2 < |X ω|} + (1 / 2 : ℝ≥0∞)
              ≤ 1 / 2 + 1 / 2 := by gcongr
            _ = 1 := ENNReal.add_halves 1)
  -- Set inclusion gives the per-`j` elementary inequality.
  have hIncl : {ω | t < |X ω|} ×ˢ {ω' | |X ω'| ≤ t / 2}
      ⊆ {p | t / 2 < |cvmProcessRel_diff l0 j n p|} :=
    cvmProcessRel_diff_inclusion_perJ l0 j n t
  -- Product-measure identity: the LHS has product-measure `μ{|X| > t} · μ{|X| ≤ t/2}`.
  have hMeasGt : MeasurableSet {ω | t < |X ω|} := by
    have hconst : Continuous fun _ : (Fin n → Fin d → ℝ) => (t : ℝ) := continuous_const
    have hXabs : Measurable fun ω => |X ω| := continuous_abs.measurable.comp (cvmProcessRel_meas l0 n j)
    exact measurableSet_lt hconst.measurable hXabs
  have hMeasLe : MeasurableSet {ω | |X ω| ≤ t / 2} := by
    have hXabs : Measurable fun ω => |X ω| := continuous_abs.measurable.comp (cvmProcessRel_meas l0 n j)
    have hconst : Continuous fun _ : (Fin n → Fin d → ℝ) => (t / 2 : ℝ) := continuous_const
    exact measurableSet_le hXabs hconst.measurable
  have hprod : (μ.prod μ) ({ω | t < |X ω|} ×ˢ {ω' | |X ω'| ≤ t / 2})
      = μ {ω | t < |X ω|} * μ {ω' | |X ω'| ≤ t / 2} := by
    exact Measure.prod_prod _ _
  -- Combine: `μ{|X| > t} · 1/2 ≤ μ{|X| > t} · μ{|X| ≤ t/2} ≤ (μ.prod μ) {|X - X'| > t/2}`.
  have hstep : (μ.prod μ) {p | t / 2 < |cvmProcessRel_diff l0 j n p|}
      ≥ μ {ω | t < |X ω|} * μ {ω' | |X ω'| ≤ t / 2} := by
    rw [← hprod]
    exact measure_mono hIncl
  have hstep2 : μ {ω | t < |X ω|} * μ {ω' | |X ω'| ≤ t / 2}
      ≥ μ {ω | t < |X ω|} * (1 / 2 : ℝ≥0∞) := by
    gcongr
  have hstep3 : (μ.prod μ) {p | t / 2 < |cvmProcessRel_diff l0 j n p|}
      ≥ μ {ω | t < |X ω|} * (1 / 2 : ℝ≥0∞) := hstep2.trans hstep
  -- Final bound: `μ{|X| > t} ≤ 2 (μ.prod μ) {|X - X'| > t/2}`.
  have hne : (1 / 2 : ℝ≥0∞) ≠ 0 := by simp
  have hne_top : (μ.prod μ) {p | t / 2 < |cvmProcessRel_diff l0 j n p|} ≠ ⊤ :=
    measure_ne_top _ _
  have hkey : μ {ω | t < |X ω|}
      ≤ (2 : ℝ≥0∞) * (μ.prod μ) {p | t / 2 < |cvmProcessRel_diff l0 j n p|} := by
    -- Isolate `2 * (1/2) = 1`, then rearrange the `*` to pull `μ{...}` out of the `2 * (·)`.
    have h21 : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 := by
      rw [one_div]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    have heq : (2 : ℝ≥0∞) * (μ {ω | t < |X ω|} * (1 / 2 : ℝ≥0∞)) = μ {ω | t < |X ω|} := by
      rw [← mul_assoc, mul_comm (2 : ℝ≥0∞), mul_assoc, h21, mul_one]
    calc μ {ω | t < |X ω|}
        = (2 : ℝ≥0∞) * (μ {ω | t < |X ω|} * (1 / 2 : ℝ≥0∞)) := heq.symm
      _ ≤ (2 : ℝ≥0∞) * (μ.prod μ) {p | t / 2 < |cvmProcessRel_diff l0 j n p|} := by
          gcongr
  exact hkey

/-! ## The sup-tail symmetrization inequality (the main result)

The textbook vdV-W tail form: for any finite index set `J : Finset (CvMIndex d)`, any
`l0 : CvMIndex d`, and any `t > 0` with the (uniform) half-Chebyshev condition for all
`j ∈ J`,
```
  (cvmSampleMeasure d n) {ω | ∃ j ∈ J, t < |cvmProcessRel l0 n j ω|}
    ≤ 2 · |J| · (cvmSampleMeasure d n).prod (cvmSampleMeasure d n)
        {p | ∃ j : CvMIndex d, t / 2 < |cvmProcessRel_diff l0 j n p|}.
```

**Proof.** Union bound: the LHS is `≤ ∑_{j ∈ J} μ{|cvmProcessRel l0 n j| > t}`,
each summand is bounded by `2 · (μ.prod μ) {∃ j', t/2 < |cvmProcessRel_diff|}` by
`cvmProcessRel_perJ_sup_symmetrization`, and the constant factor pulls out. -/

/-- **The per-`j` sup-form symmetrization inequality**: for any single `j` with the
half-Chebyshev condition,
```
  (cvmSampleMeasure d n) {|cvmProcessRel l0 n j| > t}
    ≤ 2 · (cvmSampleMeasure d n).prod (cvmSampleMeasure d n)
        {sup_{j'} |cvmProcessRel_diff l0 n j'| > t/2}.
```
-/
theorem cvmProcessRel_perJ_sup_symmetrization {d : ℕ} (l0 j : CvMIndex d) {n : ℕ} (hn : 1 ≤ n)
    (t : ℝ) (ht : 0 < t)
    (hCheby_half : cvmDist j l0 ^ 2 ≤ (t / 2) ^ 2 / 2) :
    (cvmSampleMeasure d n) {ω | t < |cvmProcessRel l0 n j ω|}
      ≤ 2 * (cvmSampleMeasure d n).prod (cvmSampleMeasure d n)
          {p | ∃ j' : CvMIndex d, t / 2 < |cvmProcessRel_diff l0 j' n p|} := by
  set μ := cvmSampleMeasure d n with hμdef
  have hperJ := cvmProcessRel_perJ_symmetrization l0 j hn t ht hCheby_half
  have hsup : {p | t / 2 < |cvmProcessRel_diff l0 j n p|}
      ⊆ {p | ∃ j' : CvMIndex d, t / 2 < |cvmProcessRel_diff l0 j' n p|} :=
    fun p hp => ⟨j, hp⟩
  calc μ {ω | t < |cvmProcessRel l0 n j ω|}
      ≤ 2 * (μ.prod μ) {p | t / 2 < |cvmProcessRel_diff l0 j n p|} := hperJ
    _ ≤ 2 * (μ.prod μ)
          {p | ∃ j' : CvMIndex d, t / 2 < |cvmProcessRel_diff l0 j' n p|} := by
        gcongr

/-- **The sup-tail symmetrization inequality** (the main result of this file). -/
theorem cvmProcessRel_finiteSup_symmetrization {d : ℕ} (l0 : CvMIndex d) {n : ℕ} (hn : 1 ≤ n)
    (J : Finset (CvMIndex d)) (t : ℝ) (ht : 0 < t)
    (hCheby_half : ∀ j ∈ J, cvmDist j l0 ^ 2 ≤ (t / 2) ^ 2 / 2) :
    (cvmSampleMeasure d n) {ω | ∃ j ∈ J, t < |cvmProcessRel l0 n j ω|}
      ≤ 2 * (J.card : ℝ≥0∞) *
        (cvmSampleMeasure d n).prod (cvmSampleMeasure d n)
          {p | ∃ j : CvMIndex d, t / 2 < |cvmProcessRel_diff l0 j n p|} := by
  set μ := cvmSampleMeasure d n with hμdef
  have hdecomp : {ω | ∃ j ∈ J, t < |cvmProcessRel l0 n j ω|}
      = ⋃ j ∈ J, {ω | t < |cvmProcessRel l0 n j ω|} := by
    ext ω; simp [Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [hdecomp]
  have hperJ : ∀ j ∈ J, μ {ω | t < |cvmProcessRel l0 n j ω|}
      ≤ 2 * (μ.prod μ)
          {p | ∃ j' : CvMIndex d, t / 2 < |cvmProcessRel_diff l0 j' n p|} :=
    fun j hj => cvmProcessRel_perJ_sup_symmetrization l0 j hn t ht (hCheby_half j hj)
  calc μ (⋃ j ∈ J, {ω | t < |cvmProcessRel l0 n j ω|})
      ≤ ∑ j ∈ J, μ {ω | t < |cvmProcessRel l0 n j ω|} :=
        measure_biUnion_finset_le J _
    _ ≤ ∑ _j ∈ J, (2 * (μ.prod μ)
          {p | ∃ j' : CvMIndex d, t / 2 < |cvmProcessRel_diff l0 j' n p|}) :=
        Finset.sum_le_sum hperJ
    _ = (J.card : ℝ≥0∞) *
          (2 * (μ.prod μ)
            {p | ∃ j' : CvMIndex d, t / 2 < |cvmProcessRel_diff l0 j' n p|}) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * (J.card : ℝ≥0∞) *
          (μ.prod μ) {p | ∃ j' : CvMIndex d, t / 2 < |cvmProcessRel_diff l0 j' n p|} := by
        ring

/-- **The `J`-restricted per-`j` sup-form symmetrization inequality** — a tighter cousin
of `cvmProcessRel_perJ_sup_symmetrization`, embedding into the sup over the finite `J`
(given `j ∈ J`) rather than the sup over all of `CvMIndex d`. Needed so the sup-tail
bound composes with the (necessarily finite-index) sup-event form of step 1 below;
`CvMIndex d` itself is uncountable, so a sup-event over all of it isn't the kind of thing
the `Finset`-based machinery (`Finset.measurableSet_biUnion`, `measure_biUnion_finset_le`)
can talk about. -/
theorem cvmProcessRel_perJ_sup_symmetrization_finset {d : ℕ} (l0 j : CvMIndex d) {n : ℕ}
    (hn : 1 ≤ n) (J : Finset (CvMIndex d)) (hjJ : j ∈ J) (t : ℝ) (ht : 0 < t)
    (hCheby_half : cvmDist j l0 ^ 2 ≤ (t / 2) ^ 2 / 2) :
    (cvmSampleMeasure d n) {ω | t < |cvmProcessRel l0 n j ω|}
      ≤ 2 * (cvmSampleMeasure d n).prod (cvmSampleMeasure d n)
          {p | ∃ j' ∈ J, t / 2 < |cvmProcessRel_diff l0 j' n p|} := by
  set μ := cvmSampleMeasure d n with hμdef
  have hperJ := cvmProcessRel_perJ_symmetrization l0 j hn t ht hCheby_half
  have hsup : {p | t / 2 < |cvmProcessRel_diff l0 j n p|}
      ⊆ {p | ∃ j' ∈ J, t / 2 < |cvmProcessRel_diff l0 j' n p|} :=
    fun p hp => ⟨j, hjJ, hp⟩
  calc μ {ω | t < |cvmProcessRel l0 n j ω|}
      ≤ 2 * (μ.prod μ) {p | t / 2 < |cvmProcessRel_diff l0 j n p|} := hperJ
    _ ≤ 2 * (μ.prod μ) {p | ∃ j' ∈ J, t / 2 < |cvmProcessRel_diff l0 j' n p|} := by
        gcongr

/-- **The `J`-restricted sup-tail symmetrization inequality** — the `J`-restricted cousin
of `cvmProcessRel_finiteSup_symmetrization`, needed for the end-to-end wiring at the
bottom of this file. -/
theorem cvmProcessRel_finiteSup_symmetrization_finset {d : ℕ} (l0 : CvMIndex d) {n : ℕ}
    (hn : 1 ≤ n) (J : Finset (CvMIndex d)) (t : ℝ) (ht : 0 < t)
    (hCheby_half : ∀ j ∈ J, cvmDist j l0 ^ 2 ≤ (t / 2) ^ 2 / 2) :
    (cvmSampleMeasure d n) {ω | ∃ j ∈ J, t < |cvmProcessRel l0 n j ω|}
      ≤ 2 * (J.card : ℝ≥0∞) *
        (cvmSampleMeasure d n).prod (cvmSampleMeasure d n)
          {p | ∃ j' ∈ J, t / 2 < |cvmProcessRel_diff l0 j' n p|} := by
  set μ := cvmSampleMeasure d n with hμdef
  have hdecomp : {ω | ∃ j ∈ J, t < |cvmProcessRel l0 n j ω|}
      = ⋃ j ∈ J, {ω | t < |cvmProcessRel l0 n j ω|} := by
    ext ω; simp [Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [hdecomp]
  have hperJ : ∀ j ∈ J, μ {ω | t < |cvmProcessRel l0 n j ω|}
      ≤ 2 * (μ.prod μ) {p | ∃ j' ∈ J, t / 2 < |cvmProcessRel_diff l0 j' n p|} :=
    fun j hj => cvmProcessRel_perJ_sup_symmetrization_finset l0 j hn J hj t ht (hCheby_half j hj)
  calc μ (⋃ j ∈ J, {ω | t < |cvmProcessRel l0 n j ω|})
      ≤ ∑ j ∈ J, μ {ω | t < |cvmProcessRel l0 n j ω|} :=
        measure_biUnion_finset_le J _
    _ ≤ ∑ _j ∈ J, (2 * (μ.prod μ)
          {p | ∃ j' ∈ J, t / 2 < |cvmProcessRel_diff l0 j' n p|}) :=
        Finset.sum_le_sum hperJ
    _ = (J.card : ℝ≥0∞) *
          (2 * (μ.prod μ)
            {p | ∃ j' ∈ J, t / 2 < |cvmProcessRel_diff l0 j' n p|}) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * (J.card : ℝ≥0∞) *
          (μ.prod μ) {p | ∃ j' ∈ J, t / 2 < |cvmProcessRel_diff l0 j' n p|} := by
        ring

/-! ## The 2-copy / Rademacher-difference law-equality (conditional symmetry)

**Correction (2026-07-20, `/deep-research` pass over Sen 2022 / vdV-W 1996 / Pollard 1984
/ Giné-Nickl 2016, `/processed`).** The previous version of this section claimed
`cvmProcessRel_diff` (the 2-copy difference process) has the *same law* as
`radCvmProcessRel` (the Rademacher-weighted *single*-sample process). That is false in
general: `D - D'` (independent copies) and `ε·D` (a fixed magnitude times a random sign)
are different objects — the classical symmetrization fact is instead about `D - D'`
itself, not about `D` alone. The correct textbook route (Pollard 1984 Ch. II §3, vdV-W
1996 Lemma 2.3.6, Giné-Nickl 2016 Thm 3.1.21) is:

1. **Exact law equality** (this section): conditional on the pair `(ω, ω')`, negating a
   coordinate's contribution and swapping which of `ωᵢ, ω'ᵢ` plays which role is a
   measure-preserving involution (since `ωᵢ, ω'ᵢ` are iid). This gives the *exact*
   distributional identity
   ```
     cvmProcessRel_diff l0 j n (ω, ω') =_d (1/√n) ∑ᵢ εᵢ·(cvmIncrement(ωᵢ) - cvmIncrement(ω'ᵢ))
   ```
   over the product `cvmSampleMeasure d n × cvmSampleMeasure d n × radSampleMeasure n`
   (RHS marginalizes to the same law as the LHS since `ε` is independent noise).
2. **Triangle-inequality split** (not yet in this file): the RHS's sup-tail is controlled
   by *two* copies of `radCvmProcessRel`'s own sup-tail via
   `|∑ᵢεᵢ(Dᵢ-D'ᵢ)| ≤ |∑ᵢεᵢDᵢ| + |∑ᵢεᵢD'ᵢ|`, each of which is exactly
   `radCvmProcessRel l0 j ω ε` (resp. with `ω'`) — already sub-Gaussian via
   `CvMSymmetrization.lean::hasSubgaussianMGF_radCvmProcessRel`. This contributes another
   factor of `2` (a union bound), on top of the factor already in
   `cvmProcessRel_finiteSup_symmetrization`.

**This section proves step 1 in full** (`cvmProcessRel_diff_eq_signedDiff_law`), `lake
build`-clean, zero `sorry`. The measure-theoretic crux is the single-coordinate fact
`cvmSwap_map_eq`: pushing `(cvmP d).prod ((cvmP d).prod radMeasure)` forward through the
swap-by-sign map lands exactly on `(cvmP d).prod (cvmP d)`. The `n`-fold lift needs **no
induction**: mathlib's `measurePreserving_pi` lifts a single-coordinate `MeasurePreserving`
map to the whole `Measure.pi` product in one step, and
`MeasurableEquiv.arrowProdEquivProdArrow` (also already in mathlib) relates the resulting
`Fin n → (data × data × sign)` shape to the `(data₁, data₂, sign)`-of-functions shape this
file's other theorems use. Composing these turns the whole `n`-fold law equality into one
*pointwise* algebraic identity (`radSign true = 1`, `radSign false = -1`, case split) plus
bookkeeping via `Measure.map_map` — no new measure-theoretic content beyond the
single-coordinate case. **Step 2 (triangle-inequality split) is now also done** — see
`signedDiff_finiteSup_le_radCvmProcessRel` further down: the Rademacher-difference
summand is *literally* `radCvmProcessRel l0 j ω ε - radCvmProcessRel l0 j ω' ε`
(same signs `ε`, no law-equality argument needed for this step, purely algebra), so a
triangle inequality plus a union bound gives its sup-tail `≤ 2 ·` `radCvmProcessRel`'s
own (unconditional, joint-in-`(ω, ε)`) sup-tail at a halved threshold.

**Steps 0-2 are now fully composed** (see the "Step 1, sup-event form" and "The
end-to-end wiring" sections further down): the sup-event generalization of step 1
(`cvmProcessRel_diff_finiteSup_eq_signedDiff_measure`) and its combination with steps 0
and 2 (`cvmProcessRel_finiteSup_le_radCvmProcessRel`) give the file's main, top-level
result — see the file's own docstring at the top.
-/

/-- **The swap-by-sign map** on one coordinate: given a pair of data points and a sign,
selects `(a, a')` unchanged if the sign is `true`, or the swapped pair `(a', a)` if
`false`. -/
def cvmSwap {d : ℕ} (p : (Fin d → ℝ) × (Fin d → ℝ) × Bool) : (Fin d → ℝ) × (Fin d → ℝ) :=
  if p.2.2 then (p.1, p.2.1) else (p.2.1, p.1)

theorem cvmSwap_meas {d : ℕ} : Measurable (cvmSwap (d := d)) := by
  unfold cvmSwap
  apply Measurable.ite (measurableSet_eq_fun (by fun_prop) (by fun_prop))
  · exact measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  · exact (measurable_fst.comp measurable_snd).prodMk measurable_fst

/-- **The measure-theoretic crux of the symmetrization law-equality.** Pushing the triple
product `(cvmP d) × ((cvmP d) × radMeasure)` forward through `cvmSwap` lands exactly on
`(cvmP d) × (cvmP d)` — i.e. "swap two iid draws according to an independent fair coin"
does not change the joint law of the pair. Proved via `Measure.prod_eq`: it suffices to
check agreement on rectangles, which splits into the `true`/`false` branches of the coin,
each contributing half the mass of the (identical, since `A ↦ B` and `B ↦ A` rectangles
have the same product measure `cvmP d A * cvmP d B`) rectangle value. -/
theorem cvmSwap_map_eq {d : ℕ} :
    ((cvmP d).prod ((cvmP d).prod radMeasure)).map cvmSwap = (cvmP d).prod (cvmP d) := by
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.map_apply cvmSwap_meas (hs.prod ht)]
  have hpre : cvmSwap ⁻¹' (s ×ˢ t)
      = (s ×ˢ t ×ˢ {true}) ∪ (t ×ˢ s ×ˢ {false}) := by
    ext ⟨a, a', b⟩
    unfold cvmSwap
    cases b <;> simp [Set.mem_prod, and_comm]
  rw [hpre]
  have hdisj : Disjoint (s ×ˢ t ×ˢ ({true} : Set Bool)) (t ×ˢ s ×ˢ ({false} : Set Bool)) := by
    apply Set.disjoint_left.mpr
    rintro ⟨a, a', b⟩ ⟨-, -, hb⟩ ⟨-, -, hb'⟩
    simp only [Set.mem_singleton_iff] at hb hb'
    exact absurd (hb ▸ hb' : (true : Bool) = false) (by decide)
  rw [measure_union hdisj (ht.prod (hs.prod (measurableSet_singleton false))),
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  have htrue : radMeasure {true} = (1 / 2 : ℝ≥0∞) := by
    unfold radMeasure
    simp [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply']
  have hfalse : radMeasure {false} = (1 / 2 : ℝ≥0∞) := by
    unfold radMeasure
    simp [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply']
  rw [htrue, hfalse]
  have h2 : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 := by
    rw [one_div]; exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc cvmP d s * (cvmP d t * (1 / 2)) + cvmP d t * (cvmP d s * (1 / 2))
      = cvmP d s * cvmP d t * (2 * (1 / 2)) := by ring
    _ = cvmP d s * cvmP d t := by rw [h2, mul_one]

/-- **`cvmSwap` packaged as a `MeasurePreserving` map** — the `MeasurePreserving`-bundle
form of `cvmSwap_map_eq`, ready to feed into `measurePreserving_pi` for the `n`-fold
lift. -/
theorem cvmSwap_measurePreserving {d : ℕ} :
    MeasurePreserving (cvmSwap (d := d))
      ((cvmP d).prod ((cvmP d).prod radMeasure)) ((cvmP d).prod (cvmP d)) :=
  ⟨cvmSwap_meas, cvmSwap_map_eq⟩

/-- **The `n`-fold law-equality.** The natural generalization of `cvmSwap_map_eq` to `n`
iid coordinates: swapping each of the `n` `(ωᵢ, ω'ᵢ)` pairs independently according to its
own fair coin `εᵢ` does not change the joint law of `(ω, ω')`, and composing this
coordinatewise swap with the pointwise algebraic identity
`cvmIncrement(sel ωᵢ ω'ᵢ εᵢ) - cvmIncrement(sel' ωᵢ ω'ᵢ εᵢ) = radSign(εᵢ)·(cvmIncrement(ωᵢ)
- cvmIncrement(ω'ᵢ))` gives exactly the distributional identity stated below.

**Proof strategy** (no induction on `n` needed — `measurePreserving_pi` lifts the
single-coordinate `cvmSwap_measurePreserving` to all `n` coordinates at once): view the
`n`-fold data `(ω, ω', ε)` as `q : Fin n → (Fin d → ℝ) × (Fin d → ℝ) × Bool` (a
`Measure.pi` of the per-coordinate triple product `μ0`), rather than as three separate
functions. Three measure-preserving maps connect this to the shapes actually used
elsewhere in the file:
- `Ψ := fun q i ↦ cvmSwap (q i)`, `μ0 → μ1` (`Measure.pi` of the per-coordinate *pair*
  product), via `measurePreserving_pi` applied to `cvmSwap_measurePreserving`;
- `E' := MeasurableEquiv.arrowProdEquivProdArrow ... `, unzipping `μ1` into
  `cvmSampleMeasure d n × cvmSampleMeasure d n` (the domain `cvmProcessRel_diff` lives on);
- `Φ`, unzipping `μ0` directly into the theorem's LHS domain (two applications of
  `arrowProdEquivProdArrow`, chained).

The theorem's LHS function `G` and `cvmProcessRel_diff l0 j n ∘ E' ∘ Ψ` agree *pointwise*
on `q` (a case split on each `εᵢ`, using `radSign true = 1`, `radSign false = -1`) — no
further measure theory needed once this algebraic identity and the three
`MeasurePreserving` bundles are in hand; `Measure.map_map` chains the rest. -/
theorem cvmProcessRel_diff_eq_signedDiff_law {d : ℕ} (l0 j : CvMIndex d) (n : ℕ) :
    ((cvmSampleMeasure d n).prod ((cvmSampleMeasure d n).prod (radSampleMeasure n))).map
        (fun p : (Fin n → (Fin d → ℝ)) × (Fin n → (Fin d → ℝ)) × (Fin n → Bool) =>
          (n : ℝ)⁻¹.sqrt * ∑ i, radSign (p.2.2 i) *
            (cvmIncrement j l0 (p.1 i) - cvmIncrement j l0 (p.2.1 i)))
      = ((cvmSampleMeasure d n).prod (cvmSampleMeasure d n)).map (cvmProcessRel_diff l0 j n) := by
  classical
  set μ0 : Measure (Fin n → (Fin d → ℝ) × (Fin d → ℝ) × Bool) :=
    Measure.pi (fun _ : Fin n => (cvmP d).prod ((cvmP d).prod radMeasure)) with hμ0def
  set μ1 : Measure (Fin n → (Fin d → ℝ) × (Fin d → ℝ)) :=
    Measure.pi (fun _ : Fin n => (cvmP d).prod (cvmP d)) with hμ1def
  set G : (Fin n → (Fin d → ℝ)) × (Fin n → (Fin d → ℝ)) × (Fin n → Bool) → ℝ :=
    fun p => (n : ℝ)⁻¹.sqrt * ∑ i, radSign (p.2.2 i) *
      (cvmIncrement j l0 (p.1 i) - cvmIncrement j l0 (p.2.1 i)) with hGdef
  -- `Ψ`: the pointwise `cvmSwap` lift, measure-preserving `μ0 → μ1`.
  set Ψ : (Fin n → (Fin d → ℝ) × (Fin d → ℝ) × Bool) → (Fin n → (Fin d → ℝ) × (Fin d → ℝ)) :=
    fun q i => cvmSwap (q i) with hΨdef
  have hΨpres : MeasurePreserving Ψ μ0 μ1 :=
    measurePreserving_pi (fun _ : Fin n => (cvmP d).prod ((cvmP d).prod radMeasure))
      (fun _ : Fin n => (cvmP d).prod (cvmP d)) (fun _ => cvmSwap_measurePreserving)
  -- `E'`: unzip `Fin n → (data × data)`, measure-preserving `μ1 → μ`.
  set E' := MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) (Fin d → ℝ) (Fin n) with hE'def
  have hE'pres : MeasurePreserving E' μ1
      ((cvmSampleMeasure d n).prod (cvmSampleMeasure d n)) :=
    measurePreserving_arrowProdEquivProdArrow (Fin d → ℝ) (Fin d → ℝ) (Fin n)
      (fun _ => cvmP d) (fun _ => cvmP d)
  -- `E1`, `E2`: two chained unzips, measure-preserving `μ0 → ν` (the theorem's LHS domain).
  set E1 := MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) ((Fin d → ℝ) × Bool) (Fin n)
    with hE1def
  have hE1pres : MeasurePreserving E1 μ0
      ((cvmSampleMeasure d n).prod (Measure.pi (fun _ : Fin n => (cvmP d).prod radMeasure))) :=
    measurePreserving_arrowProdEquivProdArrow (Fin d → ℝ) ((Fin d → ℝ) × Bool) (Fin n)
      (fun _ => cvmP d) (fun _ => (cvmP d).prod radMeasure)
  set E2 := MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) Bool (Fin n) with hE2def
  have hE2pres : MeasurePreserving E2 (Measure.pi (fun _ : Fin n => (cvmP d).prod radMeasure))
      ((cvmSampleMeasure d n).prod (radSampleMeasure n)) :=
    measurePreserving_arrowProdEquivProdArrow (Fin d → ℝ) Bool (Fin n)
      (fun _ => cvmP d) (fun _ => radMeasure)
  set Φ : (Fin n → (Fin d → ℝ) × (Fin d → ℝ) × Bool) →
      (Fin n → (Fin d → ℝ)) × (Fin n → (Fin d → ℝ)) × (Fin n → Bool) :=
    Prod.map id E2 ∘ E1 with hΦdef
  have hΦpres : MeasurePreserving Φ μ0
      ((cvmSampleMeasure d n).prod ((cvmSampleMeasure d n).prod (radSampleMeasure n))) :=
    ((MeasurePreserving.id (cvmSampleMeasure d n)).prod hE2pres).comp hE1pres
  -- The pointwise algebraic identity `G ∘ Φ = cvmProcessRel_diff l0 j n ∘ E' ∘ Ψ`.
  have hpointwise : ∀ q : Fin n → (Fin d → ℝ) × (Fin d → ℝ) × Bool,
      G (Φ q) = cvmProcessRel_diff l0 j n (E' (Ψ q)) := by
    intro q
    rw [hGdef]
    dsimp only
    unfold cvmProcessRel_diff cvmProcessRel
    have hsum : ∑ i, radSign ((Φ q).2.2 i) *
          (cvmIncrement j l0 ((Φ q).1 i) - cvmIncrement j l0 ((Φ q).2.1 i))
        = ∑ i, cvmIncrement j l0 ((E' (Ψ q)).1 i) - ∑ i, cvmIncrement j l0 ((E' (Ψ q)).2 i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      show radSign (q i).2.2 * (cvmIncrement j l0 (q i).1 - cvmIncrement j l0 (q i).2.1)
        = cvmIncrement j l0 (cvmSwap (q i)).1 - cvmIncrement j l0 (cvmSwap (q i)).2
      unfold cvmSwap radSign
      cases (q i).2.2 <;> simp
    rw [hsum]; ring
  -- Chain the `Measure.map_map` equalities through `Φ`, `Ψ`, `E'`.
  have hGmeas : Measurable G := by
    rw [hGdef]
    apply measurable_const.mul
    refine Finset.measurable_sum Finset.univ
      (f := fun i (p : (Fin n → (Fin d → ℝ)) × (Fin n → (Fin d → ℝ)) × (Fin n → Bool)) =>
        radSign (p.2.2 i) * (cvmIncrement j l0 (p.1 i) - cvmIncrement j l0 (p.2.1 i)))
      fun i _ => ?_
    exact (radSign_meas.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))).mul
      (((cvmIncrement_meas j l0).comp ((measurable_pi_apply i).comp measurable_fst)).sub
        ((cvmIncrement_meas j l0).comp
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))))
  have hE'compmeas : Measurable (cvmProcessRel_diff l0 j n ∘ E') :=
    (cvmProcessRel_diff_meas l0 j).comp E'.measurable
  have h1 : (((cvmSampleMeasure d n).prod
      ((cvmSampleMeasure d n).prod (radSampleMeasure n)))).map G
      = μ0.map (fun q => G (Φ q)) := by
    conv_lhs => rw [← hΦpres.map_eq]
    exact Measure.map_map hGmeas hΦpres.measurable
  have h2 : μ0.map (fun q => G (Φ q))
      = μ0.map (fun q => cvmProcessRel_diff l0 j n (E' (Ψ q))) :=
    congrArg μ0.map (funext hpointwise)
  have h3 : μ0.map (fun q => cvmProcessRel_diff l0 j n (E' (Ψ q)))
      = μ1.map (fun q' => cvmProcessRel_diff l0 j n (E' q')) := by
    have hkey := Measure.map_map (μ := μ0) hE'compmeas hΨpres.measurable
    rw [hΨpres.map_eq] at hkey
    exact hkey.symm
  have h4 : μ1.map (fun q' => cvmProcessRel_diff l0 j n (E' q'))
      = ((cvmSampleMeasure d n).prod (cvmSampleMeasure d n)).map (cvmProcessRel_diff l0 j n) := by
    have hkey := Measure.map_map (μ := μ1) (cvmProcessRel_diff_meas l0 j) hE'pres.measurable
    rw [hE'pres.map_eq] at hkey
    exact hkey.symm
  exact h1.trans (h2.trans (h3.trans h4))

/-! ## Step 1, sup-event form

The marginal law equality above is stated for a *fixed* `l0, j`. Combining it with step 0
(`cvmProcessRel_finiteSup_symmetrization_finset`, which needs `cvmProcessRel_diff`'s
*sup*-tail over a finite `J`) and step 2 below (stated for the *sup* of the
signed-difference process) needs the *sup*-event form instead: `μ {∃j∈J,
t<|cvmProcessRel_diff l0 j n p|} = ν {∃j∈J, t<|signedDiff_j q|}`. This follows from the
*same* `Φ`, `Ψ`, `E'` construction as the marginal proof — none of the three maps depend
on `j`, so the pointwise identity `signedDiff_j (Φ q) = cvmProcessRel_diff l0 j n
(E' (Ψ q))` holds for *every* `j` simultaneously — via a `Set.preimage`/`Measure.map_apply`
argument in place of `Measure.map_map` on a single real-valued function. `Φ`, `Ψ`, `E'`
are re-extracted as top-level definitions here (rather than reusing the `set`-local
versions inside the marginal proof above) so this section doesn't need to touch that
already-verified proof. -/

/-- The per-coordinate triple-product measure `Fin n → (data × data × sign)`. -/
noncomputable def bridgeμ0 (d n : ℕ) : Measure (Fin n → (Fin d → ℝ) × (Fin d → ℝ) × Bool) :=
  Measure.pi (fun _ : Fin n => (cvmP d).prod ((cvmP d).prod radMeasure))

/-- The per-coordinate pair-product measure `Fin n → (data × data)`. -/
noncomputable def bridgeμ1 (d n : ℕ) : Measure (Fin n → (Fin d → ℝ) × (Fin d → ℝ)) :=
  Measure.pi (fun _ : Fin n => (cvmP d).prod (cvmP d))

/-- `Ψ`: the pointwise `cvmSwap` lift, `bridgeμ0 d n → bridgeμ1 d n`. -/
noncomputable def bridgeΨ (d n : ℕ) :
    (Fin n → (Fin d → ℝ) × (Fin d → ℝ) × Bool) → (Fin n → (Fin d → ℝ) × (Fin d → ℝ)) :=
  fun q i => cvmSwap (q i)

theorem bridgeΨ_pres (d n : ℕ) :
    MeasurePreserving (bridgeΨ d n) (bridgeμ0 d n) (bridgeμ1 d n) :=
  measurePreserving_pi (fun _ : Fin n => (cvmP d).prod ((cvmP d).prod radMeasure))
    (fun _ : Fin n => (cvmP d).prod (cvmP d)) (fun _ => cvmSwap_measurePreserving)

/-- `E'`: unzip `Fin n → (data × data)`, `bridgeμ1 d n → cvmSampleMeasure d n × cvmSampleMeasure d n`. -/
noncomputable def bridgeE' (d n : ℕ) :=
  MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) (Fin d → ℝ) (Fin n)

theorem bridgeE'_pres (d n : ℕ) : MeasurePreserving (bridgeE' d n) (bridgeμ1 d n)
    ((cvmSampleMeasure d n).prod (cvmSampleMeasure d n)) :=
  measurePreserving_arrowProdEquivProdArrow (Fin d → ℝ) (Fin d → ℝ) (Fin n)
    (fun _ => cvmP d) (fun _ => cvmP d)

/-- `E1`, `E2`: two chained unzips relating `bridgeμ0 d n` to
`cvmSampleMeasure d n × (cvmSampleMeasure d n × radSampleMeasure n)`. -/
noncomputable def bridgeE1 (d n : ℕ) :=
  MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) ((Fin d → ℝ) × Bool) (Fin n)

noncomputable def bridgeE2 (d n : ℕ) :=
  MeasurableEquiv.arrowProdEquivProdArrow (Fin d → ℝ) Bool (Fin n)

theorem bridgeE1_pres (d n : ℕ) : MeasurePreserving (bridgeE1 d n) (bridgeμ0 d n)
    ((cvmSampleMeasure d n).prod (Measure.pi (fun _ : Fin n => (cvmP d).prod radMeasure))) :=
  measurePreserving_arrowProdEquivProdArrow (Fin d → ℝ) ((Fin d → ℝ) × Bool) (Fin n)
    (fun _ => cvmP d) (fun _ => (cvmP d).prod radMeasure)

theorem bridgeE2_pres (d n : ℕ) : MeasurePreserving (bridgeE2 d n)
    (Measure.pi (fun _ : Fin n => (cvmP d).prod radMeasure))
    ((cvmSampleMeasure d n).prod (radSampleMeasure n)) :=
  measurePreserving_arrowProdEquivProdArrow (Fin d → ℝ) Bool (Fin n)
    (fun _ => cvmP d) (fun _ => radMeasure)

/-- `Φ`: unzip `bridgeμ0 d n` directly into
`cvmSampleMeasure d n × (cvmSampleMeasure d n × radSampleMeasure n)`. -/
noncomputable def bridgeΦ (d n : ℕ) :
    (Fin n → (Fin d → ℝ) × (Fin d → ℝ) × Bool) →
      (Fin n → (Fin d → ℝ)) × (Fin n → (Fin d → ℝ)) × (Fin n → Bool) :=
  Prod.map id (bridgeE2 d n) ∘ (bridgeE1 d n)

theorem bridgeΦ_pres (d n : ℕ) : MeasurePreserving (bridgeΦ d n) (bridgeμ0 d n)
    ((cvmSampleMeasure d n).prod ((cvmSampleMeasure d n).prod (radSampleMeasure n))) :=
  ((MeasurePreserving.id (cvmSampleMeasure d n)).prod (bridgeE2_pres d n)).comp
    (bridgeE1_pres d n)

/-- The pointwise algebraic identity, generalized to hold for *every* `j` simultaneously
(none of `bridgeΦ`, `bridgeΨ`, `bridgeE'` depend on `j`) — the fact letting the sup-event
form follow from the same construction as the marginal law equality. -/
theorem bridge_pointwise {d : ℕ} (l0 j : CvMIndex d) {n : ℕ}
    (q : Fin n → (Fin d → ℝ) × (Fin d → ℝ) × Bool) :
    (n : ℝ)⁻¹.sqrt * ∑ i, radSign ((bridgeΦ d n q).2.2 i) *
        (cvmIncrement j l0 ((bridgeΦ d n q).1 i) - cvmIncrement j l0 ((bridgeΦ d n q).2.1 i))
      = cvmProcessRel_diff l0 j n (bridgeE' d n (bridgeΨ d n q)) := by
  unfold cvmProcessRel_diff cvmProcessRel
  have hsum : ∑ i, radSign ((bridgeΦ d n q).2.2 i) *
        (cvmIncrement j l0 ((bridgeΦ d n q).1 i) - cvmIncrement j l0 ((bridgeΦ d n q).2.1 i))
      = ∑ i, cvmIncrement j l0 ((bridgeE' d n (bridgeΨ d n q)).1 i)
        - ∑ i, cvmIncrement j l0 ((bridgeE' d n (bridgeΨ d n q)).2 i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    show radSign (q i).2.2 * (cvmIncrement j l0 (q i).1 - cvmIncrement j l0 (q i).2.1)
      = cvmIncrement j l0 (cvmSwap (q i)).1 - cvmIncrement j l0 (cvmSwap (q i)).2
    unfold cvmSwap radSign
    cases (q i).2.2 <;> simp
  rw [hsum]; ring

/-- **The sup-event form of step 1**: for a finite index set `J`, the sup-tail of
`cvmProcessRel_diff` under `(cvmSampleMeasure d n).prod (cvmSampleMeasure d n)` equals
the sup-tail of the Rademacher-difference process under the triple product measure. -/
theorem cvmProcessRel_diff_finiteSup_eq_signedDiff_measure {d n : ℕ} (l0 : CvMIndex d)
    (J : Finset (CvMIndex d)) (t : ℝ) :
    ((cvmSampleMeasure d n).prod (cvmSampleMeasure d n))
        {p | ∃ j ∈ J, t < |cvmProcessRel_diff l0 j n p|}
      = ((cvmSampleMeasure d n).prod ((cvmSampleMeasure d n).prod (radSampleMeasure n)))
          {q | ∃ j ∈ J, t < |(n : ℝ)⁻¹.sqrt * ∑ i, radSign (q.2.2 i) *
              (cvmIncrement j l0 (q.1 i) - cvmIncrement j l0 (q.2.1 i))|} := by
  set B := {p : (Fin n → (Fin d → ℝ)) × (Fin n → (Fin d → ℝ)) |
      ∃ j ∈ J, t < |cvmProcessRel_diff l0 j n p|} with hBdef
  set A := {q : (Fin n → (Fin d → ℝ)) × (Fin n → (Fin d → ℝ)) × (Fin n → Bool) |
      ∃ j ∈ J, t < |(n : ℝ)⁻¹.sqrt * ∑ i, radSign (q.2.2 i) *
        (cvmIncrement j l0 (q.1 i) - cvmIncrement j l0 (q.2.1 i))|} with hAdef
  have hBmeas : MeasurableSet B := by
    have hBeq : B = ⋃ j ∈ J, {p : (Fin n → (Fin d → ℝ)) × (Fin n → (Fin d → ℝ)) |
        t < |cvmProcessRel_diff l0 j n p|} := by rw [hBdef]; ext p; simp
    rw [hBeq]
    apply Finset.measurableSet_biUnion
    intro j _
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (cvmProcessRel_diff_meas l0 j))
  have hAmeas : MeasurableSet A := by
    have hAeq : A = ⋃ j ∈ J,
        {q : (Fin n → (Fin d → ℝ)) × (Fin n → (Fin d → ℝ)) × (Fin n → Bool) |
          t < |(n : ℝ)⁻¹.sqrt * ∑ i, radSign (q.2.2 i) *
            (cvmIncrement j l0 (q.1 i) - cvmIncrement j l0 (q.2.1 i))|} := by
      rw [hAdef]; ext q; simp
    rw [hAeq]
    apply Finset.measurableSet_biUnion
    intro j _
    apply measurableSet_lt measurable_const
    apply continuous_abs.measurable.comp
    apply measurable_const.mul
    refine Finset.measurable_sum Finset.univ
      (f := fun i (p : (Fin n → (Fin d → ℝ)) × (Fin n → (Fin d → ℝ)) × (Fin n → Bool)) =>
        radSign (p.2.2 i) * (cvmIncrement j l0 (p.1 i) - cvmIncrement j l0 (p.2.1 i)))
      fun i _ => ?_
    exact (radSign_meas.comp
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))).mul
      (((cvmIncrement_meas j l0).comp ((measurable_pi_apply i).comp measurable_fst)).sub
        ((cvmIncrement_meas j l0).comp
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))))
  have hpreimage : (bridgeΦ d n) ⁻¹' A = (bridgeΨ d n) ⁻¹' ((bridgeE' d n) ⁻¹' B) := by
    ext q
    simp only [hAdef, hBdef, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj, ht⟩
      exact ⟨j, hj, by rwa [← bridge_pointwise l0 j q]⟩
    · rintro ⟨j, hj, ht⟩
      exact ⟨j, hj, by rwa [bridge_pointwise l0 j q]⟩
  have hν : ((cvmSampleMeasure d n).prod ((cvmSampleMeasure d n).prod (radSampleMeasure n))) A
      = (bridgeμ0 d n) ((bridgeΦ d n) ⁻¹' A) := by
    rw [← (bridgeΦ_pres d n).map_eq, Measure.map_apply (bridgeΦ_pres d n).measurable hAmeas]
  have hμ : ((cvmSampleMeasure d n).prod (cvmSampleMeasure d n)) B
      = (bridgeμ1 d n) ((bridgeE' d n) ⁻¹' B) := by
    rw [← (bridgeE'_pres d n).map_eq, Measure.map_apply (bridgeE'_pres d n).measurable hBmeas]
  have hμ1 : (bridgeμ1 d n) ((bridgeE' d n) ⁻¹' B)
      = (bridgeμ0 d n) ((bridgeΨ d n) ⁻¹' ((bridgeE' d n) ⁻¹' B)) := by
    rw [← (bridgeΨ_pres d n).map_eq, Measure.map_apply (bridgeΨ_pres d n).measurable
      ((bridgeE'_pres d n).measurable hBmeas)]
  calc ((cvmSampleMeasure d n).prod (cvmSampleMeasure d n)) B
      = (bridgeμ1 d n) ((bridgeE' d n) ⁻¹' B) := hμ
    _ = (bridgeμ0 d n) ((bridgeΨ d n) ⁻¹' ((bridgeE' d n) ⁻¹' B)) := hμ1
    _ = (bridgeμ0 d n) ((bridgeΦ d n) ⁻¹' A) := by rw [hpreimage]
    _ = ((cvmSampleMeasure d n).prod ((cvmSampleMeasure d n).prod (radSampleMeasure n))) A :=
        hν.symm

/-! ## Step 2: the triangle-inequality split down to `radCvmProcessRel`'s own sup-tail

The last piece of the corrected symmetrization plan (see the section docstring above):
the Rademacher-*difference* summand is, pointwise, literally the difference of two
`radCvmProcessRel` values (one per copy of the data, sharing the same sign sequence
`ε`), so a triangle inequality plus a union bound converts a sup-tail bound on the
difference into one on `radCvmProcessRel`'s own (unconditional, joint-in-`(ω,ε)`)
sup-tail, at a halved threshold and a factor of `2`. Combined with
`cvmProcessRel_diff_eq_signedDiff_law` (step 1) and `cvmProcessRel_finiteSup_symmetrization`
(the original per-`j`/per-`J` reduction), this completes the chain from `cvmProcessRel`'s
sup-tail down to `radCvmProcessRel`'s.
-/

/-- **Pointwise identity**: the Rademacher-difference summand *is*, literally, a
difference of two `radCvmProcessRel` values (sharing the same sign sequence `ε`). -/
theorem signedDiff_eq_radCvmProcessRel_sub {d : ℕ} (l0 j : CvMIndex d) {n : ℕ}
    (ω ω' : Fin n → (Fin d → ℝ)) (ε : Fin n → Bool) :
    (n : ℝ)⁻¹.sqrt * ∑ i, radSign (ε i) * (cvmIncrement j l0 (ω i) - cvmIncrement j l0 (ω' i))
      = radCvmProcessRel l0 j ω ε - radCvmProcessRel l0 j ω' ε := by
  unfold radCvmProcessRel
  rw [← mul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- **Measurability of `radCvmProcessRel`, jointly in `(ω, ε)`.** -/
theorem radCvmProcessRel_meas {d : ℕ} (l0 j : CvMIndex d) {n : ℕ} :
    Measurable
      (fun r : (Fin n → (Fin d → ℝ)) × (Fin n → Bool) => radCvmProcessRel l0 j r.1 r.2) := by
  unfold radCvmProcessRel
  apply measurable_const.mul
  refine Finset.measurable_sum Finset.univ
    (f := fun i (r : (Fin n → (Fin d → ℝ)) × (Fin n → Bool)) =>
      cvmIncrement j l0 (r.1 i) * radSign (r.2 i))
    fun i _ => ?_
  exact ((cvmIncrement_meas j l0).comp ((measurable_pi_apply i).comp measurable_fst)).mul
    (radSign_meas.comp ((measurable_pi_apply i).comp measurable_snd))

/-- **The triangle-inequality set inclusion**: if the Rademacher-difference sup-event
holds at threshold `t` for some `j ∈ J`, at least one of the two `radCvmProcessRel`
sup-events (on `ω` or on `ω'`, same `ε`) holds at threshold `t / 2`. -/
theorem signedDiff_finiteSup_inclusion {d n : ℕ} (l0 : CvMIndex d) (J : Finset (CvMIndex d))
    (t : ℝ) :
    {q : (Fin n → (Fin d → ℝ)) × (Fin n → (Fin d → ℝ)) × (Fin n → Bool) |
        ∃ j ∈ J, t < |(n : ℝ)⁻¹.sqrt * ∑ i, radSign (q.2.2 i) *
          (cvmIncrement j l0 (q.1 i) - cvmIncrement j l0 (q.2.1 i))|}
      ⊆ {q | ∃ j ∈ J, t / 2 < |radCvmProcessRel l0 j q.1 q.2.2|}
        ∪ {q | ∃ j ∈ J, t / 2 < |radCvmProcessRel l0 j q.2.1 q.2.2|} := by
  rintro ⟨ω, ω', ε⟩ ⟨j, hj, ht⟩
  rw [signedDiff_eq_radCvmProcessRel_sub] at ht
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hcon1, hcon2⟩ := hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hcon1 hcon2
  have h1 : |radCvmProcessRel l0 j ω ε| ≤ t / 2 := hcon1 j hj
  have h2 : |radCvmProcessRel l0 j ω' ε| ≤ t / 2 := hcon2 j hj
  have habs : |radCvmProcessRel l0 j ω ε - radCvmProcessRel l0 j ω' ε|
      ≤ |radCvmProcessRel l0 j ω ε| + |radCvmProcessRel l0 j ω' ε| := by
    have := abs_add_le (radCvmProcessRel l0 j ω ε) (-(radCvmProcessRel l0 j ω' ε))
    simpa [sub_eq_add_neg] using this
  linarith

/-- **The triangle-inequality split** (step 2, the main result of this section): the
Rademacher-difference sup-tail is bounded by `2` copies of `radCvmProcessRel`'s own,
unconditional (joint-in-`(ω,ε)`) sup-tail, at a halved threshold. -/
theorem signedDiff_finiteSup_le_radCvmProcessRel {d n : ℕ} (l0 : CvMIndex d)
    (J : Finset (CvMIndex d)) (t : ℝ) :
    ((cvmSampleMeasure d n).prod ((cvmSampleMeasure d n).prod (radSampleMeasure n)))
        {q | ∃ j ∈ J, t < |(n : ℝ)⁻¹.sqrt * ∑ i, radSign (q.2.2 i) *
          (cvmIncrement j l0 (q.1 i) - cvmIncrement j l0 (q.2.1 i))|}
      ≤ 2 * ((cvmSampleMeasure d n).prod (radSampleMeasure n))
          {r | ∃ j ∈ J, t / 2 < |radCvmProcessRel l0 j r.1 r.2|} := by
  set ν := (cvmSampleMeasure d n).prod ((cvmSampleMeasure d n).prod (radSampleMeasure n))
    with hνdef
  set E := {r : (Fin n → (Fin d → ℝ)) × (Fin n → Bool) |
      ∃ j ∈ J, t / 2 < |radCvmProcessRel l0 j r.1 r.2|} with hEdef
  have hEmeas : MeasurableSet E := by
    have hEeq : E = ⋃ j ∈ J, {r : (Fin n → (Fin d → ℝ)) × (Fin n → Bool) |
        t / 2 < |radCvmProcessRel l0 j r.1 r.2|} := by
      rw [hEdef]; ext r; simp
    rw [hEeq]
    apply Finset.measurableSet_biUnion
    intro j _
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (radCvmProcessRel_meas l0 j))
  -- Project out `ω'` (the middle factor) — measure-preserving, marginalizing it away.
  set dropω' : (Fin n → (Fin d → ℝ)) × ((Fin n → (Fin d → ℝ)) × (Fin n → Bool)) →
      (Fin n → (Fin d → ℝ)) × (Fin n → Bool) :=
    Prod.map id Prod.snd with hdropω'def
  have hdropω'pres : MeasurePreserving dropω' ν
      ((cvmSampleMeasure d n).prod (radSampleMeasure n)) :=
    (MeasurePreserving.id (cvmSampleMeasure d n)).prod
      (measurePreserving_snd (μ := cvmSampleMeasure d n) (ν := radSampleMeasure n))
  -- Project out `ω` (the first factor) via `Prod.snd` directly.
  have hsndpres : MeasurePreserving (Prod.snd : (Fin n → (Fin d → ℝ)) ×
      ((Fin n → (Fin d → ℝ)) × (Fin n → Bool)) → (Fin n → (Fin d → ℝ)) × (Fin n → Bool))
      ν ((cvmSampleMeasure d n).prod (radSampleMeasure n)) :=
    measurePreserving_snd (μ := cvmSampleMeasure d n)
      (ν := (cvmSampleMeasure d n).prod (radSampleMeasure n))
  have hE1eq : ν (dropω' ⁻¹' E) = ((cvmSampleMeasure d n).prod (radSampleMeasure n)) E :=
    hdropω'pres.measure_preimage hEmeas.nullMeasurableSet
  have hE2eq : ν (Prod.snd ⁻¹' E) = ((cvmSampleMeasure d n).prod (radSampleMeasure n)) E :=
    hsndpres.measure_preimage hEmeas.nullMeasurableSet
  have hincl := signedDiff_finiteSup_inclusion (n := n) l0 J t
  have hset1 : {q : (Fin n → (Fin d → ℝ)) × (Fin n → (Fin d → ℝ)) × (Fin n → Bool) |
      ∃ j ∈ J, t / 2 < |radCvmProcessRel l0 j q.1 q.2.2|} = dropω' ⁻¹' E := by
    ext q; simp [hEdef, hdropω'def]
  have hset2 : {q : (Fin n → (Fin d → ℝ)) × (Fin n → (Fin d → ℝ)) × (Fin n → Bool) |
      ∃ j ∈ J, t / 2 < |radCvmProcessRel l0 j q.2.1 q.2.2|} = Prod.snd ⁻¹' E := by
    ext q; simp [hEdef]
  calc ν {q | ∃ j ∈ J, t < |(n : ℝ)⁻¹.sqrt * ∑ i, radSign (q.2.2 i) *
        (cvmIncrement j l0 (q.1 i) - cvmIncrement j l0 (q.2.1 i))|}
      ≤ ν ((dropω' ⁻¹' E) ∪ (Prod.snd ⁻¹' E)) := by
        rw [← hset1, ← hset2]; exact measure_mono hincl
    _ ≤ ν (dropω' ⁻¹' E) + ν (Prod.snd ⁻¹' E) := measure_union_le _ _
    _ = ((cvmSampleMeasure d n).prod (radSampleMeasure n)) E
        + ((cvmSampleMeasure d n).prod (radSampleMeasure n)) E := by rw [hE1eq, hE2eq]
    _ = 2 * ((cvmSampleMeasure d n).prod (radSampleMeasure n)) E := by ring

/-! ## The end-to-end wiring

Chains step 0 (`cvmProcessRel_finiteSup_symmetrization_finset`), the sup-event form of
step 1 (`cvmProcessRel_diff_finiteSup_eq_signedDiff_measure`), and step 2
(`signedDiff_finiteSup_le_radCvmProcessRel`) into one bound on `cvmProcessRel`'s sup-tail
in terms of `radCvmProcessRel`'s own — the piece `OPEN_OBLIGATIONS.md` Obligation #11
needs to convert a tail bound on the (genuinely sub-Gaussian, via
`CvMSymmetrization.lean::hasSubgaussianMGF_radCvmProcessRel`) Rademacher-conditional
process into one on `cvmProcessRel` itself.
-/

/-- **The end-to-end symmetrization bound.** For any `l0`, finite `J`, and `t > 0` with the
half-Chebyshev condition, `cvmProcessRel`'s sup-tail over `J` is bounded by `4 |J|` times
`radCvmProcessRel`'s own (unconditional, joint-in-`(ω, ε)`) sup-tail at a quartered
threshold. The `2` from step 0 (the vdV-W/Pollard tail-form cushion) and the `2` from
step 2 (the triangle-inequality union bound) multiply to `4`; the `t/2` from step 0 and
the further halving in step 2 compose to `t/4`. -/
theorem cvmProcessRel_finiteSup_le_radCvmProcessRel {d : ℕ} (l0 : CvMIndex d) {n : ℕ}
    (hn : 1 ≤ n) (J : Finset (CvMIndex d)) (t : ℝ) (ht : 0 < t)
    (hCheby_half : ∀ j ∈ J, cvmDist j l0 ^ 2 ≤ (t / 2) ^ 2 / 2) :
    (cvmSampleMeasure d n) {ω | ∃ j ∈ J, t < |cvmProcessRel l0 n j ω|}
      ≤ 4 * (J.card : ℝ≥0∞) * ((cvmSampleMeasure d n).prod (radSampleMeasure n))
          {r | ∃ j ∈ J, t / 4 < |radCvmProcessRel l0 j r.1 r.2|} := by
  have hstep0 := cvmProcessRel_finiteSup_symmetrization_finset l0 hn J t ht hCheby_half
  have hstep1 := cvmProcessRel_diff_finiteSup_eq_signedDiff_measure (n := n) l0 J (t / 2)
  have hstep2 := signedDiff_finiteSup_le_radCvmProcessRel (n := n) l0 J (t / 2)
  have hthr : (t / 2 / 2 : ℝ) = t / 4 := by ring
  rw [hthr] at hstep2
  calc (cvmSampleMeasure d n) {ω | ∃ j ∈ J, t < |cvmProcessRel l0 n j ω|}
      ≤ 2 * (J.card : ℝ≥0∞) * (cvmSampleMeasure d n).prod (cvmSampleMeasure d n)
          {p | ∃ j' ∈ J, t / 2 < |cvmProcessRel_diff l0 j' n p|} := hstep0
    _ = 2 * (J.card : ℝ≥0∞) *
          ((cvmSampleMeasure d n).prod ((cvmSampleMeasure d n).prod (radSampleMeasure n)))
            {q | ∃ j' ∈ J, t / 2 < |(n : ℝ)⁻¹.sqrt * ∑ i, radSign (q.2.2 i) *
                (cvmIncrement j' l0 (q.1 i) - cvmIncrement j' l0 (q.2.1 i))|} := by
        rw [hstep1]
    _ ≤ 2 * (J.card : ℝ≥0∞) *
          (2 * ((cvmSampleMeasure d n).prod (radSampleMeasure n))
            {r | ∃ j' ∈ J, t / 4 < |radCvmProcessRel l0 j' r.1 r.2|}) := by
        gcongr
    _ = 4 * (J.card : ℝ≥0∞) * ((cvmSampleMeasure d n).prod (radSampleMeasure n))
          {r | ∃ j ∈ J, t / 4 < |radCvmProcessRel l0 j r.1 r.2|} := by ring

end SteinGate
