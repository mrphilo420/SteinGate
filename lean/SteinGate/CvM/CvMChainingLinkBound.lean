/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Summing the Bernstein-radius bound over the actual chaining links per level

`CvMBernsteinIncrement.lean`'s `cvmProcessRel_max_bernstein` bounds `E[sup_{j∈S} X_n(j)]`
for a finite set `S`, all measured *relative to a single common base point* `l0`. A genuine
chaining-level bound needs more: at dyadic level `k`, `CvMChainingTelescope.lean`'s
`cvmProj` sends *different* indices `j` to potentially *different* nearest coarser-level
net points — the base point varies across the family, not just the target. Grouping links
by shared base point and applying `cvmProcessRel_max_bernstein_radius` block-by-block would
work but needs extra partition bookkeeping (`E[max of block-maxima] ≤ Σ E[block max]`, an
inequality that itself needs justifying since expectation of a max is not additive over a
partition in general).

This file avoids that bookkeeping entirely by generalizing the maximal inequality itself:
`expected_max_bernstein` (`BernsteinMaximal.lean`) is *already* generic over an arbitrary
index type with a per-index (but uniformly-bounded) local cgf hypothesis — nothing in it
requires a common base point. Since `cvmIncrement_local_cgf_bound` (`CvMBernsteinIncrement.
lean`) is *already* stated for arbitrary pairs `(j l : CvMIndex d)`, not tied to a fixed
`l0`, the whole `cvmProcessRel_max_bernstein` derivation ports to an abstract index type
`ι` equipped with two functions `base target : ι → CvMIndex d` (rather than to `ι :=
CvMIndex d × CvMIndex d` directly — an earlier attempt at that literal-pairs formulation
hit a severe elaboration blow-up from nested `Classical.decEq (CvMIndex d)` instances
compounding across the product type; abstracting over `base`/`target` functions sidesteps
`Finset`-decidability on `CvMIndex d × CvMIndex d` altogether, since `Finset.sup'`/
`Finset.le_sup'` need no `DecidableEq` on the *value*-producing index type at all).

`cvmProcessRel_pair_max_bernstein` is that generalization; `cvmProcessRel_pair_max_bernstein_
radius` restates it purely in terms of each index's `cvmDist (target i) (base i)` — the
actual per-level chaining-link bound. The intended instantiation (not carried out here) is
`ι := CvMIndex d`, `base := cvmProj dn k`, `target := id`, at each dyadic level `k`: every
`j : CvMIndex d` contributes exactly one link `(cvmProj dn k j, j)`, and
`cvmProj_succ_dist_le`/`cvmProj_dist_le` supply the needed `cvmDist`-radius control.

**What this does NOT do.** Assembling this per-level bound with `CvMChainingTelescope.
lean`'s telescoping identity into a single finite-`K` (then `K → ∞`) bound on
`E[sup_j (X_n(j) − X_n(l0))]` — which needs, in addition, an actual construction of a
finite index set at each level from `dn` and control of its cardinality via a
cardinality-bounded net — remains open.
-/
import Mathlib
import SteinGate.CvM.CvMBernsteinIncrement
import SteinGate.CvM.CvMBernsteinRadius

namespace SteinGate

open MeasureTheory ProbabilityTheory Real SteinGate

/-- **Pair-indexed Bernstein maximal bound, via abstract `base`/`target` functions.** For a
finite index set `T : Finset ι` (`|T| ≥ 2`) and functions `base target : ι → CvMIndex d`,
the expected maximum of `cvmProcessRel (base i) n (target i)` over `i ∈ T` obeys the
classical two-regime Bernstein rate, scaled by `vmax := sup_{i∈T} (CvMCov (target i)
(target i) − 2·CvMCov (target i) (base i) + CvMCov (base i) (base i))`. Exactly
`cvmProcessRel_max_bernstein`'s derivation, generalized from a single fixed base point to
a per-index one — nothing in `expected_max_bernstein` or `cvmIncrement_local_cgf_bound`
requires a common base point. -/
theorem cvmProcessRel_pair_max_bernstein {d : ℕ} {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} (base target : ι → CvMIndex d)
    {T : Finset ι} (hT : T.Nonempty) (hT_card : 2 ≤ T.card)
    (hv_pos : 0 < T.sup' hT (fun i => CvMCov (target i) (target i)
      - 2 * CvMCov (target i) (base i) + CvMCov (base i) (base i))) :
    ∫ ω, T.sup' hT (fun i => cvmProcessRel (base i) n (target i) ω) ∂(cvmSampleMeasure d n) ≤
      2 * Real.sqrt (T.sup' hT (fun i => CvMCov (target i) (target i)
          - 2 * CvMCov (target i) (base i) + CvMCov (base i) (base i)) * Real.log T.card)
        + 4 * Real.log T.card := by
  set vmax : ℝ := T.sup' hT (fun i => CvMCov (target i) (target i)
      - 2 * CvMCov (target i) (base i) + CvMCov (base i) (base i)) with hvmax_def
  have hX_meas : ∀ i ∈ T, Measurable (fun ω => cvmProcessRel (base i) n (target i) ω) :=
    fun i _ => cvmProcessRel_meas (base i) n (target i)
  have hX_int_basic : ∀ i ∈ T,
      Integrable (fun ω => cvmProcessRel (base i) n (target i) ω) (cvmSampleMeasure d n) :=
    fun i hi => Integrable.of_mem_Icc _ _ (hX_meas i hi).aemeasurable
      (Filter.Eventually.of_forall (cvmProcessRel_bounded (base i) n (target i)))
  have hX_cgf : ∀ i ∈ T, ∀ t : ℝ, |t| ≤ (2 * 1 * 1)⁻¹ →
      cgf (fun ω => cvmProcessRel (base i) n (target i) ω) (cvmSampleMeasure d n) t
        ≤ 1 * t ^ 2 * vmax := by
    intro i hi t ht
    have ht' : |t| ≤ (2 : ℝ)⁻¹ := by norm_num at ht ⊢; linarith
    have hbase := cvmIncrement_local_cgf_bound (target i) (base i) hn ht'
    have hle : CvMCov (target i) (target i) - 2 * CvMCov (target i) (base i)
        + CvMCov (base i) (base i) ≤ vmax :=
      Finset.le_sup' (fun i => CvMCov (target i) (target i) - 2 * CvMCov (target i) (base i)
        + CvMCov (base i) (base i)) hi
    have hstep : t ^ 2 * (CvMCov (target i) (target i) - 2 * CvMCov (target i) (base i)
        + CvMCov (base i) (base i)) ≤ t ^ 2 * vmax := by gcongr
    have heq : (fun ω => cvmProcessRel (base i) n (target i) ω)
        = (fun ω => (n : ℝ)⁻¹.sqrt * ∑ k, cvmIncrement (target i) (base i) (ω k)) := rfl
    rw [heq]
    linarith [hbase, hstep]
  have hX_int_exp : ∀ i ∈ T, ∀ t : ℝ, |t| ≤ (2 * 1 * 1)⁻¹ →
      Integrable (fun ω => Real.exp (t * cvmProcessRel (base i) n (target i) ω))
        (cvmSampleMeasure d n) :=
    fun i _ t _ => integrable_exp_mul_of_mem_Icc
      (cvmProcessRel_meas (base i) n (target i)).aemeasurable
      (Filter.Eventually.of_forall (cvmProcessRel_bounded (base i) n (target i)))
  have hfin := expected_max_bernstein (μ := cvmSampleMeasure d n)
    (X := fun i ω => cvmProcessRel (base i) n (target i) ω)
    (C := 1) (v := vmax) (b := 1) one_pos hv_pos one_pos hT hT_card hX_meas hX_int_basic hX_cgf
    hX_int_exp
  simpa using hfin

/-- **The pair-indexed bound, restated purely in terms of the `cvmDist` radius of each
link.** If every `i ∈ T` satisfies `cvmDist (target i) (base i) ≤ r` — exactly the
geometric control `cvmProj_succ_dist_le` supplies for a level's chaining links — the
expected maximum is at most `2r·√(log|T|) + 4·log|T|`. This is the actual per-level
chaining-link bound. -/
theorem cvmProcessRel_pair_max_bernstein_radius {d : ℕ} {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} (base target : ι → CvMIndex d)
    {T : Finset ι} (hT : T.Nonempty) (hT_card : 2 ≤ T.card)
    (hv_pos : 0 < T.sup' hT (fun i => CvMCov (target i) (target i)
      - 2 * CvMCov (target i) (base i) + CvMCov (base i) (base i)))
    {r : ℝ} (hr : ∀ i ∈ T, cvmDist (target i) (base i) ≤ r) :
    ∫ ω, T.sup' hT (fun i => cvmProcessRel (base i) n (target i) ω) ∂(cvmSampleMeasure d n) ≤
      2 * r * Real.sqrt (Real.log T.card) + 4 * Real.log T.card := by
  set vmax : ℝ := T.sup' hT (fun i => CvMCov (target i) (target i)
      - 2 * CvMCov (target i) (base i) + CvMCov (base i) (base i)) with hvmax_def
  have hex := hT
  obtain ⟨i0, hi0T⟩ := hex
  have hr_nonneg : 0 ≤ r := (cvmDist_nonneg (target i0) (base i0)).trans (hr i0 hi0T)
  have hvmax_le : vmax ≤ r ^ 2 := by
    rw [hvmax_def]
    apply Finset.sup'_le
    intro i hi
    exact (CvMCov_diff_le_cvmDist_sq (target i) (base i)).trans
      (by nlinarith [hr i hi, cvmDist_nonneg (target i) (base i)])
  have hlog_nonneg : (0 : ℝ) ≤ Real.log T.card :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_of_lt (by omega : 1 < T.card))
  have hbase := cvmProcessRel_pair_max_bernstein hn base target hT hT_card hv_pos
  refine hbase.trans ?_
  have hsqrt_mono : Real.sqrt (vmax * Real.log T.card) ≤ Real.sqrt (r ^ 2 * Real.log T.card) :=
    Real.sqrt_le_sqrt (by nlinarith [hlog_nonneg])
  have hrw : Real.sqrt (r ^ 2 * Real.log T.card) = r * Real.sqrt (Real.log T.card) := by
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_nonneg]
  linarith [hsqrt_mono, hrw ▸ hsqrt_mono]

/-- **The `√n`-widened pair-indexed Bernstein maximal bound.** Same as
`cvmProcessRel_pair_max_bernstein`, but built on `cvmIncrement_local_cgf_bound_widened`'s wider
domain (`b := (n:ℝ).sqrt⁻¹` instead of the fixed `b := 1`) — giving a linear-term coefficient
`4/√n` that *shrinks* with `n`, instead of the fixed `4` the unwidened version has. This is
what lets a finite chaining sum (`CvMChainingPerLevelBound.lean`) stay controlled as the
chaining depth `K` is allowed to grow with `n` (Obligation #11's `K(n)` plan), rather than
requiring `K → ∞` for a fixed `n` (which diverges). -/
theorem cvmProcessRel_pair_max_bernstein_widened {d : ℕ} {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} (base target : ι → CvMIndex d)
    {T : Finset ι} (hT : T.Nonempty) (hT_card : 2 ≤ T.card)
    (hv_pos : 0 < T.sup' hT (fun i => CvMCov (target i) (target i)
      - 2 * CvMCov (target i) (base i) + CvMCov (base i) (base i))) :
    ∫ ω, T.sup' hT (fun i => cvmProcessRel (base i) n (target i) ω) ∂(cvmSampleMeasure d n) ≤
      2 * Real.sqrt (T.sup' hT (fun i => CvMCov (target i) (target i)
          - 2 * CvMCov (target i) (base i) + CvMCov (base i) (base i)) * Real.log T.card)
        + 4 * (n : ℝ).sqrt⁻¹ * Real.log T.card := by
  set vmax : ℝ := T.sup' hT (fun i => CvMCov (target i) (target i)
      - 2 * CvMCov (target i) (base i) + CvMCov (base i) (base i)) with hvmax_def
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hb_pos : (0 : ℝ) < (n : ℝ).sqrt⁻¹ := by positivity
  have hdomain_eq : (2 * (1 : ℝ) * (n : ℝ).sqrt⁻¹)⁻¹ = (n : ℝ).sqrt * (2 : ℝ)⁻¹ := by
    rw [show (2 : ℝ) * 1 * (n : ℝ).sqrt⁻¹ = (n : ℝ).sqrt⁻¹ * 2 from by ring, mul_inv,
      inv_inv]
  have hX_meas : ∀ i ∈ T, Measurable (fun ω => cvmProcessRel (base i) n (target i) ω) :=
    fun i _ => cvmProcessRel_meas (base i) n (target i)
  have hX_int_basic : ∀ i ∈ T,
      Integrable (fun ω => cvmProcessRel (base i) n (target i) ω) (cvmSampleMeasure d n) :=
    fun i hi => Integrable.of_mem_Icc _ _ (hX_meas i hi).aemeasurable
      (Filter.Eventually.of_forall (cvmProcessRel_bounded (base i) n (target i)))
  have hX_cgf : ∀ i ∈ T, ∀ t : ℝ, |t| ≤ (2 * 1 * (n : ℝ).sqrt⁻¹)⁻¹ →
      cgf (fun ω => cvmProcessRel (base i) n (target i) ω) (cvmSampleMeasure d n) t
        ≤ 1 * t ^ 2 * vmax := by
    intro i hi t ht
    rw [hdomain_eq] at ht
    have hbase := cvmIncrement_local_cgf_bound_widened (target i) (base i) hn ht
    have hle : CvMCov (target i) (target i) - 2 * CvMCov (target i) (base i)
        + CvMCov (base i) (base i) ≤ vmax :=
      Finset.le_sup' (fun i => CvMCov (target i) (target i) - 2 * CvMCov (target i) (base i)
        + CvMCov (base i) (base i)) hi
    have hstep : t ^ 2 * (CvMCov (target i) (target i) - 2 * CvMCov (target i) (base i)
        + CvMCov (base i) (base i)) ≤ t ^ 2 * vmax := by gcongr
    have heq : (fun ω => cvmProcessRel (base i) n (target i) ω)
        = (fun ω => (n : ℝ)⁻¹.sqrt * ∑ k, cvmIncrement (target i) (base i) (ω k)) := rfl
    rw [heq]
    linarith [hbase, hstep]
  have hX_int_exp : ∀ i ∈ T, ∀ t : ℝ, |t| ≤ (2 * 1 * (n : ℝ).sqrt⁻¹)⁻¹ →
      Integrable (fun ω => Real.exp (t * cvmProcessRel (base i) n (target i) ω))
        (cvmSampleMeasure d n) :=
    fun i _ t _ => integrable_exp_mul_of_mem_Icc
      (cvmProcessRel_meas (base i) n (target i)).aemeasurable
      (Filter.Eventually.of_forall (cvmProcessRel_bounded (base i) n (target i)))
  have hfin := expected_max_bernstein (μ := cvmSampleMeasure d n)
    (X := fun i ω => cvmProcessRel (base i) n (target i) ω)
    (C := 1) (v := vmax) (b := (n : ℝ).sqrt⁻¹) one_pos hv_pos hb_pos hT hT_card hX_meas
    hX_int_basic hX_cgf hX_int_exp
  simpa using hfin

/-- **The widened bound, restated purely in terms of the `cvmDist` radius of each link.**
The `√n`-widened analogue of `cvmProcessRel_pair_max_bernstein_radius`. -/
theorem cvmProcessRel_pair_max_bernstein_radius_widened {d : ℕ} {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} (base target : ι → CvMIndex d)
    {T : Finset ι} (hT : T.Nonempty) (hT_card : 2 ≤ T.card)
    (hv_pos : 0 < T.sup' hT (fun i => CvMCov (target i) (target i)
      - 2 * CvMCov (target i) (base i) + CvMCov (base i) (base i)))
    {r : ℝ} (hr : ∀ i ∈ T, cvmDist (target i) (base i) ≤ r) :
    ∫ ω, T.sup' hT (fun i => cvmProcessRel (base i) n (target i) ω) ∂(cvmSampleMeasure d n) ≤
      2 * r * Real.sqrt (Real.log T.card) + 4 * (n : ℝ).sqrt⁻¹ * Real.log T.card := by
  set vmax : ℝ := T.sup' hT (fun i => CvMCov (target i) (target i)
      - 2 * CvMCov (target i) (base i) + CvMCov (base i) (base i)) with hvmax_def
  have hex := hT
  obtain ⟨i0, hi0T⟩ := hex
  have hr_nonneg : 0 ≤ r := (cvmDist_nonneg (target i0) (base i0)).trans (hr i0 hi0T)
  have hvmax_le : vmax ≤ r ^ 2 := by
    rw [hvmax_def]
    apply Finset.sup'_le
    intro i hi
    exact (CvMCov_diff_le_cvmDist_sq (target i) (base i)).trans
      (by nlinarith [hr i hi, cvmDist_nonneg (target i) (base i)])
  have hlog_nonneg : (0 : ℝ) ≤ Real.log T.card :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_of_lt (by omega : 1 < T.card))
  have hbase := cvmProcessRel_pair_max_bernstein_widened hn base target hT hT_card hv_pos
  refine hbase.trans ?_
  have hsqrt_mono : Real.sqrt (vmax * Real.log T.card) ≤ Real.sqrt (r ^ 2 * Real.log T.card) :=
    Real.sqrt_le_sqrt (by nlinarith [hlog_nonneg])
  have hrw : Real.sqrt (r ^ 2 * Real.log T.card) = r * Real.sqrt (Real.log T.card) := by
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_nonneg]
  linarith [hsqrt_mono, hrw ▸ hsqrt_mono]

end SteinGate
