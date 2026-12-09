/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The chaining residual's tail probability, via Chebyshev

`CvMChainingResidual.lean` bounds the `K`-level chaining residual `cvmProcessRel (cvmProj dn
K j) n j` only in `L²` (`cvmProcessRel_residual_sq_mean_le`) — a mean-square statement. The
full residual-tightness target (Obligation #11, step `5.` in `OPEN_OBLIGATIONS.md`) needs a
statement **in probability**: `P(|residual| ≥ ε) → 0`. This file supplies exactly that
"sup-norm-vs-`L²` reconciliation" `CvMChainingAssembly.lean`'s own header flagged as missing,
via Chebyshev's inequality (`meas_ge_le_variance_div_sq`, `Probability/Moments/Variance.lean`)
— `cvmProcessRel`'s mean is always `0` (`cvmProcessRel_mean`), so `Var = E[X²]`, and the
existing `L²` bound plugs straight in.
-/
import Mathlib
import SteinGate.CvM.CvMChainingResidual

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Topology

/-- **`cvmProcessRel` is in `L²` (in fact bounded).** -/
theorem cvmProcessRel_memLp {d : ℕ} (l0 : CvMIndex d) {n : ℕ} (j : CvMIndex d) :
    MemLp (cvmProcessRel l0 n j) 2 (cvmSampleMeasure d n) := by
  apply MemLp.of_bound (C := 2 * (n : ℝ).sqrt) (cvmProcessRel_meas l0 n j).aestronglyMeasurable
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_le]
  exact cvmProcessRel_bounded l0 n j ω

/-- **The chaining residual's tail probability, via Chebyshev.** For any `ε > 0`,
`P(|cvmProcessRel (cvmProj dn K j) n j| ≥ ε) ≤ dyadicScale(D,K)² / ε²`. This is the
sup-norm-vs-`L²` reconciliation needed to turn `CvMChainingResidual.lean`'s mean-square bound
into an actual tail-probability statement. -/
theorem cvmProcessRel_residual_prob_le {d : ℕ} {D : ℝ}
    (dn : DyadicNets (Set.univ : Set (CvMIndex d)) D) (j : CvMIndex d) {n : ℕ} (hn : 1 ≤ n)
    (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (cvmSampleMeasure d n) {ω | ε ≤ |cvmProcessRel (cvmProj dn K j) n j ω|}
      ≤ ENNReal.ofReal (dyadicScale D K ^ 2 / ε ^ 2) := by
  set X : (Fin n → (Fin d → ℝ)) → ℝ := cvmProcessRel (cvmProj dn K j) n j with hXdef
  have hmean : (cvmSampleMeasure d n)[X] = 0 := cvmProcessRel_mean (cvmProj dn K j) j n
  have hMemLp : MemLp X 2 (cvmSampleMeasure d n) := cvmProcessRel_memLp (cvmProj dn K j) j
  have hVar_eq : Var[X; cvmSampleMeasure d n]
      = (cvmSampleMeasure d n)[fun ω => (X ω) ^ 2] := by
    rw [variance_eq_integral hMemLp.aestronglyMeasurable.aemeasurable, hmean]
    simp
  have hVar_le : Var[X; cvmSampleMeasure d n] ≤ dyadicScale D K ^ 2 := by
    rw [hVar_eq]; exact cvmProcessRel_residual_sq_mean_le dn j hn K
  have hcheb := meas_ge_le_variance_div_sq hMemLp hε
  simp only [hmean, sub_zero] at hcheb
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right hVar_le (sq_nonneg ε)

/-- **The finite-net residual-sup tail bound, via a union bound.** For a *finite* index set
`J`, `P(sup_{j ∈ J} |cvmProcessRel (cvmProj dn K j) n j| ≥ ε) ≤ |J| · dyadicScale(D,K)²/ε²`.
The finite sup sidesteps the measurability concern the *continuum* sup raises (the event is
a finite union of measurable sets), so this is an honest, reusable building block.

**Honest scope — why this does NOT close the continuum residual gap.** Over the explicit
dyadic net `J := dn.nets K`, `|J| = netCard(K)` grows like `4^{Kd}` while
`dyadicScale(D,K)² = D²·4^{-K}`, so the crude product `|J|·dyadicScale(D,K)² ≍ 4^{K(d-1)}`
does **not** vanish as `K → ∞` for `d ≥ 2` (it is constant only at `d = 1`). This is
precisely why the continuum residual-sup step (Obligation #11) needs a genuinely new
argument — a *refinement/covering* scheme that does not pay the full `netCard(K)` union
cost, an `Lᵖ` (`p > 2`) bound, or a chaining-of-residuals — rather than this crude
full-net union bound. The lemma is the honest baseline those sharper arguments must beat. -/
theorem cvmProcessRel_residual_finiteSup_prob_le {d : ℕ} {D : ℝ}
    (dn : DyadicNets (Set.univ : Set (CvMIndex d)) D) {n : ℕ} (hn : 1 ≤ n)
    (K : ℕ) (J : Finset (CvMIndex d)) {ε : ℝ} (hε : 0 < ε) :
    (cvmSampleMeasure d n) {ω | ∃ j ∈ J, ε ≤ |cvmProcessRel (cvmProj dn K j) n j ω|}
      ≤ (J.card : ENNReal) * ENNReal.ofReal (dyadicScale D K ^ 2 / ε ^ 2) := by
  have hdecomp : {ω | ∃ j ∈ J, ε ≤ |cvmProcessRel (cvmProj dn K j) n j ω|}
      = ⋃ j ∈ J, {ω | ε ≤ |cvmProcessRel (cvmProj dn K j) n j ω|} := by
    ext ω; simp
  rw [hdecomp]
  calc (cvmSampleMeasure d n) (⋃ j ∈ J, {ω | ε ≤ |cvmProcessRel (cvmProj dn K j) n j ω|})
      ≤ ∑ j ∈ J, (cvmSampleMeasure d n) {ω | ε ≤ |cvmProcessRel (cvmProj dn K j) n j ω|} :=
        measure_biUnion_finset_le J _
    _ ≤ ∑ _j ∈ J, ENNReal.ofReal (dyadicScale D K ^ 2 / ε ^ 2) :=
        Finset.sum_le_sum (fun j _ => cvmProcessRel_residual_prob_le dn j hn K hε)
    _ = (J.card : ENNReal) * ENNReal.ofReal (dyadicScale D K ^ 2 / ε ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]

end SteinGate
