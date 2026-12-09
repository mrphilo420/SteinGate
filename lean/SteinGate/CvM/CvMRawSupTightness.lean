/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Uniform sup-norm tightness of the raw process, via the boundary-anchor shortcut

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, WP4's grid/clip-refinement
limit — infrastructure layer 2 of 2 (before `CvMQuadraticLimit.lean`'s assembly). Closes the
"clip error" side condition, phrased in this codebase's established idiom:
`∀ε>0, ∃M≥0, ∃N, ∀n≥N, P*{sup_j|Z_n(j)|>M} ≤ ε`.

## Route

Simpler than reconstructing the full chaining tail (`CvMChainingResidualTailProbability.lean`'s
own header explicitly flags the crude full-net union bound as *not* vanishing for `d ≥ 2` when
`J` is a *refining* dyadic net — but here `J` is a single, *fixed* finite net, chosen once from
the oscillation modulus and never refined, so its cardinality never interacts with `M → ∞`):

1. **Fix a single sufficiently fine net.** `cvmOscillationModulus_asymptoticEquicontinuity`
   gives `δ, N` making the rounding error (at threshold `t = 1`) at most `ε/2` in probability,
   uniformly for `n ≥ N`. Pick `m` with mesh `√(d/m) < δ`, fixing the finite net
   `fixedNet d m` once and for all — independent of the later choice of `M`.
2. **Bound the finite-net maximum.** Union bound + Chebyshev
   (`meas_ge_le_variance_div_sq`, mean `0` via `cvmProcessRel_mean`, uniform-in-`n` second
   moment via `cvmProcessRel_sq_mean` + `CvMCov_abs_le_one`) gives, for any `M₀ > 0`,
   `P{max_{j ∈ net} |Z_n(j)| > M₀} ≤ |net| · 4 / M₀²` — independent of `n ≥ 1`.
3. **Combine.** The full (uncountable) sup is deterministically at most the net max plus the
   oscillation modulus (`ENNReal`-valued, so no measurability of the sup itself is ever
   needed — outer measure of `{ω | M < sup_j |Z_n(j) ω|}` is well-defined for *any* set).
   Choosing `M₀` large enough (fixed net ⟹ `|net|` fixed) kills the union-bound term to
   `≤ ε/2`, matching the oscillation term's `ε/2`.
4. **Transfer to the raw process.** `cvmPath_lStar_eq_cvmRawPath_ae` and `measure_congr`
   move the whole statement from `cvmPath (lStar d) n` to `cvmRawPath n`, with no separate
   scalar base-coordinate CLT needed — the `lStar`-anchored coordinate is exactly `0`
   everywhere on the cube, not merely a.e.
-/
import Mathlib
import SteinGate.CvM.CvMRawProcess
import SteinGate.CvM.CvMPathNet
import SteinGate.CvM.CvMAsymptoticEquicontinuity
import SteinGate.CvM.CvMChainingResidualTailProbability
import SteinGate.CvM.CvMIntegralOperatorLp

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {d : ℕ}

/-! ## The full and net-restricted `ENNReal`-valued sups -/

/-- **The full (uncountable) `ENNReal`-valued sup of `|cvmPath l0 n ω j|`.** Always
well-defined (complete lattice), no boundedness or measurability hypothesis needed. -/
noncomputable def cvmPathSupE {n : ℕ} (l0 : CvMIndex d) (ω : Fin n → (Fin d → ℝ)) : ℝ≥0∞ :=
  ⨆ j : CvMIndex d, ENNReal.ofReal |cvmPath l0 n ω j|

/-- **The finite-net max**, over the fixed dyadic net `fixedNet d m`. -/
noncomputable def cvmNetSupE {n : ℕ} (l0 : CvMIndex d) (m : ℕ) (ω : Fin n → (Fin d → ℝ)) :
    ℝ≥0∞ :=
  (fixedNet d m).sup (fun j => ENNReal.ofReal |cvmPath l0 n ω j|)

theorem cvmNetSupE_le_of_mem {n m : ℕ} (l0 : CvMIndex d) (ω : Fin n → (Fin d → ℝ))
    {a : CvMIndex d} (ha : a ∈ fixedNet d m) :
    ENNReal.ofReal |cvmPath l0 n ω a| ≤ cvmNetSupE l0 m ω :=
  Finset.le_sup (f := fun j => ENNReal.ofReal |cvmPath l0 n ω j|) ha

/-- **The oscillation modulus is nonnegative.** -/
theorem cvmOscillationModulus_nonneg {n : ℕ} (l0 : CvMIndex d) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (ω : Fin n → (Fin d → ℝ)) : 0 ≤ cvmOscillationModulus l0 δ hδ0 ω := by
  unfold cvmOscillationModulus
  rcases Set.eq_empty_or_nonempty {x : ℝ | ∃ j j' : CvMIndex d, ∃ _hj : cvmDist j j' < δ,
      x = |cvmProcessRel l0 n j ω - cvmProcessRel l0 n j' ω|} with hS | hS
  · rw [hS]; simp
  · obtain ⟨x, hxmem⟩ := hS
    obtain ⟨j, j', hjj', hx⟩ := hxmem
    calc (0 : ℝ) ≤ x := hx ▸ abs_nonneg _
      _ ≤ _ := le_csSup (cvmOscillationModulus_bddAbove l0 δ hδ0 ω) ⟨j, j', hjj', hx⟩

/-- **The full sup is bounded by the net max plus the oscillation modulus**, whenever the
net's mesh `√(d/m)` is below the modulus radius `δ`. -/
theorem cvmPathSupE_le_add_oscillation {n m : ℕ} (hm : 0 < m) (l0 : CvMIndex d)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : Real.sqrt ((d : ℝ) / m) < δ) (ω : Fin n → (Fin d → ℝ)) :
    cvmPathSupE l0 ω ≤ cvmNetSupE l0 m ω + ENNReal.ofReal (cvmOscillationModulus l0 δ hδ0 ω) := by
  unfold cvmPathSupE
  refine iSup_le (fun j => ?_)
  have hdiff := abs_cvmPath_sub_cvmPathNet_le l0 n m hm hδ0 hδ ω j
  have htri : |cvmPath l0 n ω j|
      ≤ |cvmPathNet l0 n m ω j| + cvmOscillationModulus l0 δ hδ0 ω := by
    calc |cvmPath l0 n ω j|
        = |cvmPathNet l0 n m ω j + (cvmPath l0 n ω j - cvmPathNet l0 n m ω j)| := by ring_nf
      _ ≤ |cvmPathNet l0 n m ω j| + |cvmPath l0 n ω j - cvmPathNet l0 n m ω j| := abs_add_le _ _
      _ ≤ |cvmPathNet l0 n m ω j| + cvmOscillationModulus l0 δ hδ0 ω := by linarith
  calc ENNReal.ofReal |cvmPath l0 n ω j|
      ≤ ENNReal.ofReal (|cvmPathNet l0 n m ω j| + cvmOscillationModulus l0 δ hδ0 ω) :=
        ENNReal.ofReal_le_ofReal htri
    _ = ENNReal.ofReal |cvmPathNet l0 n m ω j|
          + ENNReal.ofReal (cvmOscillationModulus l0 δ hδ0 ω) :=
        ENNReal.ofReal_add (abs_nonneg _) (cvmOscillationModulus_nonneg l0 δ hδ0 ω)
    _ ≤ cvmNetSupE l0 m ω + ENNReal.ofReal (cvmOscillationModulus l0 δ hδ0 ω) := by
        gcongr
        show ENNReal.ofReal |cvmPath l0 n ω (fixedRound m j)| ≤ cvmNetSupE l0 m ω
        exact cvmNetSupE_le_of_mem l0 ω (fixedRound_mem_fixedNet m j)

/-! ## The single-coordinate, fixed-`l0` Chebyshev tail bound -/

/-- **The single-coordinate Chebyshev tail bound, for a fixed anchor `l0`.** Mirrors
`cvmProcessRel_residual_prob_le`, but without the `cvmProj`-relativization: mean `0`
(`cvmProcessRel_mean`) plus the uniform-in-`n` second-moment bound
(`cvmProcessRel_sq_mean` and `CvMCov_abs_le_one`) give a `3/c²` bound independent of `j, n`. -/
theorem cvmProcessRel_prob_le {n : ℕ} (hn : 1 ≤ n) (l0 j : CvMIndex d) {c : ℝ} (hc : 0 < c) :
    (cvmSampleMeasure d n) {ω | c ≤ |cvmProcessRel l0 n j ω|} ≤ ENNReal.ofReal (4 / c ^ 2) := by
  have hmean : (cvmSampleMeasure d n)[cvmProcessRel l0 n j] = 0 := cvmProcessRel_mean l0 j n
  have hMemLp : MemLp (cvmProcessRel l0 n j) 2 (cvmSampleMeasure d n) := cvmProcessRel_memLp l0 j
  have hVar_eq : Var[cvmProcessRel l0 n j; cvmSampleMeasure d n]
      = (cvmSampleMeasure d n)[fun ω => (cvmProcessRel l0 n j ω) ^ 2] := by
    rw [variance_eq_integral hMemLp.aestronglyMeasurable.aemeasurable, hmean]; simp
  have hVar_le : Var[cvmProcessRel l0 n j; cvmSampleMeasure d n] ≤ 4 := by
    rw [hVar_eq, cvmProcessRel_sq_mean l0 j hn]
    have h1 := abs_le.mp (CvMCov_abs_le_one j j)
    have h2 := abs_le.mp (CvMCov_abs_le_one j l0)
    have h3 := abs_le.mp (CvMCov_abs_le_one l0 l0)
    linarith
  have hcheb := meas_ge_le_variance_div_sq hMemLp hc
  simp only [hmean, sub_zero] at hcheb
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right hVar_le (sq_nonneg c)

/-- **The finite-net max's tail bound, via a union bound.** -/
theorem cvmNetSupE_prob_le {n m : ℕ} (hn : 1 ≤ n) (l0 : CvMIndex d) {M₀ : ℝ} (hM₀ : 0 < M₀) :
    (cvmSampleMeasure d n) {ω | ENNReal.ofReal M₀ < cvmNetSupE l0 m ω}
      ≤ ((fixedNet d m).card : ℝ≥0∞) * ENNReal.ofReal (4 / M₀ ^ 2) := by
  have hsub : {ω | ENNReal.ofReal M₀ < cvmNetSupE l0 m ω}
      ⊆ ⋃ j ∈ fixedNet d m, {ω | M₀ ≤ |cvmPath l0 n ω j|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    unfold cvmNetSupE at hω
    rw [Finset.lt_sup_iff] at hω
    obtain ⟨j, hj, hlt⟩ := hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨j, hj, ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hM₀.le).mp hlt).le⟩
  calc (cvmSampleMeasure d n) {ω | ENNReal.ofReal M₀ < cvmNetSupE l0 m ω}
      ≤ (cvmSampleMeasure d n) (⋃ j ∈ fixedNet d m, {ω | M₀ ≤ |cvmPath l0 n ω j|}) :=
        measure_mono hsub
    _ ≤ ∑ j ∈ fixedNet d m, (cvmSampleMeasure d n) {ω | M₀ ≤ |cvmPath l0 n ω j|} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ fixedNet d m, ENNReal.ofReal (4 / M₀ ^ 2) :=
        Finset.sum_le_sum (fun j _ => cvmProcessRel_prob_le hn l0 j hM₀)
    _ = ((fixedNet d m).card : ℝ≥0∞) * ENNReal.ofReal (4 / M₀ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-! ## The headline assembly, for the fixed anchor `lStar d` -/

/-- **Uniform sup-norm tightness of `cvmPath (lStar d)`.** -/
theorem cvmPath_lStar_sup_tightness (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    ∀ ε > 0, ∃ M : ℝ, 0 ≤ M ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      (cvmSampleMeasure d n) {ω | ENNReal.ofReal M < cvmPathSupE (lStar d) ω}
        ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨δ, hδpos, N1, hN1⟩ :=
    cvmOscillationModulus_asymptoticEquicontinuity hd (lStar d) 1 (by norm_num) (ε / 2)
      (by linarith)
  obtain ⟨m, hm⟩ := exists_nat_gt ((d : ℝ) / δ ^ 2)
  have hdnn : (0 : ℝ) ≤ (d : ℝ) / δ ^ 2 := by positivity
  have hmpos : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := lt_of_le_of_lt hdnn hm
    exact_mod_cast this
  have hmesh : Real.sqrt ((d : ℝ) / m) < δ := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hmpos
    have h1 : (d : ℝ) / m < δ ^ 2 := by
      rw [div_lt_iff₀ hm']
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < δ ^ 2)] at hm
      linarith
    calc Real.sqrt ((d : ℝ) / m) < Real.sqrt (δ ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) h1
      _ = δ := Real.sqrt_sq hδpos.le
  set M₀ : ℝ := Real.sqrt (8 * ((fixedNet d m).card : ℝ) / ε) + 1 with hM₀def
  have hM₀pos : 0 < M₀ := by rw [hM₀def]; positivity
  set M : ℝ := M₀ + 1 with hMdef
  refine ⟨M, ?_, max N1 1, ?_⟩
  · rw [hMdef]; positivity
  intro n hn1
  have hn1' : 1 ≤ n := le_trans (le_max_right N1 1) hn1
  have hn1'' : N1 ≤ n := le_trans (le_max_left N1 1) hn1
  have hkey : {ω : Fin n → Fin d → ℝ | ENNReal.ofReal M < cvmPathSupE (lStar d) ω}
      ⊆ {ω : Fin n → Fin d → ℝ | 1 < cvmOscillationModulus (lStar d) δ hδpos.le ω}
        ∪ {ω : Fin n → Fin d → ℝ | ENNReal.ofReal M₀ < cvmNetSupE (lStar d) m ω} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
    obtain ⟨hosc, hnet⟩ := hcon
    have hbound := cvmPathSupE_le_add_oscillation (n := n) hmpos (lStar d) hδpos.le hmesh ω
    have h1 : ENNReal.ofReal (cvmOscillationModulus (lStar d) δ hδpos.le ω) ≤ ENNReal.ofReal 1 :=
      ENNReal.ofReal_le_ofReal hosc
    have h2 : cvmNetSupE (lStar d) m ω
        + ENNReal.ofReal (cvmOscillationModulus (lStar d) δ hδpos.le ω)
        ≤ ENNReal.ofReal M₀ + ENNReal.ofReal 1 := add_le_add hnet h1
    have h3 : ENNReal.ofReal M₀ + ENNReal.ofReal 1 = ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_add hM₀pos.le (by norm_num), hMdef]
    rw [h3] at h2
    exact absurd (hbound.trans h2) (not_le.mpr hω)
  have hM₀sqsq : 8 * ((fixedNet d m).card : ℝ) / ε ≤ M₀ ^ 2 := by
    have hnn : (0 : ℝ) ≤ 8 * ((fixedNet d m).card : ℝ) / ε := by positivity
    have hM₀sq : Real.sqrt (8 * ((fixedNet d m).card : ℝ) / ε) ≤ M₀ := by
      rw [hM₀def]; linarith
    calc 8 * ((fixedNet d m).card : ℝ) / ε
        = Real.sqrt (8 * ((fixedNet d m).card : ℝ) / ε) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ M₀ ^ 2 := by gcongr
  have hcardterm : ((fixedNet d m).card : ℝ) * (4 / M₀ ^ 2) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ε)] at hM₀sqsq
    have heq : ((fixedNet d m).card : ℝ) * (4 / M₀ ^ 2)
        = (4 * (fixedNet d m).card) / M₀ ^ 2 := by ring
    rw [heq, div_le_iff₀ (by positivity : (0 : ℝ) < M₀ ^ 2)]
    nlinarith [hM₀sqsq]
  have hcardtermE : ((fixedNet d m).card : ℝ≥0∞) * ENNReal.ofReal (4 / M₀ ^ 2)
      ≤ ENNReal.ofReal (ε / 2) := by
    rw [show ((fixedNet d m).card : ℝ≥0∞) * ENNReal.ofReal (4 / M₀ ^ 2)
        = ENNReal.ofReal (((fixedNet d m).card : ℝ) * (4 / M₀ ^ 2)) by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]]
    exact ENNReal.ofReal_le_ofReal hcardterm
  calc (cvmSampleMeasure d n) {ω | ENNReal.ofReal M < cvmPathSupE (lStar d) ω}
      ≤ (cvmSampleMeasure d n)
          ({ω | 1 < cvmOscillationModulus (lStar d) δ hδpos.le ω}
            ∪ {ω | ENNReal.ofReal M₀ < cvmNetSupE (lStar d) m ω}) := measure_mono hkey
    _ ≤ (cvmSampleMeasure d n) {ω | 1 < cvmOscillationModulus (lStar d) δ hδpos.le ω}
          + (cvmSampleMeasure d n) {ω | ENNReal.ofReal M₀ < cvmNetSupE (lStar d) m ω} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        add_le_add (hN1 n hn1'') (le_trans (cvmNetSupE_prob_le hn1' (lStar d) hM₀pos) hcardtermE)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring

/-! ## Transfer to the raw process -/

/-- **The full (uncountable) `ENNReal`-valued sup of `|cvmRawPath n ω j|`.** -/
noncomputable def cvmRawSupE {n : ℕ} (ω : Fin n → (Fin d → ℝ)) : ℝ≥0∞ :=
  ⨆ j : CvMIndex d, ENNReal.ofReal |cvmRawPath n ω j|

/-- **`cvmPathSupE (lStar d)` and `cvmRawSupE` agree `cvmSampleMeasure d n`-almost surely.**
Immediate from `cvmPath_lStar_eq_cvmRawPath_ae` (the two paths agree pointwise on the cube,
hence so do their sups) — no separate raw-process construction is needed. -/
theorem cvmPathSupE_lStar_eq_cvmRawSupE_ae {n : ℕ} :
    ∀ᵐ ω ∂(cvmSampleMeasure d n), cvmPathSupE (lStar d) ω = cvmRawSupE ω := by
  filter_upwards [cvmPath_lStar_eq_cvmRawPath_ae (d := d) (n := n)] with ω hω
  unfold cvmPathSupE cvmRawSupE
  congr 1
  funext j
  rw [show cvmPath (lStar d) n ω j = cvmPath (lStar d) n ω j from rfl]
  congr 2
  exact congrFun hω j

/-- **The headline: uniform sup-norm tightness of `cvmRawPath`.** Transferred from
`cvmPath_lStar_sup_tightness` via the deterministic bridge `cvmPath_lStar_eq_cvmRawPath_ae`
(the `lStar`-anchored coordinate is exactly `0` on the cube, not merely a.e., so no separate
scalar base-coordinate CLT is needed) and `measure_congr` for the a.e.-equal underlying sets. -/
theorem cvmRawPath_sup_tightness (hd : 1 ≤ d) [Nonempty (CvMIndex d)] :
    ∀ ε > 0, ∃ M : ℝ, 0 ≤ M ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      (cvmSampleMeasure d n) {ω | ENNReal.ofReal M < cvmRawSupE ω} ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨M, hM, N, hN⟩ := cvmPath_lStar_sup_tightness hd ε hε
  refine ⟨M, hM, N, fun n hn => ?_⟩
  have hseteq : {ω : Fin n → (Fin d → ℝ) | ENNReal.ofReal M < cvmRawSupE ω}
      =ᵐ[cvmSampleMeasure d n] {ω | ENNReal.ofReal M < cvmPathSupE (lStar d) ω} := by
    filter_upwards [cvmPathSupE_lStar_eq_cvmRawSupE_ae (n := n)] with ω hω
    simp only [Set.mem_setOf_eq, hω]
  rw [measure_congr hseteq]
  exact hN n hn

end SteinGate
