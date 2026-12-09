/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Bernstein/Chernoff tails for the empirical link variance and the cell counts

Step G1 of the Obligation #11 steps 2–3 assembly (design doc
`2026-07-21-obligation11-steps23-fixed-net-design.md`, §8): the Chebyshev tails of
`CvMEmpiricalVariance.lean` and the binomial-moment tails of `CvMResidualCount*.lean`
are polynomial in `1/n`, which caps the chaining depth too early. This file upgrades
both to exponential tails by combining the tree's own Bennett-type cgf machinery
(`BennettLocalCgf.lean::local_cgf_bound_of_iid_bounded_centered_sum_widened` — valid on
the wide domain `|t| ≤ √n/b`) with mathlib's Chernoff bound
(`ProbabilityTheory.measure_ge_le_exp_cgf`):

- `iid_sum_chernoff_upper` — the generic engine: for iid centered `|Z| ≤ b` variables
  with common second moment `v`, `P((1/√n)·ΣZ ≥ s) ≤ exp(−t·s + t²·v)` for any chosen
  `0 ≤ t ≤ √n/b`;
- `empVarSq_bernstein_tail` — `P(empVarSq ≥ 2ε²) ≤ exp(−n·ε²/32)` when
  `cvmDistSq a b ≤ ε²` (at `t := √n/16`) — the middle-link variance-failure bound that
  lets the chaining depth reach `m ~ n^{3/4}`;
- `cellCount_chernoff_tail` — `P(cellCount ≥ ℓ) ≤ d·(m+1)·e^{−λ}` whenever
  `ℓ ≥ 3n/m + λ` (at `t := √n`) — replacing the factorial-moment route for the
  residual's count statistic at moderate scales;
- `cvmResidual_uniform_tail_chernoff` — the resulting uniform-in-`q` residual tail.
-/
import Mathlib
import SteinGate.CvM.CvMEmpiricalVariance
import SteinGate.CvM.CvMResidualCountGeneral
import SteinGate.CvM.BennettLocalCgf

namespace SteinGate

open MeasureTheory ProbabilityTheory Real Set SteinGate
open scoped ENNReal Classical

/-! ## The generic Chernoff engine -/

/-- **Generic Chernoff upper tail for normalized iid bounded centered sums**, at a freely
chosen exponent parameter `t ∈ [0, √n/b]` — the caller does the optimization. -/
theorem iid_sum_chernoff_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {Z : Fin n → Ω → ℝ} {b v : ℝ}
    (hb : 0 < b)
    (hZ_meas : ∀ i, AEMeasurable (Z i) μ)
    (hZ_indep : iIndepFun Z μ)
    (hZ_bound : ∀ i, ∀ ω, |Z i ω| ≤ b)
    (hZ_center : ∀ i, ∫ ω, Z i ω ∂μ = 0)
    (hZ_var : ∀ i, ∫ ω, (Z i ω) ^ 2 ∂μ = v)
    {s t : ℝ} (ht0 : 0 ≤ t) (htdom : t ≤ (n : ℝ).sqrt * b⁻¹) :
    μ {ω | s ≤ (n : ℝ)⁻¹.sqrt * ∑ i, Z i ω}
      ≤ ENNReal.ofReal (Real.exp (-t * s + t ^ 2 * v)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set W : Ω → ℝ := fun ω => (n : ℝ)⁻¹.sqrt * ∑ i, Z i ω with hW
  -- The cgf bound, on the widened domain.
  have hcgf : cgf W μ t ≤ t ^ 2 * v :=
    local_cgf_bound_of_iid_bounded_centered_sum_widened hn hb hZ_meas hZ_indep
      (fun i => Filter.Eventually.of_forall (hZ_bound i)) hZ_center hZ_var
      (t := t) (by rwa [abs_of_nonneg ht0])
  -- `W` is bounded, so `exp (t·W)` is integrable.
  have hWabs : ∀ ω, |W ω| ≤ (n : ℝ).sqrt * b := by
    intro ω
    have hsum : |∑ i, Z i ω| ≤ n * b := by
      calc |∑ i, Z i ω| ≤ ∑ i, |Z i ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, b := Finset.sum_le_sum (fun i _ => hZ_bound i ω)
        _ = n * b := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsq : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn'
    calc |W ω| = ((n : ℝ)⁻¹).sqrt * |∑ i, Z i ω| := by
          rw [hW, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ((n : ℝ)⁻¹).sqrt * (n * b) := by
          apply mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
      _ = (n : ℝ).sqrt * b := by
          rw [Real.sqrt_inv]
          rw [show (Real.sqrt n)⁻¹ * (n * b) = ((Real.sqrt n)⁻¹ * n) * b by ring]
          congr 1
          rw [inv_mul_eq_div, div_eq_iff hsq.ne']
          exact (Real.mul_self_sqrt hn'.le).symm
  have hWmeas : AEMeasurable W μ := by
    have hsum := Finset.aemeasurable_sum (Finset.univ)
      (fun i (_ : i ∈ Finset.univ) => hZ_meas i)
    have heq : (∑ i ∈ Finset.univ, Z i) = fun ω => ∑ i, Z i ω := by
      funext ω; rw [Finset.sum_apply]
    rw [heq] at hsum
    exact hsum.const_mul _
  have hint : Integrable (fun ω => Real.exp (t * W ω)) μ := by
    apply Integrable.mono' (integrable_const (Real.exp (t * ((n : ℝ).sqrt * b))))
      ((hWmeas.const_mul t).exp.aestronglyMeasurable)
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc t * W ω ≤ |t * W ω| := le_abs_self _
      _ = t * |W ω| := by rw [abs_mul, abs_of_nonneg ht0]
      _ ≤ t * ((n : ℝ).sqrt * b) := by
          apply mul_le_mul_of_nonneg_left (hWabs ω) ht0
  -- Chernoff.
  have hreal := measure_ge_le_exp_cgf (X := W) (μ := μ) s ht0 hint
  have hfin : μ {ω | s ≤ W ω} ≠ ⊤ := measure_ne_top μ _
  calc μ {ω | s ≤ W ω}
      ≤ ENNReal.ofReal (Real.exp (-t * s + cgf W μ t)) := by
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_le_ofReal hreal
    _ ≤ ENNReal.ofReal (Real.exp (-t * s + t ^ 2 * v)) := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        linarith [hcgf]

/-! ## The Bernstein tail for the empirical link variance -/

/-- **The Bernstein tail for the empirical link variance**:
`P(2ε² ≤ empVarSq) ≤ exp(−n·ε²/32)` for any link with `cvmDistSq a b ≤ ε²`. Exponential
in `n·ε²` — the bound that lets the middle-link chaining depth reach `m ~ n^{3/4}` where
Chebyshev (`empVarSq_tail`) capped it at `m ~ n^{1/(d+1)}`. -/
theorem empVarSq_bernstein_tail {d : ℕ} (a b : CvMIndex d) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hdist : cvmDistSq a b ≤ ε ^ 2) :
    (cvmSampleMeasure d n) {ω | 2 * ε ^ 2 ≤ empVarSq a b n ω}
      ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * ε ^ 2 / 32)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set V := CvMCov a a - 2 * CvMCov a b + CvMCov b b with hVdef
  have hV0 : 0 ≤ V := linkVar_nonneg a b
  have hVle : V ≤ ε ^ 2 := (CvMCov_diff_le_cvmDistSq a b).trans hdist
  -- The recentered squared increments.
  set Z : Fin n → (Fin n → (Fin d → ℝ)) → ℝ :=
    fun i ω => cvmIncrement a b (ω i) ^ 2 - V with hZdef
  have hZsq_mem : ∀ x : Fin d → ℝ, cvmIncrement a b x ^ 2 ∈ Set.Icc (0 : ℝ) 4 := by
    intro x
    constructor
    · positivity
    · have h := cvmIncrement_bounded a b x
      nlinarith [sq_abs (cvmIncrement a b x), abs_nonneg (cvmIncrement a b x)]
  have hV4 : V ≤ 4 := by
    rw [hVdef, ← cvmIncrement_sq_mean]
    calc ∫ x, cvmIncrement a b x ^ 2 ∂(cvmP d) ≤ ∫ _x, (4 : ℝ) ∂(cvmP d) := by
          apply integral_mono _ (integrable_const _) (fun x => (hZsq_mem x).2)
          apply Integrable.mono' (integrable_const (4 : ℝ))
            ((cvmIncrement_meas a b).pow_const 2).aestronglyMeasurable
          filter_upwards with x
          rw [Real.norm_eq_abs, abs_of_nonneg (hZsq_mem x).1]
          exact (hZsq_mem x).2
      _ = 4 := by simp
  have hZbound : ∀ i, ∀ ω, |Z i ω| ≤ 4 := by
    intro i ω
    rw [hZdef]
    have h1 := hZsq_mem (ω i)
    rw [abs_le]
    constructor <;> simp only <;> [linarith [h1.1, hV4]; linarith [h1.2, hV0]]
  have hZmeas : ∀ i, AEMeasurable (Z i) (cvmSampleMeasure d n) := by
    intro i
    exact ((((cvmIncrement_meas a b).comp (measurable_pi_apply i)).pow_const 2).sub_const
      V).aemeasurable
  have hZindep : iIndepFun Z (cvmSampleMeasure d n) := by
    have hbase : iIndepFun (fun i (ω : Fin n → (Fin d → ℝ)) =>
        (fun x => cvmIncrement a b x ^ 2 - V) (ω i)) (cvmSampleMeasure d n) :=
      iIndepFun_pi (μ := fun _ : Fin n => cvmP d)
        (X := fun _ : Fin n => fun x => cvmIncrement a b x ^ 2 - V)
        (fun _ => (((cvmIncrement_meas a b).pow_const 2).sub_const V).aemeasurable)
    exact hbase
  -- Mean and second moment per coordinate.
  have hmean1 : ∫ x, cvmIncrement a b x ^ 2 ∂(cvmP d) = V := by
    rw [hVdef]; exact cvmIncrement_sq_mean a b
  have hZcenter : ∀ i, ∫ ω, Z i ω ∂(cvmSampleMeasure d n) = 0 := by
    intro i
    rw [hZdef]
    simp only
    rw [cvmSampleMeasure,
      integral_comp_eval (μ := fun _ : Fin n => cvmP d) (i := i)
        (f := fun x => cvmIncrement a b x ^ 2 - V)
        (((cvmIncrement_meas a b).pow_const 2).sub_const V).aestronglyMeasurable]
    have hint2 : Integrable (fun x => cvmIncrement a b x ^ 2) (cvmP d) := by
      apply Integrable.mono' (integrable_const (4 : ℝ))
        ((cvmIncrement_meas a b).pow_const 2).aestronglyMeasurable
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hZsq_mem x).1]
      exact (hZsq_mem x).2
    rw [integral_sub hint2 (integrable_const _), hmean1, integral_const, smul_eq_mul,
      probReal_univ, one_mul, sub_self]
  set varZ : ℝ := ∫ x, (cvmIncrement a b x ^ 2 - V) ^ 2 ∂(cvmP d) with hvarZdef
  have hZvar : ∀ i, ∫ ω, (Z i ω) ^ 2 ∂(cvmSampleMeasure d n) = varZ := by
    intro i
    rw [hZdef, hvarZdef]
    simp only
    rw [cvmSampleMeasure,
      integral_comp_eval (μ := fun _ : Fin n => cvmP d) (i := i)
        (f := fun x => (cvmIncrement a b x ^ 2 - V) ^ 2)
        ((((cvmIncrement_meas a b).pow_const 2).sub_const V).pow_const
          2).aestronglyMeasurable]
  -- `varZ ≤ 4·ε²` via the pointwise bound `(Z − V)² ≤ 4·Z + 4·V` — cruder than the exact
  -- `E[Z²] − V²` expansion but with the same `≤ 4·(E Z + V) = 8V ≤ 8ε²`... sharpen: use
  -- `(Z − V)² ≤ 4·|Z − V| ≤ 4·(Z + V)`, giving `varZ ≤ 4·(V + V) = 8V ≤ 8·ε²`.
  have hvarZle : varZ ≤ 8 * ε ^ 2 := by
    have hpt : ∀ x : Fin d → ℝ, (cvmIncrement a b x ^ 2 - V) ^ 2
        ≤ 4 * (cvmIncrement a b x ^ 2 + V) := by
      intro x
      have h1 := hZsq_mem x
      nlinarith [h1.1, h1.2, hV0, hV4]
    have hint2 : Integrable (fun x => cvmIncrement a b x ^ 2) (cvmP d) := by
      apply Integrable.mono' (integrable_const (4 : ℝ))
        ((cvmIncrement_meas a b).pow_const 2).aestronglyMeasurable
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hZsq_mem x).1]
      exact (hZsq_mem x).2
    have hintL : Integrable (fun x => (cvmIncrement a b x ^ 2 - V) ^ 2) (cvmP d) := by
      apply Integrable.mono' (integrable_const ((4 + |V|) ^ 2))
        (((((cvmIncrement_meas a b).pow_const 2).sub_const V).pow_const
          2)).aestronglyMeasurable
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 := hZsq_mem x
      have : |cvmIncrement a b x ^ 2 - V| ≤ 4 + |V| := by
        rw [abs_le]
        constructor
        · have := le_abs_self V; linarith [h1.1]
        · have := neg_abs_le V; linarith [h1.2]
      nlinarith [abs_nonneg (cvmIncrement a b x ^ 2 - V), sq_abs (cvmIncrement a b x ^ 2 - V)]
    calc varZ ≤ ∫ x, 4 * (cvmIncrement a b x ^ 2 + V) ∂(cvmP d) := by
          rw [hvarZdef]
          exact integral_mono hintL ((hint2.add (integrable_const _)).const_mul 4)
            (fun x => hpt x)
      _ = 4 * (V + V) := by
          rw [integral_const_mul, integral_add hint2 (integrable_const _), hmean1,
            integral_const, smul_eq_mul, probReal_univ, one_mul]
      _ ≤ 8 * ε ^ 2 := by nlinarith [hVle, hV0]
  -- Event inclusion into the normalized-sum tail.
  have hsq : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn'
  have hincl : {ω : Fin n → (Fin d → ℝ) | 2 * ε ^ 2 ≤ empVarSq a b n ω}
      ⊆ {ω | Real.sqrt n * ε ^ 2 ≤ (n : ℝ)⁻¹.sqrt * ∑ i, Z i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsumZ : ∑ i, Z i ω = (∑ i, cvmIncrement a b (ω i) ^ 2) - n * V := by
      rw [hZdef]
      simp only
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hemp : 2 * ε ^ 2 * n ≤ ∑ i, cvmIncrement a b (ω i) ^ 2 := by
      have := hω
      unfold empVarSq at this
      rw [le_div_iff₀ hn'] at this
      linarith
    have hZlow : (n : ℝ) * ε ^ 2 ≤ ∑ i, Z i ω := by
      rw [hsumZ]
      have hnV : (n : ℝ) * V ≤ n * ε ^ 2 := by
        apply mul_le_mul_of_nonneg_left hVle hn'.le
      linarith
    rw [Real.sqrt_inv]
    rw [show (Real.sqrt n)⁻¹ * ∑ i, Z i ω = (∑ i, Z i ω) / Real.sqrt n by ring]
    rw [le_div_iff₀ hsq]
    calc Real.sqrt n * ε ^ 2 * Real.sqrt n = (Real.sqrt n * Real.sqrt n) * ε ^ 2 := by ring
      _ = n * ε ^ 2 := by rw [Real.mul_self_sqrt hn'.le]
      _ ≤ ∑ i, Z i ω := hZlow
  -- Chernoff at `t := √n/16`.
  have hchern := iid_sum_chernoff_upper (μ := cvmSampleMeasure d n) hn
    (b := 4) (v := varZ) (by norm_num) hZmeas hZindep hZbound hZcenter hZvar
    (s := Real.sqrt n * ε ^ 2) (t := Real.sqrt n / 16) (by positivity)
    (by
      have hsn := Real.sqrt_nonneg (n : ℝ)
      rw [show ((4 : ℝ))⁻¹ = 1 / 4 by norm_num]
      linarith)
  calc (cvmSampleMeasure d n) {ω | 2 * ε ^ 2 ≤ empVarSq a b n ω}
      ≤ (cvmSampleMeasure d n) {ω | Real.sqrt n * ε ^ 2 ≤ (n : ℝ)⁻¹.sqrt * ∑ i, Z i ω} :=
        measure_mono hincl
    _ ≤ ENNReal.ofReal (Real.exp (-(Real.sqrt n / 16) * (Real.sqrt n * ε ^ 2)
          + (Real.sqrt n / 16) ^ 2 * varZ)) := hchern
    _ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * ε ^ 2 / 32)) := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hnn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
        have h1 : -(Real.sqrt n / 16) * (Real.sqrt n * ε ^ 2) = -(n : ℝ) * ε ^ 2 / 16 := by
          field_simp
          nlinarith [hnn]
        have h2 : (Real.sqrt n / 16) ^ 2 * varZ ≤ (n : ℝ) / 256 * (8 * ε ^ 2) := by
          have hsqn : (Real.sqrt n / 16) ^ 2 = (n : ℝ) / 256 := by
            rw [div_pow, Real.sq_sqrt hn'.le]
            norm_num
          rw [hsqn]
          apply mul_le_mul_of_nonneg_left hvarZle (by positivity)
        have h3 : (n : ℝ) / 256 * (8 * ε ^ 2) = (n : ℝ) * ε ^ 2 / 32 := by ring
        rw [h1]
        rw [h3] at h2
        linarith

/-! ## The Chernoff tail for the cell counts -/

/-- **The Chernoff tail for the grid-cell counts**: `P(ℓ ≤ cellCount) ≤ d·(m+1)·e^{−λ}`
whenever `ℓ ≥ 3n/m + λ` — exponential in the slack `λ` with the count threshold pinned
to a constant multiple of the per-cell mean `n/m`, replacing
`CvMResidualCountGeneral.lean`'s factorial-moment route at moderate scales. -/
theorem cellCount_chernoff_tail {d n m : ℕ} (hm : 0 < m) (hn : 1 ≤ n)
    {ℓ : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hℓ : 3 * (n : ℝ) / m + lam ≤ ℓ) :
    (cvmSampleMeasure d n) {ω | ℓ ≤ cellCount d n m ω}
      ≤ ((d * (m + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-lam)) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr hn'
  have hℓpos : (0 : ℝ) < ℓ := by
    have h3 : 0 < 3 * (n : ℝ) / m := by positivity
    linarith
  have hbot : (⊥ : ℕ) < ℓ := by
    have : 0 < ℓ := by exact_mod_cast hℓpos
    exact this
  -- Reduce to a union over cells.
  have hdecomp : {ω : Fin n → (Fin d → ℝ) | ℓ ≤ cellCount d n m ω}
      ⊆ ⋃ p ∈ (Finset.univ : Finset (Fin d × Fin (m + 1))),
        {ω : Fin n → (Fin d → ℝ) | ℓ ≤ (Finset.univ.filter
          (fun i : Fin n => ω i p.1 ∈ Set.Icc (((p.2 : ℕ) : ℝ) / m)
            ((((p.2 : ℕ) : ℝ) + 1) / m))).card} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, cellCount] at hω
    rw [Finset.le_sup_iff hbot] at hω
    obtain ⟨p, hp, hcard⟩ := hω
    simp only [Set.mem_iUnion]
    exact ⟨p, hp, hcard⟩
  -- Per-cell Chernoff bound.
  have hcell : ∀ p : Fin d × Fin (m + 1),
      (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | ℓ ≤ (Finset.univ.filter
          (fun i : Fin n => ω i p.1 ∈ Set.Icc (((p.2 : ℕ) : ℝ) / m)
            ((((p.2 : ℕ) : ℝ) + 1) / m))).card}
        ≤ ENNReal.ofReal (Real.exp (-lam)) := by
    intro ⟨k, g⟩
    set C : Set ℝ := Set.Icc (((g : ℕ) : ℝ) / m) ((((g : ℕ) : ℝ) + 1) / m) with hC
    set B : Set (Fin d → ℝ) := (fun x : Fin d → ℝ => x k) ⁻¹' C with hB
    have hCmeas : MeasurableSet C := measurableSet_Icc
    have hBmeas : MeasurableSet B := (measurable_pi_apply k) hCmeas
    set p : ℝ := (cvmP d).real B with hpdef
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    have hp1 : p ≤ 1 := by
      rw [hpdef]
      unfold Measure.real
      have := prob_le_one (μ := cvmP d) (s := B)
      calc ((cvmP d) B).toReal ≤ ((1 : ℝ≥0∞)).toReal := by
            apply ENNReal.toReal_mono (by norm_num) this
        _ = 1 := by norm_num
    have hpm : p ≤ 1 / m := by
      have hBprob : (cvmP d) B ≤ ENNReal.ofReal (1 / m) := by
        have hpres := measurePreserving_eval_cvmP d k
        rw [hB, hpres.measure_preimage hCmeas.nullMeasurableSet]
        calc ((volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) C
            ≤ volume C := Measure.restrict_le_self C
          _ = ENNReal.ofReal ((((g : ℕ) : ℝ) + 1) / m - ((g : ℕ) : ℝ) / m) := by
              rw [hC, Real.volume_Icc]
          _ = ENNReal.ofReal (1 / m) := by
              congr 1
              field_simp
              ring
      rw [hpdef]
      unfold Measure.real
      calc ((cvmP d) B).toReal ≤ (ENNReal.ofReal (1 / m)).toReal := by
            apply ENNReal.toReal_mono ENNReal.ofReal_ne_top hBprob
        _ = 1 / m := ENNReal.toReal_ofReal (by positivity)
    -- The centered indicator variables.
    set Z : Fin n → (Fin n → (Fin d → ℝ)) → ℝ :=
      fun i ω => (if ω i k ∈ C then (1 : ℝ) else 0) - p with hZdef
    have hZbound : ∀ i, ∀ ω, |Z i ω| ≤ 1 := by
      intro i ω
      rw [hZdef]
      simp only
      split_ifs with h
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> simp <;> linarith
    have hindmeas : Measurable (fun x : Fin d → ℝ => (if x k ∈ C then (1 : ℝ) else 0)) := by
      apply Measurable.ite _ measurable_const measurable_const
      exact hBmeas
    have hZmeas : ∀ i, AEMeasurable (Z i) (cvmSampleMeasure d n) := by
      intro i
      exact ((hindmeas.comp (measurable_pi_apply i)).sub_const p).aemeasurable
    have hZindep : iIndepFun Z (cvmSampleMeasure d n) := by
      exact iIndepFun_pi (μ := fun _ : Fin n => cvmP d)
        (X := fun _ : Fin n => fun x => (if x k ∈ C then (1 : ℝ) else 0) - p)
        (fun _ => (hindmeas.sub_const p).aemeasurable)
    -- The one-coordinate mean of the indicator is `p`.
    have hind_mean : ∫ x, (if x k ∈ C then (1 : ℝ) else 0) ∂(cvmP d) = p := by
      have hfeq : (fun x : Fin d → ℝ => (if x k ∈ C then (1 : ℝ) else 0))
          = B.indicator (fun _ => (1 : ℝ)) := by
        funext x
        rw [Set.indicator_apply, hB]
        by_cases h : x k ∈ C
        · rw [ite_eq_left h, ite_eq_left (show x ∈ (fun y : Fin d → ℝ => y k) ⁻¹' C from h)]
        · rw [ite_eq_right h, ite_eq_right (show x ∉ (fun y : Fin d → ℝ => y k) ⁻¹' C from h)]
      rw [hfeq, MeasureTheory.integral_indicator hBmeas, MeasureTheory.setIntegral_const,
        smul_eq_mul, mul_one, hpdef]
    have hind_int : Integrable (fun x : Fin d → ℝ => (if x k ∈ C then (1 : ℝ) else 0))
        (cvmP d) := by
      apply Integrable.mono' (integrable_const (1 : ℝ)) hindmeas.aestronglyMeasurable
      filter_upwards with x
      rw [Real.norm_eq_abs]
      split_ifs <;> simp
    have hZcenter : ∀ i, ∫ ω, Z i ω ∂(cvmSampleMeasure d n) = 0 := by
      intro i
      rw [hZdef]
      simp only
      rw [cvmSampleMeasure,
        integral_comp_eval (μ := fun _ : Fin n => cvmP d) (i := i)
          (f := fun x => (if x k ∈ C then (1 : ℝ) else 0) - p)
          (hindmeas.sub_const p).aestronglyMeasurable]
      rw [integral_sub hind_int (integrable_const _), hind_mean, integral_const,
        smul_eq_mul, probReal_univ, one_mul, sub_self]
    set v : ℝ := ∫ x, ((if x k ∈ C then (1 : ℝ) else 0) - p) ^ 2 ∂(cvmP d) with hvdef
    have hZvar : ∀ i, ∫ ω, (Z i ω) ^ 2 ∂(cvmSampleMeasure d n) = v := by
      intro i
      rw [hZdef, hvdef]
      simp only
      rw [cvmSampleMeasure,
        integral_comp_eval (μ := fun _ : Fin n => cvmP d) (i := i)
          (f := fun x => ((if x k ∈ C then (1 : ℝ) else 0) - p) ^ 2)
          ((hindmeas.sub_const p).pow_const 2).aestronglyMeasurable]
    have hvle : v ≤ 2 * p := by
      have hpt : ∀ x : Fin d → ℝ, ((if x k ∈ C then (1 : ℝ) else 0) - p) ^ 2
          ≤ (if x k ∈ C then (1 : ℝ) else 0) + p := by
        intro x
        split_ifs with h <;> nlinarith [hp0, hp1]
      have hintL : Integrable (fun x : Fin d → ℝ =>
          ((if x k ∈ C then (1 : ℝ) else 0) - p) ^ 2) (cvmP d) := by
        apply Integrable.mono' (integrable_const (4 : ℝ))
          ((hindmeas.sub_const p).pow_const 2).aestronglyMeasurable
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        split_ifs with h <;> nlinarith [hp0, hp1]
      calc v ≤ ∫ x, ((if x k ∈ C then (1 : ℝ) else 0) + p) ∂(cvmP d) := by
            rw [hvdef]
            exact integral_mono hintL (hind_int.add (integrable_const _)) hpt
        _ = p + p := by
            rw [integral_add hind_int (integrable_const _), hind_mean, integral_const,
              smul_eq_mul, probReal_univ, one_mul]
        _ = 2 * p := by ring
    -- Event inclusion into the normalized-sum tail.
    have hincl2 : {ω : Fin n → (Fin d → ℝ) | ℓ ≤ (Finset.univ.filter
          (fun i : Fin n => ω i k ∈ C)).card}
        ⊆ {ω | ((ℓ : ℝ) - n * p) / Real.sqrt n ≤ (n : ℝ)⁻¹.sqrt * ∑ i, Z i ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hsumZ : ∑ i, Z i ω
          = (∑ i, (if ω i k ∈ C then (1 : ℝ) else 0)) - n * p := by
        rw [hZdef]
        simp only
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      have hcount : (ℓ : ℝ) ≤ ∑ i, (if ω i k ∈ C then (1 : ℝ) else 0) := by
        rw [Finset.sum_boole]
        exact_mod_cast hω
      have hZlow : (ℓ : ℝ) - n * p ≤ ∑ i, Z i ω := by
        rw [hsumZ]
        linarith
      rw [Real.sqrt_inv]
      rw [show (Real.sqrt n)⁻¹ * ∑ i, Z i ω = (∑ i, Z i ω) / Real.sqrt n by ring]
      exact div_le_div_of_nonneg_right hZlow hsq.le
    -- Chernoff at `t := √n`.
    have hchern := iid_sum_chernoff_upper (μ := cvmSampleMeasure d n) hn
      (b := 1) (v := v) (by norm_num) hZmeas hZindep hZbound hZcenter hZvar
      (s := ((ℓ : ℝ) - n * p) / Real.sqrt n) (t := Real.sqrt n) hsq.le
      (by rw [inv_one, mul_one])
    calc (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | ℓ ≤ (Finset.univ.filter
          (fun i : Fin n => ω i k ∈ C)).card}
        ≤ (cvmSampleMeasure d n)
            {ω | ((ℓ : ℝ) - n * p) / Real.sqrt n ≤ (n : ℝ)⁻¹.sqrt * ∑ i, Z i ω} :=
          measure_mono hincl2
      _ ≤ ENNReal.ofReal (Real.exp (-(Real.sqrt n) * (((ℓ : ℝ) - n * p) / Real.sqrt n)
            + (Real.sqrt n) ^ 2 * v)) := hchern
      _ ≤ ENNReal.ofReal (Real.exp (-lam)) := by
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have hcancel : Real.sqrt n * (((ℓ : ℝ) - n * p) / Real.sqrt n)
              = (ℓ : ℝ) - n * p := by
            field_simp
          have hsqn : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt hn'.le
          rw [neg_mul, hcancel, hsqn]
          have hnv : (n : ℝ) * v ≤ 2 * n / m := by
            calc (n : ℝ) * v ≤ n * (2 * p) := by
                  apply mul_le_mul_of_nonneg_left hvle hn'.le
              _ ≤ n * (2 * (1 / m)) := by
                  apply mul_le_mul_of_nonneg_left _ hn'.le
                  linarith
              _ = 2 * n / m := by ring
          have hgap : 3 * (n : ℝ) / m + lam - n * p ≤ (ℓ : ℝ) - n * p := by linarith
          have hnp : (n : ℝ) * p ≤ n / m := by
            calc (n : ℝ) * p ≤ n * (1 / m) := by
                  apply mul_le_mul_of_nonneg_left hpm hn'.le
              _ = n / m := by ring
          have hnp0 : 0 ≤ (n : ℝ) * p := by positivity
          have e1 : 3 * (n : ℝ) / m = 3 * ((n : ℝ) / m) := by ring
          have e2 : 2 * (n : ℝ) / m = 2 * ((n : ℝ) / m) := by ring
          linarith
  -- Sum over cells.
  calc (cvmSampleMeasure d n) {ω | ℓ ≤ cellCount d n m ω}
      ≤ (cvmSampleMeasure d n) (⋃ p ∈ (Finset.univ : Finset (Fin d × Fin (m + 1))),
          {ω : Fin n → (Fin d → ℝ) | ℓ ≤ (Finset.univ.filter
            (fun i : Fin n => ω i p.1 ∈ Set.Icc (((p.2 : ℕ) : ℝ) / m)
              ((((p.2 : ℕ) : ℝ) + 1) / m))).card}) := measure_mono hdecomp
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin d × Fin (m + 1))),
          (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | ℓ ≤ (Finset.univ.filter
            (fun i : Fin n => ω i p.1 ∈ Set.Icc (((p.2 : ℕ) : ℝ) / m)
              ((((p.2 : ℕ) : ℝ) + 1) / m))).card} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin d × Fin (m + 1))),
          ENNReal.ofReal (Real.exp (-lam)) := Finset.sum_le_sum (fun p _ => hcell p)
    _ = ((d * (m + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-lam)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]

/-! ## The uniform residual tail, Chernoff version -/

/-- **The uniform-in-`q` residual tail, Chernoff version**: with probability at least
`1 − d·(m+1)·e^{−λ}`, the jump from **every** index `q` simultaneously to its level-`m`
rounding is at most `d·(ℓ−1)/√n + √n·(d/m)`, for any count threshold `ℓ ≥ 3n/m + λ`. -/
theorem cvmResidual_uniform_tail_chernoff {d m n : ℕ} (hm : 0 < m) (hn : 1 ≤ n)
    (l0 : CvMIndex d) {ℓ : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hℓ : 3 * (n : ℝ) / m + lam ≤ ℓ) (hℓ1 : 1 ≤ ℓ) :
    (cvmSampleMeasure d n) {ω | ∃ q : CvMIndex d,
        (d * ((ℓ - 1 : ℕ) : ℝ)) / Real.sqrt n + Real.sqrt n * ((d : ℝ) / m)
          < |cvmProcessRel l0 n q ω - cvmProcessRel l0 n (fixedRound m q) ω|}
      ≤ ((d * (m + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-lam)) := by
  refine le_trans (measure_mono ?_) (cellCount_chernoff_tail (n := n) hm hn hlam hℓ)
  intro ω hω
  obtain ⟨q, hq⟩ := hω
  simp only [Set.mem_ofPred_eq]
  by_contra hcc
  push Not at hcc
  have hcc2 : cellCount d n m ω ≤ ℓ - 1 := by omega
  have hres := cvmProcessRel_fixedRound_residual_le hm hn l0 q ω
  have hccR : (d * cellCount d n m ω : ℝ) ≤ d * ((ℓ - 1 : ℕ) : ℝ) := by
    have hle : (cellCount d n m ω : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast hcc2
    have hd0 : (0 : ℝ) ≤ d := by positivity
    nlinarith
  have hsq : (0 : ℝ) < Real.sqrt n :=
    Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hfinal : |cvmProcessRel l0 n q ω - cvmProcessRel l0 n (fixedRound m q) ω|
      ≤ (d * ((ℓ - 1 : ℕ) : ℝ)) / Real.sqrt n + Real.sqrt n * ((d : ℝ) / m) := by
    calc |cvmProcessRel l0 n q ω - cvmProcessRel l0 n (fixedRound m q) ω|
        ≤ (d * cellCount d n m ω) / Real.sqrt n + Real.sqrt n * ((d : ℝ) / m) := hres
      _ ≤ (d * ((ℓ - 1 : ℕ) : ℝ)) / Real.sqrt n + Real.sqrt n * ((d : ℝ) / m) :=
          add_le_add_left (div_le_div_of_nonneg_right hccR hsq.le) _
  linarith


end SteinGate
