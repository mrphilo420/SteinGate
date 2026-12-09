/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Chebyshev concentration for the empirical chaining-link variance, under `cvmSampleMeasure`

The first of the two genuinely-new sample-measure probabilistic pieces of the
Obligation #11 steps 2–3 design (`OPEN_OBLIGATIONS.md`): with **fixed** (sample-independent)
nets (`CvMFixedDyadicNet.lean`), the per-link Rademacher sub-Gaussian parameter — the
*empirical* second moment `empVarSq a b n ω = (1/n)·∑ᵢ cvmIncrement a b (ωᵢ)²`, exactly the
parameter `hasSubgaussianMGF_radCvmProcessRel` carries — is a random quantity whose *mean* is
the centered link variance `CvMCov a a − 2·CvMCov a b + CvMCov b b ≤ cvmDistSq a b`, but which
must be *controlled* (not just averaged) before the conditional sub-Gaussian tail can be made
uniform. This file supplies that control:

- `empVarSq_mean` — `E_ω[empVarSq] = CvMCov a a − 2·CvMCov a b + CvMCov b b` (iid coordinates
  under the product measure, via `integral_comp_eval` + `cvmIncrement_sq_mean`);
- `empVarSq_variance_le` — `Var_ω[empVarSq] ≤ 4·(that mean)/n` (independent coordinates via
  `iIndepFun_pi` + `IndepFun.variance_sum`; per-coordinate `Var[Z] ≤ E[Z²] ≤ 4·E[Z]` since
  `0 ≤ Z = cvmIncrement² ≤ 4`);
- `empVarSq_tail` — the Chebyshev tail
  `P_ω(cvmDistSq a b + s ≤ empVarSq) ≤ 4·cvmDistSq a b/(n·s²)`,
  the `→ 0` (as `n → ∞`, per fixed link) failure probability every union bound downstream
  budgets against.
-/
import Mathlib
import SteinGate.CvM.CvMBernsteinRadius
import SteinGate.CvM.CvMFixedDyadicNet

namespace SteinGate

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

/-- **The empirical link variance**: the sample second moment of the increment between two
indices — exactly the sub-Gaussian variance proxy `hasSubgaussianMGF_radCvmProcessRel`
carries for the Rademacher-conditional link `radCvmProcessRel b a ω`. -/
noncomputable def empVarSq {d : ℕ} (a b : CvMIndex d) (n : ℕ)
    (ω : Fin n → (Fin d → ℝ)) : ℝ :=
  (∑ i, cvmIncrement a b (ω i) ^ 2) / n

theorem empVarSq_meas {d : ℕ} (a b : CvMIndex d) (n : ℕ) :
    Measurable (empVarSq a b n) :=
  (Finset.univ.measurable_sum (fun i _ =>
    ((cvmIncrement_meas a b).comp (measurable_pi_apply i)).pow_const 2)).div_const _

theorem empVarSq_nonneg {d : ℕ} (a b : CvMIndex d) (n : ℕ) (ω : Fin n → (Fin d → ℝ)) :
    0 ≤ empVarSq a b n ω := by
  unfold empVarSq
  positivity

/-! ## Per-coordinate ingredients -/

/-- The `i`-th squared increment, as a function on the sample space. -/
private noncomputable def Zc {d : ℕ} (a b : CvMIndex d) (n : ℕ) (i : Fin n)
    (ω : Fin n → (Fin d → ℝ)) : ℝ :=
  cvmIncrement a b (ω i) ^ 2

private theorem Zc_meas {d : ℕ} (a b : CvMIndex d) (n : ℕ) (i : Fin n) :
    Measurable (Zc a b n i) :=
  ((cvmIncrement_meas a b).comp (measurable_pi_apply i)).pow_const 2

private theorem Zc_bounds {d : ℕ} (a b : CvMIndex d) (n : ℕ) (i : Fin n)
    (ω : Fin n → (Fin d → ℝ)) : Zc a b n i ω ∈ Set.Icc (0 : ℝ) 4 := by
  unfold Zc
  constructor
  · positivity
  · have h := cvmIncrement_bounded a b (ω i)
    have := abs_nonneg (cvmIncrement a b (ω i))
    nlinarith [sq_abs (cvmIncrement a b (ω i))]

private theorem Zc_memLp {d : ℕ} (a b : CvMIndex d) (n : ℕ) (i : Fin n) :
    MemLp (Zc a b n i) 2 (cvmSampleMeasure d n) := by
  apply MemLp.of_bound (Zc_meas a b n i).aestronglyMeasurable 4
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Zc_bounds a b n i ω).1]
  exact (Zc_bounds a b n i ω).2

private theorem Zc_integrable {d : ℕ} (a b : CvMIndex d) (n : ℕ) (i : Fin n) :
    Integrable (Zc a b n i) (cvmSampleMeasure d n) :=
  (Zc_memLp a b n i).integrable (by norm_num)

/-- The per-coordinate mean: `E[Zᵢ] = CvMCov a a − 2·CvMCov a b + CvMCov b b`. -/
private theorem Zc_mean {d : ℕ} (a b : CvMIndex d) (n : ℕ) (i : Fin n) :
    ∫ ω, Zc a b n i ω ∂(cvmSampleMeasure d n)
      = CvMCov a a - 2 * CvMCov a b + CvMCov b b := by
  unfold Zc
  rw [cvmSampleMeasure,
    integral_comp_eval (μ := fun _ : Fin n => cvmP d) (i := i)
      (f := fun x => (cvmIncrement a b x) ^ 2)
      ((cvmIncrement_meas a b).pow_const 2).aestronglyMeasurable,
    cvmIncrement_sq_mean]

/-- The centered link variance is nonnegative (it is `E[cvmIncrement²]`). -/
theorem linkVar_nonneg {d : ℕ} (a b : CvMIndex d) :
    0 ≤ CvMCov a a - 2 * CvMCov a b + CvMCov b b := by
  rw [← cvmIncrement_sq_mean]
  exact integral_nonneg (fun x => sq_nonneg _)

/-! ## The mean of `empVarSq` -/

/-- **The mean of the empirical link variance** is the centered link variance. -/
theorem empVarSq_mean {d : ℕ} (a b : CvMIndex d) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, empVarSq a b n ω ∂(cvmSampleMeasure d n)
      = CvMCov a a - 2 * CvMCov a b + CvMCov b b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hfun : (fun ω => empVarSq a b n ω)
      = fun ω : Fin n → (Fin d → ℝ) => (∑ i : Fin n, Zc a b n i ω) / n := by
    funext ω
    simp [empVarSq, Zc]
  rw [hfun, integral_div, integral_finsetSum _ (fun i _ => Zc_integrable a b n i)]
  have hsum : ∑ i : Fin n, ∫ ω, Zc a b n i ω ∂(cvmSampleMeasure d n)
      = n * (CvMCov a a - 2 * CvMCov a b + CvMCov b b) := by
    rw [Finset.sum_congr rfl (fun i _ => Zc_mean a b n i), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  field_simp

/-! ## The variance of `empVarSq` -/

/-- **The variance of the empirical link variance** is at most `4·(link variance)/n` —
independent coordinates plus the pointwise bound `Z² ≤ 4·Z` for `Z ∈ [0,4]`. -/
theorem empVarSq_variance_le {d : ℕ} (a b : CvMIndex d) {n : ℕ} (hn : 1 ≤ n) :
    Var[empVarSq a b n; cvmSampleMeasure d n]
      ≤ 4 * (CvMCov a a - 2 * CvMCov a b + CvMCov b b) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set V := CvMCov a a - 2 * CvMCov a b + CvMCov b b with hV
  -- Rewrite as a scalar multiple of the sum.
  have heq : empVarSq a b n = fun ω => (n : ℝ)⁻¹ * (∑ i : Fin n, Zc a b n i) ω := by
    funext ω
    simp only [empVarSq, Zc, Finset.sum_apply]
    rw [div_eq_inv_mul]
  rw [heq]
  have hconst := variance_const_mul ((n : ℝ)⁻¹) (∑ i : Fin n, Zc a b n i)
    (cvmSampleMeasure d n)
  rw [show (fun ω => (n : ℝ)⁻¹ * (∑ i : Fin n, Zc a b n i) ω)
      = fun ω => (n : ℝ)⁻¹ * (∑ i : Fin n, Zc a b n i) ω from rfl]
  calc Var[fun ω => (n : ℝ)⁻¹ * (∑ i : Fin n, Zc a b n i) ω; cvmSampleMeasure d n]
      = ((n : ℝ)⁻¹) ^ 2 * Var[∑ i : Fin n, Zc a b n i; cvmSampleMeasure d n] := hconst
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * (n * (4 * V)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        -- Independent sum: variance adds; each coordinate's variance ≤ 4V.
        have hindep : iIndepFun (fun i (ω : Fin n → (Fin d → ℝ)) =>
            cvmIncrement a b (ω i) ^ 2) (cvmSampleMeasure d n) :=
          iIndepFun_pi (μ := fun _ : Fin n => cvmP d)
            (X := fun _ : Fin n => fun x => cvmIncrement a b x ^ 2)
            (fun _ => ((cvmIncrement_meas a b).pow_const 2).aemeasurable)
        have hsum := IndepFun.variance_sum (μ := cvmSampleMeasure d n)
          (X := Zc a b n) (s := Finset.univ)
          (fun i _ => Zc_memLp a b n i)
          (fun i _ j _ hij => hindep.indepFun hij)
        rw [hsum]
        have hper : ∀ i : Fin n, Var[Zc a b n i; cvmSampleMeasure d n] ≤ 4 * V := by
          intro i
          have h1 : Var[Zc a b n i; cvmSampleMeasure d n]
              ≤ ∫ ω, (Zc a b n i ω) ^ 2 ∂(cvmSampleMeasure d n) :=
            variance_le_expectation_sq (Zc_memLp a b n i).aestronglyMeasurable
          have hZsq_int : Integrable (fun ω => (Zc a b n i ω) ^ 2)
              (cvmSampleMeasure d n) := by
            apply Integrable.mono' (integrable_const (16 : ℝ))
              ((Zc_meas a b n i).pow_const 2).aestronglyMeasurable
            filter_upwards with ω
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have hz := Zc_bounds a b n i ω
            nlinarith [hz.1, hz.2]
          have hle : ∀ ω, (Zc a b n i ω) ^ 2 ≤ 4 * Zc a b n i ω := by
            intro ω
            have hz := Zc_bounds a b n i ω
            nlinarith [hz.1, hz.2]
          have h2 : ∫ ω, (Zc a b n i ω) ^ 2 ∂(cvmSampleMeasure d n)
              ≤ ∫ ω, 4 * Zc a b n i ω ∂(cvmSampleMeasure d n) :=
            integral_mono hZsq_int ((Zc_integrable a b n i).const_mul 4) hle
          have h3 : ∫ ω, 4 * Zc a b n i ω ∂(cvmSampleMeasure d n) = 4 * V := by
            rw [integral_const_mul, Zc_mean]
          linarith
        calc ∑ i : Fin n, Var[Zc a b n i; cvmSampleMeasure d n]
            ≤ ∑ _i : Fin n, 4 * V := Finset.sum_le_sum (fun i _ => hper i)
          _ = n * (4 * V) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 4 * V / n := by
        field_simp

/-! ## The Chebyshev tail -/

/-- **The Chebyshev tail for the empirical link variance** — the sample-measure
concentration event every downstream union bound budgets against:
`P_ω(cvmDistSq a b + s ≤ empVarSq a b n ω) ≤ 4·cvmDistSq a b/(n·s²)`. -/
theorem empVarSq_tail {d : ℕ} (a b : CvMIndex d) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs : 0 < s) :
    (cvmSampleMeasure d n) {ω | cvmDistSq a b + s ≤ empVarSq a b n ω}
      ≤ ENNReal.ofReal (4 * cvmDistSq a b / (n * s ^ 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set V := CvMCov a a - 2 * CvMCov a b + CvMCov b b with hV
  have hVle : V ≤ cvmDistSq a b := CvMCov_diff_le_cvmDistSq a b
  have hV0 : 0 ≤ V := linkVar_nonneg a b
  -- MemLp 2 for the empirical variance (bounded by 4).
  have hmemLp : MemLp (empVarSq a b n) 2 (cvmSampleMeasure d n) := by
    apply MemLp.of_bound (empVarSq_meas a b n).aestronglyMeasurable 4
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (empVarSq_nonneg a b n ω)]
    unfold empVarSq
    rw [div_le_iff₀ hn']
    calc ∑ i, cvmIncrement a b (ω i) ^ 2 ≤ ∑ _i : Fin n, (4 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          exact (Zc_bounds a b n i ω).2
      _ = 4 * n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Chebyshev at threshold `s`.
  have hcheb := meas_ge_le_variance_div_sq (μ := cvmSampleMeasure d n) hmemLp hs
  -- The target event implies the Chebyshev event.
  have hmean : (cvmSampleMeasure d n)[empVarSq a b n] = V := empVarSq_mean a b hn
  have hsub : {ω | cvmDistSq a b + s ≤ empVarSq a b n ω}
      ⊆ {ω | s ≤ |empVarSq a b n ω - (cvmSampleMeasure d n)[empVarSq a b n]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hmean]
    have h1 : s ≤ empVarSq a b n ω - V := by linarith
    calc s ≤ empVarSq a b n ω - V := h1
      _ ≤ |empVarSq a b n ω - V| := le_abs_self _
  calc (cvmSampleMeasure d n) {ω | cvmDistSq a b + s ≤ empVarSq a b n ω}
      ≤ (cvmSampleMeasure d n)
          {ω | s ≤ |empVarSq a b n ω - (cvmSampleMeasure d n)[empVarSq a b n]|} :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal (Var[empVarSq a b n; cvmSampleMeasure d n] / s ^ 2) := hcheb
    _ ≤ ENNReal.ofReal (4 * cvmDistSq a b / (n * s ^ 2)) := by
        apply ENNReal.ofReal_le_ofReal
        have hvar := empVarSq_variance_le a b hn
        rw [← hV] at hvar
        calc Var[empVarSq a b n; cvmSampleMeasure d n] / s ^ 2
            ≤ (4 * V / n) / s ^ 2 :=
              div_le_div_of_nonneg_right hvar (sq_nonneg s)
          _ ≤ (4 * cvmDistSq a b / n) / s ^ 2 := by
              apply div_le_div_of_nonneg_right _ (sq_nonneg s)
              apply div_le_div_of_nonneg_right _ hn'.le
              linarith
          _ = 4 * cvmDistSq a b / (n * s ^ 2) := by
              field_simp

end SteinGate
