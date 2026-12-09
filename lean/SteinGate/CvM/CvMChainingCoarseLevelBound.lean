/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The coarsest-level pairwise bound — resolving the single-anchor vs. arbitrary-pair gap

`OPEN_OBLIGATIONS.md` Obligation #11's chaining assembly needs the "coarsest-level discrepancy"
term the van der Vaart & Wellner Theorem 2.2.4-style resolution identifies (verified against the
primary source, pp. 98–100): a bound on `E[max_{p,q∈T} |X_p − X_q|]` for a *fixed, finite* set
`T`, no closeness or covering hypothesis on the pairs needed — this is what makes the classical
"seemingly circular argument" close into a genuine finite bound. This file supplies exactly that
for `radCvmProcessRel`, and turns out **not to need any uniform Glivenko–Cantelli concentration
bound at all** (the concern raised in the previous round's ledger entry): the `l0`-cancellation
identity `radCvmProcessRel p q = radCvmProcessRel p0 q − radCvmProcessRel p0 p` (any anchor `p0`)
means the pairwise sup over `T×T` is at most *twice* the already-bounded single-anchor
absolute-value sup — a pure triangle-inequality step, not a concentration argument.

**What this closes.** Four pieces, culminating in the main result:

1. `expected_sup_abs_le_two_mul`: a generic real-analysis fact, `E[sup|X_i|] ≤ 2·E[sup X_i]`-style
   bound (given both `E[sup X_i]` and `E[sup(-X_i)]` are individually bounded by `B`, and some
   index achieves `X_{i0} = 0`).
2. `radCvmProcessRel_finiteSup_neg_expectation_le`: the negated-direction companion to
   `CvMConditionalMaxInequality.lean::radCvmProcessRel_finiteSup_expectation_le`, via
   `HasSubgaussianMGF.neg`.
3. `radCvmProcessRel_bounded`/integrability lemmas: `radCvmProcessRel` is bounded by `2√n`
   (`cvmIncrement`'s range `≤2` times `radSign`'s range `≤1`, summed and normalized), making
   every finite-sup integrability side-condition routine.
4. `radCvmProcessRel_finiteSup_abs_expectation_le`, then `radCvmProcessRel_pairwise_coarse_bound`:
   the absolute-value single-anchor bound, then the genuinely pairwise bound — `E[max_{p,q∈T}
   |radCvmProcessRel p q|] ≤ 8·√(2 log|T|)`, for *any* finite `T` with `2 ≤ |T|`.

All zero `sorry`.

**Honest scope.** This closes the *coarsest-level* piece of the vdW&W-style resolution — it does
not itself assemble the finer-level telescoping chain (`CvMChainingLevelStep'`), the continuum
extension, or the `2^d`-corner combination, each of which remains open.
-/
import SteinGate.CvM.CvMPairChainingBound

open Finset SteinGate ProbabilityTheory MeasureTheory Real
open scoped NNReal

namespace SteinGate

/-- **Generic fact: `E[sup|X_i|] ≤ 2·B` when `E[sup X_i] ≤ B` and `E[sup(-X_i)] ≤ B`**, given
some index `i0` with `X i0 = 0` (so both sups are automatically nonnegative pointwise). Pure
real-analysis / integration, no probability content beyond monotonicity of the integral. -/
theorem expected_sup_abs_le_two_mul {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) (i0 : ι) (hi0 : i0 ∈ s) (X : ι → Ω → ℝ)
    (hX0 : ∀ ω, X i0 ω = 0) (B : ℝ)
    (h_int_pos : Integrable (fun ω => s.sup' hs (fun i => X i ω)) μ)
    (h_int_neg : Integrable (fun ω => s.sup' hs (fun i => -X i ω)) μ)
    (h_int_abs : Integrable (fun ω => s.sup' hs (fun i => |X i ω|)) μ)
    (hpos : ∫ ω, s.sup' hs (fun i => X i ω) ∂μ ≤ B)
    (hneg : ∫ ω, s.sup' hs (fun i => -X i ω) ∂μ ≤ B) :
    ∫ ω, s.sup' hs (fun i => |X i ω|) ∂μ ≤ 2 * B := by
  have hpt : ∀ ω, s.sup' hs (fun i => |X i ω|)
      ≤ s.sup' hs (fun i => X i ω) + s.sup' hs (fun i => -X i ω) := by
    intro ω
    have hsupX_nonneg : 0 ≤ s.sup' hs (fun i => X i ω) := by
      calc (0 : ℝ) = X i0 ω := (hX0 ω).symm
        _ ≤ s.sup' hs (fun i => X i ω) := Finset.le_sup' (fun i => X i ω) hi0
    have hsupnegX_nonneg : 0 ≤ s.sup' hs (fun i => -X i ω) := by
      calc (0 : ℝ) = -X i0 ω := by rw [hX0 ω]; ring
        _ ≤ s.sup' hs (fun i => -X i ω) := Finset.le_sup' (fun i => -X i ω) hi0
    apply Finset.sup'_le
    intro i hi
    have h1 : X i ω ≤ s.sup' hs (fun i => X i ω) := Finset.le_sup' (fun i => X i ω) hi
    have h2 : -X i ω ≤ s.sup' hs (fun i => -X i ω) := Finset.le_sup' (fun i => -X i ω) hi
    rcases abs_cases (X i ω) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]; linarith [hsupnegX_nonneg]
    · rw [heq]; linarith [hsupX_nonneg]
  calc ∫ ω, s.sup' hs (fun i => |X i ω|) ∂μ
      ≤ ∫ ω, (s.sup' hs (fun i => X i ω) + s.sup' hs (fun i => -X i ω)) ∂μ :=
        integral_mono h_int_abs (h_int_pos.add h_int_neg) (fun ω => hpt ω)
    _ = ∫ ω, s.sup' hs (fun i => X i ω) ∂μ + ∫ ω, s.sup' hs (fun i => -X i ω) ∂μ :=
        integral_add h_int_pos h_int_neg
    _ ≤ B + B := by linarith [hpos, hneg]
    _ = 2 * B := by ring

/-- **The negated coarse-level maximal inequality**: `E[max_{j∈J} (-radCvmProcessRel l0 j)] ≤
2·√(2 log|J|)` — same bound as `radCvmProcessRel_finiteSup_expectation_le`, for the negated
family (`HasSubgaussianMGF` is symmetric under negation with the same parameter). -/
theorem radCvmProcessRel_finiteSup_neg_expectation_le {d : ℕ} (l0 : CvMIndex d) {n : ℕ}
    (ω : Fin n → (Fin d → ℝ)) (hn : (0 : ℝ) < n) (J : Finset (CvMIndex d)) (hJ2 : 2 ≤ J.card) :
    ∫ r, J.sup' (Finset.card_pos.mp (by omega)) (fun j => -radCvmProcessRel l0 j ω r)
        ∂(radSampleMeasure n)
      ≤ 2 * Real.sqrt (2 * Real.log J.card) := by
  classical
  have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
  have hsg : ∀ j ∈ J, HasSubgaussianMGF (fun r => -radCvmProcessRel l0 j ω r)
      (((∑ i, cvmIncrement j l0 (ω i) ^ 2) / n).toNNReal) (radSampleMeasure n) :=
    fun j _ => (hasSubgaussianMGF_radCvmProcessRel l0 j ω).neg
  refine expected_max_subGaussian (σ := 2) (by norm_num) hJne hJ2 ?_ ?_ ?_ ?_
  · intro j _; exact (radCvmProcessRel_meas_snd l0 j ω).neg
  · intro j hj; exact (hsg j hj).integrable
  · intro j hj
    have hcgf := (hsg j hj).cgf_le
    have hle : ((∑ i, cvmIncrement j l0 (ω i) ^ 2) / n).toNNReal ≤ (4 : ℝ).toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by norm_num)]
      exact cvmIncrement_sq_mean_le_four l0 j ω hn
    intro t
    calc cgf (fun r => -radCvmProcessRel l0 j ω r) (radSampleMeasure n) t
        ≤ ↑(((∑ i, cvmIncrement j l0 (ω i) ^ 2) / n).toNNReal) * t ^ 2 / 2 := hcgf t
      _ ≤ (4 : ℝ) * t ^ 2 / 2 := by
          gcongr
          rw [show (4:ℝ) = ((4:ℝ).toNNReal : ℝ) from (Real.coe_toNNReal _ (by norm_num)).symm]
          exact_mod_cast hle
      _ = t ^ 2 * 2 ^ 2 / 2 := by ring
  · intro j hj; exact fun t => (hsg j hj).integrable_exp_mul t

/-- **`radCvmProcessRel` is bounded by `2√n`**: each `cvmIncrement` term is bounded by `2`
(`cvmIncrement_bounded`) and each `radSign` by `1`, so the normalized sum of `n` such terms is
bounded by `n^{-1/2}·n·2 = 2√n`. -/
theorem radCvmProcessRel_bounded {d : ℕ} (l0 j : CvMIndex d) {n : ℕ} (ω : Fin n → (Fin d → ℝ))
    (r : Fin n → Bool) : |radCvmProcessRel l0 j ω r| ≤ 2 * Real.sqrt n := by
  unfold radCvmProcessRel
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹.sqrt)]
  calc (n:ℝ)⁻¹.sqrt * |∑ i, cvmIncrement j l0 (ω i) * radSign (r i)|
      ≤ (n:ℝ)⁻¹.sqrt * ∑ i, |cvmIncrement j l0 (ω i) * radSign (r i)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (n:ℝ)⁻¹.sqrt * ∑ _i : Fin n, (2:ℝ) := by
        gcongr with i
        rw [abs_mul]
        calc |cvmIncrement j l0 (ω i)| * |radSign (r i)| ≤ 2 * 1 := by
              apply mul_le_mul (cvmIncrement_bounded j l0 (ω i))
                (by have := radSign_bounded (r i); rw [abs_le]; exact this) (abs_nonneg _)
                (by norm_num)
          _ = 2 := by ring
    _ = (n:ℝ)⁻¹.sqrt * (n * 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 2 * Real.sqrt n := by
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · simp [h0]
        · have hn_pos : (0:ℝ) < n := by exact_mod_cast hpos
          have hsqrtinv : (n:ℝ)⁻¹.sqrt = (Real.sqrt n)⁻¹ := by rw [← Real.sqrt_inv]
          have hsqrtpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
          have hsqsqrt : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
          rw [hsqrtinv]
          field_simp
          linarith [hsqsqrt]

theorem radCvmProcessRel_integrable {d n : ℕ} (l0 j : CvMIndex d) (ω : Fin n → (Fin d → ℝ)) :
    Integrable (radCvmProcessRel l0 j ω) (radSampleMeasure n) :=
  Integrable.of_mem_Icc _ _ (radCvmProcessRel_meas_snd l0 j ω).aemeasurable
    (Filter.Eventually.of_forall (fun r => by
      rw [Set.mem_Icc, ← abs_le]; exact radCvmProcessRel_bounded l0 j ω r))

theorem radCvmProcessRel_finiteSup_pos_integrable {d n : ℕ} (l0 : CvMIndex d)
    (ω : Fin n → (Fin d → ℝ)) (J : Finset (CvMIndex d)) (hJne : J.Nonempty) :
    Integrable (fun r => J.sup' hJne (fun j => radCvmProcessRel l0 j ω r))
      (radSampleMeasure n) := by
  have hmeas : Measurable (fun r => J.sup' hJne (fun j => radCvmProcessRel l0 j ω r)) := by
    convert Finset.measurable_sup' hJne (fun j _ => radCvmProcessRel_meas_snd l0 j ω) using 1
    funext r; simp only [Finset.sup'_apply]
  apply Integrable.of_mem_Icc (-(2 * Real.sqrt n)) (2 * Real.sqrt n) hmeas.aemeasurable
  refine Filter.Eventually.of_forall (fun r => ?_)
  rw [Set.mem_Icc]
  constructor
  · apply Finset.le_sup'_of_le _ hJne.choose_spec
    have := radCvmProcessRel_bounded l0 hJne.choose ω r
    linarith [abs_le.mp this |>.1]
  · apply Finset.sup'_le
    intro j _
    have := radCvmProcessRel_bounded l0 j ω r
    linarith [abs_le.mp this |>.2]

theorem radCvmProcessRel_finiteSup_neg_integrable {d n : ℕ} (l0 : CvMIndex d)
    (ω : Fin n → (Fin d → ℝ)) (J : Finset (CvMIndex d)) (hJne : J.Nonempty) :
    Integrable (fun r => J.sup' hJne (fun j => -radCvmProcessRel l0 j ω r))
      (radSampleMeasure n) := by
  have hmeas : Measurable (fun r => J.sup' hJne (fun j => -radCvmProcessRel l0 j ω r)) := by
    convert Finset.measurable_sup' hJne
      (fun j _ => (radCvmProcessRel_meas_snd l0 j ω).neg) using 1
    funext r; simp only [Finset.sup'_apply, Pi.neg_apply]
  apply Integrable.of_mem_Icc (-(2 * Real.sqrt n)) (2 * Real.sqrt n) hmeas.aemeasurable
  refine Filter.Eventually.of_forall (fun r => ?_)
  rw [Set.mem_Icc]
  constructor
  · apply Finset.le_sup'_of_le _ hJne.choose_spec
    have := radCvmProcessRel_bounded l0 hJne.choose ω r
    linarith [abs_le.mp this |>.2]
  · apply Finset.sup'_le
    intro j _
    have := radCvmProcessRel_bounded l0 j ω r
    linarith [abs_le.mp this |>.1]

theorem radCvmProcessRel_finiteSup_abs_integrable {d n : ℕ} (l0 : CvMIndex d)
    (ω : Fin n → (Fin d → ℝ)) (J : Finset (CvMIndex d)) (hJne : J.Nonempty) :
    Integrable (fun r => J.sup' hJne (fun j => |radCvmProcessRel l0 j ω r|))
      (radSampleMeasure n) := by
  have hmeas : Measurable (fun r => J.sup' hJne (fun j => |radCvmProcessRel l0 j ω r|)) := by
    convert Finset.measurable_sup' hJne
      (fun j _ => (radCvmProcessRel_meas_snd l0 j ω).abs) using 1
    funext r; simp only [Finset.sup'_apply]
  apply Integrable.of_mem_Icc (-(2 * Real.sqrt n)) (2 * Real.sqrt n) hmeas.aemeasurable
  refine Filter.Eventually.of_forall (fun r => ?_)
  rw [Set.mem_Icc]
  constructor
  · have hnn : 0 ≤ J.sup' hJne (fun j => |radCvmProcessRel l0 j ω r|) := by
      have h := Finset.le_sup' (fun j => |radCvmProcessRel l0 j ω r|) hJne.choose_spec
      linarith [abs_nonneg (radCvmProcessRel l0 hJne.choose ω r), h]
    linarith [Real.sqrt_nonneg (n:ℝ)]
  · apply Finset.sup'_le
    intro j _
    exact radCvmProcessRel_bounded l0 j ω r

/-- **The absolute-value single-anchor maximal inequality**: `E[max_{j∈J} |radCvmProcessRel l0
j|] ≤ 4·√(2 log|J|)` — combines `radCvmProcessRel_finiteSup_expectation_le` (the positive
direction) with `radCvmProcessRel_finiteSup_neg_expectation_le` (the negative direction) via
`expected_sup_abs_le_two_mul`, using `radCvmProcessRel_self_eq_zero` to anchor at `l0` itself
(assumed `∈ J`). -/
theorem radCvmProcessRel_finiteSup_abs_expectation_le {d : ℕ} (l0 : CvMIndex d) {n : ℕ}
    (ω : Fin n → (Fin d → ℝ)) (hn : (0 : ℝ) < n) (J : Finset (CvMIndex d)) (hl0 : l0 ∈ J)
    (hJ2 : 2 ≤ J.card) :
    ∫ r, J.sup' (Finset.card_pos.mp (by omega)) (fun j => |radCvmProcessRel l0 j ω r|)
        ∂(radSampleMeasure n)
      ≤ 4 * Real.sqrt (2 * Real.log J.card) := by
  have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
  have hbound := expected_sup_abs_le_two_mul (μ := radSampleMeasure n) hJne l0 hl0
    (fun j r => radCvmProcessRel l0 j ω r) (fun r => radCvmProcessRel_self_eq_zero l0 ω r)
    (2 * Real.sqrt (2 * Real.log J.card))
    (radCvmProcessRel_finiteSup_pos_integrable l0 ω J hJne)
    (radCvmProcessRel_finiteSup_neg_integrable l0 ω J hJne)
    (radCvmProcessRel_finiteSup_abs_integrable l0 ω J hJne)
    (radCvmProcessRel_finiteSup_expectation_le l0 ω hn J hJ2)
    (radCvmProcessRel_finiteSup_neg_expectation_le l0 ω hn J hJ2)
  linarith [hbound]

/-- **The coarse-level pairwise maximal inequality**: `E[max_{p,q∈T} |radCvmProcessRel p q|] ≤
8·√(2 log|T|)` — for *any* finite `T` (no closeness/covering hypothesis needed), via the
`l0`-cancellation identity `radCvmProcessRel p q = radCvmProcessRel p0 q − radCvmProcessRel p0
p` for an arbitrary fixed anchor `p0 ∈ T`: `|radCvmProcessRel p q| ≤ |radCvmProcessRel p0 q| +
|radCvmProcessRel p0 p|`, so the pairwise sup is at most `2×` the single-anchor absolute-value
sup already bounded above. This is the "coarsest-level discrepancy" term the van der Vaart &
Wellner Theorem 2.2.4-style resolution (`OPEN_OBLIGATIONS.md`) needs — a fixed, `K`-independent
bound depending only on `T`'s cardinality, exactly matching the classical proof's structure
(no uniform Glivenko–Cantelli concentration bound required). -/
theorem radCvmProcessRel_pairwise_coarse_bound {d : ℕ} {n : ℕ} (ω : Fin n → (Fin d → ℝ))
    (hn : (0 : ℝ) < n) (T : Finset (CvMIndex d)) (p0 : CvMIndex d) (hp0 : p0 ∈ T)
    (hT2 : 2 ≤ T.card) :
    ∫ r, T.sup' (Finset.card_pos.mp (by omega))
        (fun p => T.sup' (Finset.card_pos.mp (by omega)) (fun q => |radCvmProcessRel p q ω r|))
        ∂(radSampleMeasure n)
      ≤ 8 * Real.sqrt (2 * Real.log T.card) := by
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hcancel : ∀ p q : CvMIndex d, ∀ r,
      radCvmProcessRel p q ω r = radCvmProcessRel p0 q ω r - radCvmProcessRel p0 p ω r := by
    intro p q r
    have h1 : radCvmProcessRel p0 q ω r - radCvmProcessRel p0 p ω r = radCvmProcessRel p q ω r := by
      unfold radCvmProcessRel
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have heq : cvmIncrement q p0 (ω i) - cvmIncrement p p0 (ω i) = cvmIncrement q p (ω i) := by
        unfold cvmIncrement; ring
      rw [← heq]; ring
    linarith [h1]
  have hpt : ∀ r, T.sup' hTne (fun p => T.sup' hTne (fun q => |radCvmProcessRel p q ω r|))
      ≤ 2 * T.sup' hTne (fun q => |radCvmProcessRel p0 q ω r|) := by
    intro r
    apply Finset.sup'_le
    intro p hp
    apply Finset.sup'_le
    intro q hq
    rw [hcancel p q r]
    calc |radCvmProcessRel p0 q ω r - radCvmProcessRel p0 p ω r|
        ≤ |radCvmProcessRel p0 q ω r| + |radCvmProcessRel p0 p ω r| := abs_sub _ _
      _ ≤ T.sup' hTne (fun q => |radCvmProcessRel p0 q ω r|)
          + T.sup' hTne (fun q => |radCvmProcessRel p0 q ω r|) := by
          gcongr
          · exact Finset.le_sup' (fun q => |radCvmProcessRel p0 q ω r|) hq
          · exact Finset.le_sup' (fun q => |radCvmProcessRel p0 q ω r|) hp
      _ = 2 * T.sup' hTne (fun q => |radCvmProcessRel p0 q ω r|) := by ring
  have h_int_lhs : Integrable (fun r => T.sup' hTne
      (fun p => T.sup' hTne (fun q => |radCvmProcessRel p q ω r|))) (radSampleMeasure n) := by
    have hmeas : Measurable (fun r => T.sup' hTne
        (fun p => T.sup' hTne (fun q => |radCvmProcessRel p q ω r|))) := by
      have hinner : ∀ p ∈ T,
          Measurable (fun r => T.sup' hTne (fun q => |radCvmProcessRel p q ω r|)) := by
        intro p _
        convert Finset.measurable_sup' hTne
          (fun q (_ : q ∈ T) => (radCvmProcessRel_meas_snd p q ω).abs) using 1
        funext r; simp only [Finset.sup'_apply]
      convert Finset.measurable_sup' hTne hinner using 1
      funext r; simp only [Finset.sup'_apply]
    apply Integrable.of_mem_Icc 0 (4 * Real.sqrt n) hmeas.aemeasurable
    refine Filter.Eventually.of_forall (fun r => ?_)
    rw [Set.mem_Icc]
    constructor
    · apply Finset.le_sup'_of_le _ hp0
      apply Finset.le_sup'_of_le _ hp0
      simp [radCvmProcessRel_self_eq_zero]
    · apply Finset.sup'_le; intro p _
      apply Finset.sup'_le; intro q _
      have h1 := radCvmProcessRel_bounded p0 q ω r
      have h2 := radCvmProcessRel_bounded p0 p ω r
      rw [hcancel p q r]
      calc |radCvmProcessRel p0 q ω r - radCvmProcessRel p0 p ω r|
          ≤ |radCvmProcessRel p0 q ω r| + |radCvmProcessRel p0 p ω r| := abs_sub _ _
        _ ≤ 2 * Real.sqrt n + 2 * Real.sqrt n := by linarith
        _ = 4 * Real.sqrt n := by ring
  have h_int_rhs : Integrable (fun r => 2 * T.sup' hTne
      (fun q => |radCvmProcessRel p0 q ω r|)) (radSampleMeasure n) :=
    (radCvmProcessRel_finiteSup_abs_integrable p0 ω T hTne).const_mul 2
  calc ∫ r, T.sup' hTne (fun p => T.sup' hTne (fun q => |radCvmProcessRel p q ω r|))
      ∂(radSampleMeasure n)
      ≤ ∫ r, 2 * T.sup' hTne (fun q => |radCvmProcessRel p0 q ω r|) ∂(radSampleMeasure n) :=
        integral_mono h_int_lhs h_int_rhs hpt
    _ = 2 * ∫ r, T.sup' hTne (fun q => |radCvmProcessRel p0 q ω r|) ∂(radSampleMeasure n) :=
        integral_const_mul 2 _
    _ ≤ 2 * (4 * Real.sqrt (2 * Real.log T.card)) := by
        gcongr
        exact radCvmProcessRel_finiteSup_abs_expectation_le p0 ω hn T hp0 hT2
    _ = 8 * Real.sqrt (2 * Real.log T.card) := by ring

end SteinGate
