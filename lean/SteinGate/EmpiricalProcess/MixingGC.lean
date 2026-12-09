/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mixing Glivenko–Cantelli via gridding + Chebyshev — kernel-proved

`DKWGridding.lean` proved the sup-norm DKW bound for **iid** samples: the
deterministic grid sandwich localizes the sup to `m` grid points, and the
two-sided Hoeffding inequality handles each point.  For **dependent**
(mixing) samples the exponential input is not available without a blocking /
Bernstein argument, but the *variance* route is: the summable covariance
envelope `|Cov(𝟙{X_j ≤ x}, 𝟙{X_k ≤ x})| ≤ Γ(dist j k)` (the
`IndicatorMixingBound` discipline — Bolthausen 1982 Lemma 2 gives
`Γ(d) = 16 α(d)` for α-mixing fields, and `Davydov.lean` / M2a give the
general moment versions) bounds the variance of the empirical CDF by
`Var(F_n(x)) ≤ 2 Σ'Γ / n`, and Chebyshev replaces Hoeffding at each grid
point.  The result is a **quantitative Glivenko–Cantelli theorem for mixing
sequences**, with the polynomial tail that is the honest price of dropping
independence at this level of generality.

## The chain

1. `variance_sum_indicator_le_mixing` — `Var(Σ_{i<n} 𝟙{X_i ≤ x}) ≤ n · 2Σ'Γ`
   from the per-pair covariance envelope: the finite-family variance
   expansion `abs_var_sum_le_sum_covBound` (BlockingCLT engine) plus the
   lag-collection bound `OptimalNormal.sum_dist_le_two_tsum`
   (MixingBootstrap).
2. `measureReal_abs_ecdf_sub_cdf_ge_le_mixing` — pointwise Chebyshev:
   `P(t ≤ |F_n(x) − F(x)|) ≤ 2Σ'Γ / (n t²)`.
3. `measureReal_exists_abs_ecdf_sub_cdf_ge_le_mixing` — sup-norm tail over
   an arbitrary mesh-`δ` grid (via `exists_dev_subset_biUnion_grid`, the
   probabilistic-input-agnostic half of `DKWGridding.lean`):
   `P(∃ x, ε ≤ |F_n(x) − F(x)|) ≤ m · 2Σ'Γ / (n (ε − δ)²)`.
4. `measureReal_exists_abs_ecdf_sub_cdf_ge_le_mixing_of_continuous` — the
   quantile-grid version for continuous `F` (mesh `1/(m+1)`).
5. `tendsto_measureReal_exists_abs_ecdf_sub_cdf_ge_mixing` — **the mixing
   Glivenko–Cantelli theorem (in probability)**: for continuous `F` and any
   `ε > 0`, `P(∃ x, ε ≤ |F_n(x) − F(x)|) → 0` as `n → ∞`, with the explicit
   `O(1/n)` rate from step 4.

## Honest scope boundary

*In probability, not almost surely.*  The `O(1/n)` tail is not summable, so
almost-sure Glivenko–Cantelli needs either a subsequence + interpolation
argument (`n_j = j²` blocks and monotonicity between blocks) or an
exponential inequality for mixing sums (blocking + Bernstein); both remain
open here. *Polynomial, not exponential.* Chebyshev is what a summable
covariance envelope buys without blocking; the mixing analogue of the
DKW exponential bound is the Dehling–Mikosch–Sørensen (2002) territory and
stays external.  The hypotheses ask for the covariance envelope at every
level `x` with a single summable `Γ` — exactly what Bolthausen's
indicator-covariance bound provides uniformly in `x`.

**References.** Glivenko (1933), Cantelli (1933); Bolthausen (1982), Ann.
Probab. 10, Lemma 2; Dehling, Mikosch & Sørensen (2002), *Empirical Process
Techniques for Dependent Data*, Birkhäuser; B. Sen (2022), *A Gentle
Introduction to Empirical Process Theory*, §Glivenko–Cantelli.
-/
import Mathlib
import SteinGate.EmpiricalProcess.DKWGridding
import SteinGate.Lattice.BlockingCLT
import SteinGate.Bootstrap.MixingBootstrap

namespace SteinGate

open Real Filter Topology MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ## Step 1: variance of the indicator sum under a covariance envelope -/

/-- **Variance of the indicator sum under a summable covariance envelope.**
*If `|Cov(𝟙{X_j ≤ x}, 𝟙{X_k ≤ x})| ≤ Γ(dist j k)` with `Γ ≥ 0` summable,
then* `Var(Σ_{i<n} 𝟙{X_i ≤ x}) ≤ n · 2Σ'Γ`.

The finite-family variance expansion (`abs_var_sum_le_sum_covBound`) bounds
the variance by the double sum `Σ_{j,k<n} Γ(dist j k)`; each row collects at
most two sites per lag (`OptimalNormal.sum_dist_le_two_tsum`), giving
`n · 2Σ'Γ`.  Note the diagonal is included: `Γ 0` must dominate
`Var(𝟙{X_j ≤ x}) ≤ 1/4`. -/
theorem variance_sum_indicator_le_mixing
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) [IsProbabilityMeasure P]
    {Γ : ℕ → ℝ} (hΓ0 : ∀ d, 0 ≤ Γ d) (hΓs : Summable Γ) (x : ℝ)
    (hcov : ∀ j k,
      |(∫ ω, (if X j ω ≤ x then (1 : ℝ) else 0)
            * (if X k ω ≤ x then (1 : ℝ) else 0) ∂P)
        - (∫ ω, if X j ω ≤ x then (1 : ℝ) else 0 ∂P)
            * (∫ ω, if X k ω ≤ x then (1 : ℝ) else 0 ∂P)|
        ≤ Γ (Nat.dist j k))
    (n : ℕ) :
    variance (fun ω => ∑ i ∈ Finset.range n,
        if X i ω ≤ x then (1 : ℝ) else 0) P
      ≤ n * (2 * ∑' d, Γ d) := by
  set Y : ℕ → Ω → ℝ := fun i ω => if X i ω ≤ x then 1 else 0 with hY
  have hg : Measurable fun v : ℝ => if v ≤ x then (1 : ℝ) else 0 :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hYm : ∀ i, Measurable (Y i) := fun i => hg.comp (hX i)
  have hYb : ∀ i ω, |Y i ω| ≤ 1 := fun i ω => by
    by_cases h : X i ω ≤ x <;> simp [hY, h]
  -- the finite-family variance expansion (BlockingCLT engine)
  have hengine := abs_var_sum_le_sum_covBound (μ := P) (Finset.range n) Y hYm
    (C := fun _ => 1) hYb (β := fun j k => Γ (Nat.dist j k))
    (fun j _ k _ => hcov j k)
  -- collapse the double sum against the envelope
  have hdouble : ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, Γ (Nat.dist j k)
      ≤ n * (2 * ∑' d, Γ d) := by
    calc ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, Γ (Nat.dist j k)
        ≤ ∑ _j ∈ Finset.range n, 2 * ∑' d, Γ d :=
          Finset.sum_le_sum fun j _ =>
            sum_dist_le_two_tsum hΓ0 hΓs j _
      _ = n * (2 * ∑' d, Γ d) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- identify the variance with the second-moment difference
  have hSm : Measurable (fun ω => ∑ i ∈ Finset.range n, Y i ω) :=
    Finset.measurable_sum _ (fun i _ => hYm i)
  have hSb : ∀ ω, ‖∑ i ∈ Finset.range n, Y i ω‖
      ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := fun ω => by
    rw [Real.norm_eq_abs]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hYb i ω)
  have hSmem : MemLp (fun ω => ∑ i ∈ Finset.range n, Y i ω) 2 P :=
    MemLp.of_bound hSm.aestronglyMeasurable _
      (Filter.Eventually.of_forall hSb)
  have hvar_eq : variance (fun ω => ∑ i ∈ Finset.range n, Y i ω) P
      = (∫ ω, (∑ i ∈ Finset.range n, Y i ω) ^ 2 ∂P)
        - (∫ ω, ∑ i ∈ Finset.range n, Y i ω ∂P) ^ 2 := by
    rw [variance_eq_sub hSmem]
    congr 1
  calc variance (fun ω => ∑ i ∈ Finset.range n, Y i ω) P
      = (∫ ω, (∑ i ∈ Finset.range n, Y i ω) ^ 2 ∂P)
        - (∫ ω, ∑ i ∈ Finset.range n, Y i ω ∂P) ^ 2 := hvar_eq
    _ ≤ |(∫ ω, (∑ i ∈ Finset.range n, Y i ω) ^ 2 ∂P)
        - (∫ ω, ∑ i ∈ Finset.range n, Y i ω ∂P) ^ 2| := le_abs_self _
    _ ≤ ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, Γ (Nat.dist j k) := hengine
    _ ≤ n * (2 * ∑' d, Γ d) := hdouble

/-! ## Step 2: the pointwise Chebyshev tail -/

/-- **Pointwise Chebyshev tail for the mixing empirical CDF.**  *Under the
covariance envelope at level `x`, for `n ≥ 1` and `t > 0`,*
`P(t ≤ |F_n(x) − F(x)|) ≤ 2Σ'Γ / (n t²)`.

Chebyshev (`meas_ge_le_variance_div_sq`) for the indicator sum, whose mean
is `n·F(x)` by identical distribution and whose variance is bounded by
Step 1. -/
theorem measureReal_abs_ecdf_sub_cdf_ge_le_mixing
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) [IsProbabilityMeasure P]
    {F : ℝ → ℝ} (hF : ∀ x, F x = P.real {ω | X 0 ω ≤ x})
    {Γ : ℕ → ℝ} (hΓ0 : ∀ d, 0 ≤ Γ d) (hΓs : Summable Γ) (x : ℝ)
    (hcov : ∀ j k,
      |(∫ ω, (if X j ω ≤ x then (1 : ℝ) else 0)
            * (if X k ω ≤ x then (1 : ℝ) else 0) ∂P)
        - (∫ ω, if X j ω ≤ x then (1 : ℝ) else 0 ∂P)
            * (∫ ω, if X k ω ≤ x then (1 : ℝ) else 0 ∂P)|
        ≤ Γ (Nat.dist j k))
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ |ecdf X n x ω - F x|} ≤ 2 * (∑' d, Γ d) / (n * t ^ 2) := by
  set Y : ℕ → Ω → ℝ := fun i ω => if X i ω ≤ x then 1 else 0 with hY
  set S : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, Y i ω with hS
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hg : Measurable fun v : ℝ => if v ≤ x then (1 : ℝ) else 0 :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hYm : ∀ i, Measurable (Y i) := fun i => hg.comp (hX i)
  have hYb : ∀ i ω, |Y i ω| ≤ 1 := fun i ω => by
    by_cases h : X i ω ≤ x <;> simp [hY, h]
  have hYint : ∀ i, Integrable (Y i) P := fun i =>
    Integrable.mono' (integrable_const 1) (hYm i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hYb i ω)
  -- the common mean is `F x`
  have hmean_i : ∀ i, ∫ ω, Y i ω ∂P = F x := by
    intro i
    have h1 : ∫ ω, Y i ω ∂P = ∫ ω, Y 0 ω ∂P := ((hident i).comp hg).integral_eq
    have hset : MeasurableSet {ω | X 0 ω ≤ x} := hX 0 measurableSet_Iic
    have h2 : (fun ω => Y 0 ω) = {ω | X 0 ω ≤ x}.indicator (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases h : X 0 ω ≤ x <;> simp [hY, h]
    rw [h1, h2, hF x]
    exact integral_indicator_one hset
  have hES : ∫ ω, S ω ∂P = n * F x := by
    rw [hS]
    rw [integral_finsetSum _ (fun i _ => hYint i)]
    simp only [hmean_i, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- `MemLp 2` for the bounded sum
  have hSm : Measurable S := Finset.measurable_sum _ (fun i _ => hYm i)
  have hSb : ∀ ω, ‖S ω‖ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := fun ω => by
    rw [Real.norm_eq_abs, hS]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => hYb i ω)
  have hSmem : MemLp S 2 P :=
    MemLp.of_bound hSm.aestronglyMeasurable _ (Filter.Eventually.of_forall hSb)
  -- Chebyshev at threshold `n t`
  have hnt : (0 : ℝ) < n * t := by positivity
  have hcheb := meas_ge_le_variance_div_sq (μ := P) hSmem hnt
  -- identify the events
  have hEeq : {ω | t ≤ |ecdf X n x ω - F x|}
      = {ω | (n : ℝ) * t ≤ |S ω - P[S]|} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have hPS : P[S] = (n : ℝ) * F x := hES
    have hsum : S ω - (n : ℝ) * F x = (n : ℝ) * (ecdf X n x ω - F x) := by
      rw [hS, ecdf]
      simp only [hY]
      field_simp
    rw [hPS, hsum, abs_mul, abs_of_pos hnpos]
    constructor
    · intro h
      exact mul_le_mul_of_nonneg_left h hnpos.le
    · intro h
      exact le_of_mul_le_mul_left h hnpos
  -- pass to real numbers
  have hreal : P.real {ω | (n : ℝ) * t ≤ |S ω - P[S]|}
      ≤ variance S P / ((n : ℝ) * t) ^ 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rwa [ENNReal.toReal_ofReal
      (div_nonneg (variance_nonneg _ _) (by positivity))] at h1
  rw [hEeq]
  refine hreal.trans ?_
  -- insert the variance bound and simplify
  have hvar := variance_sum_indicator_le_mixing hX hΓ0 hΓs x hcov n
  have h2 : variance S P / ((n : ℝ) * t) ^ 2
      ≤ ((n : ℝ) * (2 * ∑' d, Γ d)) / ((n : ℝ) * t) ^ 2 := by
    gcongr
  refine h2.trans (le_of_eq ?_)
  field_simp

/-! ## Step 3: the sup-norm tail over a grid -/

/-- **Mixing sup-norm deviation bound over an arbitrary grid
(kernel-proved).**  *Let `X 0, X 1, …` be identically distributed with CDF
`F` and indicator-covariance envelope `Γ` (summable, all levels), and let
`q 1, …, q m` be a grid with `F`-mesh `≤ δ < ε`.  Then for `n ≥ 1`,*

`P(∃ x, ε ≤ |F_n(x) − F(x)|) ≤ m · 2Σ'Γ / (n (ε − δ)²)`.

Same skeleton as the iid `measureReal_exists_abs_ecdf_sub_cdf_ge_le`, with
Chebyshev in place of Hoeffding at each grid point.  Note: no independence
hypothesis — dependence enters only through the covariance envelope. -/
theorem measureReal_exists_abs_ecdf_sub_cdf_ge_le_mixing
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) [IsProbabilityMeasure P]
    {F : ℝ → ℝ} (hF : ∀ x, F x = P.real {ω | X 0 ω ≤ x})
    {Γ : ℕ → ℝ} (hΓ0 : ∀ d, 0 ≤ Γ d) (hΓs : Summable Γ)
    (hcov : ∀ (y : ℝ) (j k : ℕ),
      |(∫ ω, (if X j ω ≤ y then (1 : ℝ) else 0)
            * (if X k ω ≤ y then (1 : ℝ) else 0) ∂P)
        - (∫ ω, if X j ω ≤ y then (1 : ℝ) else 0 ∂P)
            * (∫ ω, if X k ω ≤ y then (1 : ℝ) else 0 ∂P)|
        ≤ Γ (Nat.dist j k))
    {m : ℕ} (hm : 1 ≤ m) (q : ℕ → ℝ) {δ : ℝ}
    (h_first : F (q 1) ≤ δ) (h_last : 1 - F (q m) ≤ δ)
    (h_mesh : ∀ k, 1 ≤ k → k < m → F (q (k + 1)) - F (q k) ≤ δ)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hδε : δ < ε) :
    P.real {ω | ∃ x : ℝ, ε ≤ |ecdf X n x ω - F x|} ≤
      m * (2 * (∑' d, Γ d) / (n * (ε - δ) ^ 2)) := by
  have hFmono : Monotone F := by
    intro x y hxy
    rw [hF x, hF y]
    exact measureReal_mono (fun ω (h : X 0 ω ≤ x) => h.trans hxy)
  have hF0 : ∀ x, 0 ≤ F x := fun x => by rw [hF x]; exact measureReal_nonneg
  have hF1 : ∀ x, F x ≤ 1 := fun x => by
    rw [hF x]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
  have hincl := exists_dev_subset_biUnion_grid (X := X) hFmono hF0 hF1 hm q
    h_first h_last h_mesh n (ε := ε)
  refine (measureReal_mono hincl (measure_ne_top P _)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hpoint : ∀ k ∈ Finset.Icc 1 m,
      P.real {ω | ε - δ ≤ |ecdf X n (q k) ω - F (q k)|}
        ≤ 2 * (∑' d, Γ d) / (n * (ε - δ) ^ 2) := fun k _ =>
    measureReal_abs_ecdf_sub_cdf_ge_le_mixing hX hident hF hΓ0 hΓs (q k)
      (hcov (q k)) hn (sub_pos.mpr hδε)
  refine (Finset.sum_le_sum hpoint).trans ?_
  rw [Finset.sum_const, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul]
  exact le_rfl

/-! ## Step 4: the quantile grid for continuous CDFs -/

/-- **Mixing sup-norm deviation bound for continuous CDFs (quantile
grid).**  *For identically distributed `X i` with continuous CDF `F`,
indicator-covariance envelope `Γ`, any `m ≥ 1` with `1/(m+1) < ε`, and
`n ≥ 1`:*

`P(∃ x, ε ≤ |F_n(x) − F(x)|) ≤ m · 2Σ'Γ / (n (ε − 1/(m+1))²)`. -/
theorem measureReal_exists_abs_ecdf_sub_cdf_ge_le_mixing_of_continuous
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) [IsProbabilityMeasure P]
    {F : ℝ → ℝ} (hF : ∀ x, F x = P.real {ω | X 0 ω ≤ x}) (hFcont : Continuous F)
    {Γ : ℕ → ℝ} (hΓ0 : ∀ d, 0 ≤ Γ d) (hΓs : Summable Γ)
    (hcov : ∀ (y : ℝ) (j k : ℕ),
      |(∫ ω, (if X j ω ≤ y then (1 : ℝ) else 0)
            * (if X k ω ≤ y then (1 : ℝ) else 0) ∂P)
        - (∫ ω, if X j ω ≤ y then (1 : ℝ) else 0 ∂P)
            * (∫ ω, if X k ω ≤ y then (1 : ℝ) else 0 ∂P)|
        ≤ Γ (Nat.dist j k))
    {m : ℕ} (hm : 1 ≤ m) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hδε : 1 / ((m : ℝ) + 1) < ε) :
    P.real {ω | ∃ x : ℝ, ε ≤ |ecdf X n x ω - F x|} ≤
      m * (2 * (∑' d, Γ d) / (n * (ε - 1 / ((m : ℝ) + 1)) ^ 2)) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hquant : ∀ k : ℕ, 1 ≤ k → k ≤ m → ∃ x, F x = (k : ℝ) / ((m : ℝ) + 1) := by
    intro k hk1 hkm
    refine exists_cdf_eq (hX 0) hF hFcont ?_ ?_
    · have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      positivity
    · rw [div_lt_one hm1]
      have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
      linarith
  choose! q hq using hquant
  refine measureReal_exists_abs_ecdf_sub_cdf_ge_le_mixing hX hident hF
    hΓ0 hΓs hcov hm q ?_ ?_ ?_ hn hδε
  · rw [hq 1 le_rfl hm]
    norm_num
  · rw [hq m hm le_rfl]
    have h1 : (m : ℝ) / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) = 1 := by field_simp
    linarith
  · intro k hk1 hkm
    rw [hq (k + 1) (by omega) (by omega), hq k hk1 (by omega)]
    push_cast
    rw [div_sub_div_same]
    ring_nf
    exact le_rfl

/-! ## Step 5: the mixing Glivenko–Cantelli theorem (in probability) -/

/-- **Mixing Glivenko–Cantelli, in probability, with rate (kernel-proved).**
*Let `X 0, X 1, …` be identically distributed with continuous CDF `F`, and
suppose the indicator covariances admit a summable envelope uniformly in the
level:* `|Cov(𝟙{X_j ≤ y}, 𝟙{X_k ≤ y})| ≤ Γ(dist j k)` *with `Γ ≥ 0`
summable (for α-mixing sequences, `Γ(d) = 16 α(d)` by Bolthausen's Lemma 2).
Then for every `ε > 0`,*

`P(∃ x, ε ≤ |F_n(x) − F(x)|) → 0` *as* `n → ∞`,

*and the rate is `O(1/n)` (explicitly, `≤ m·2Σ'Γ/(ε − 1/(m+1))² · n⁻¹` for
any fixed `m > 1/ε − 1`).*  No independence assumption: dependence enters
only through `Γ`.

*Honest scope:* convergence in probability.  Almost-sure Glivenko–Cantelli
needs a summable tail (subsequence + interpolation, or a mixing exponential
inequality) and remains open here. -/
theorem tendsto_measureReal_exists_abs_ecdf_sub_cdf_ge_mixing
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) [IsProbabilityMeasure P]
    {F : ℝ → ℝ} (hF : ∀ x, F x = P.real {ω | X 0 ω ≤ x}) (hFcont : Continuous F)
    {Γ : ℕ → ℝ} (hΓ0 : ∀ d, 0 ≤ Γ d) (hΓs : Summable Γ)
    (hcov : ∀ (y : ℝ) (j k : ℕ),
      |(∫ ω, (if X j ω ≤ y then (1 : ℝ) else 0)
            * (if X k ω ≤ y then (1 : ℝ) else 0) ∂P)
        - (∫ ω, if X j ω ≤ y then (1 : ℝ) else 0 ∂P)
            * (∫ ω, if X k ω ≤ y then (1 : ℝ) else 0 ∂P)|
        ≤ Γ (Nat.dist j k))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => P.real {ω | ∃ x : ℝ, ε ≤ |ecdf X n x ω - F x|})
      atTop (𝓝 0) := by
  -- fix a grid size fine enough for `ε`
  obtain ⟨m, hm'⟩ := exists_nat_gt (1 / ε)
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      rw [h] at hm'
      simp only [Nat.cast_zero] at hm'
      have := one_div_pos.mpr hε
      linarith
    · exact h
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hδε : 1 / ((m : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hm1]
    rw [div_lt_iff₀ hε] at hm'
    nlinarith [hε]
  set T : ℝ := ∑' d, Γ d with hT
  have hs : (0 : ℝ) < (ε - 1 / ((m : ℝ) + 1)) ^ 2 := by
    have := sub_pos.mpr hδε
    positivity
  -- squeeze between `0` and `C/n`
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => measureReal_nonneg)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat
      (m * (2 * T) / (ε - 1 / ((m : ℝ) + 1)) ^ 2))
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  refine (measureReal_exists_abs_ecdf_sub_cdf_ge_le_mixing_of_continuous
    hX hident hF hFcont hΓ0 hΓs hcov hm hn hδε).trans (le_of_eq ?_)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp
  ring

end SteinGate
