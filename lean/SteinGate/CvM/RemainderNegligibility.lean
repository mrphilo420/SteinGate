/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Gap A: pointwise negligibility of the remainder `R_n(x,y)`

`GapAWindowSum.lean`'s own "what this still does not do" flagged exactly this: the
remainder `R_n(x,y) = (F̂_n(x)-F(x))(Ĝ_n(y)-F(y))` in the exact window-summed linearization
identity is identified algebraically, but its probabilistic negligibility
(`R_n = O_p(1/n)`, needing `Var(F̂_n(x)) = O(1/n)`) was not wired in. This file supplies
that — pointwise (at a fixed evaluation pair `(x,y)`, matching what the finite-dimensional
convergence step actually needs; *not* a uniform-in-`(x,y)` statement, which is a separate,
larger undertaking).

**Route.** `MixingGC.lean` already has this exact recipe, but for a `ℕ`-indexed iid-type
sequence — the wrong indexing for this project's `ℤ×ℤ`-indexed spatial window sums
(`windowIndicatorMean`), the same mismatch `GapAWindowSumVariance.lean` already had to work
around by re-deriving its own variance bound via `Z2`'s shell-counting rather than reusing
`MixingGC.lean` directly. This file does the same port for the *un-differenced* indicator
sum (needed here, as opposed to `GapAWindowSumVariance.lean`'s *differenced* one).
-/
import Mathlib
import SteinGate.CvM.GapAWindowSum
import SteinGate.CvM.VarianceScaledMixingCovariance
import SteinGate.Lattice.LatticeCLT
import SteinGate.Lattice.BlockingCLT

namespace SteinGate

open MeasureTheory Set Finset ProbabilityTheory Real

section RemainderNegligibility

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The indicator functional `1{X i ≤ z}`, as `ite (X i ω ≤ z) 1 0`. -/
private noncomputable def indLe (X : (ℤ × ℤ) → Ω → ℝ) (i : ℤ × ℤ) (z : ℝ) (ω : Ω) : ℝ :=
  if X i ω ≤ z then 1 else 0

private theorem indLe_eq_indicator (X : (ℤ × ℤ) → Ω → ℝ) (i : ℤ × ℤ) (z : ℝ) (ω : Ω) :
    indLe X i z ω = {ω' | X i ω' ≤ z}.indicator (1 : Ω → ℝ) ω := by
  unfold indLe Set.indicator
  simp only [Set.mem_ofPred_eq, Pi.one_apply]

private theorem measurable_indLe_field (X : (ℤ × ℤ) → Ω → ℝ) (i : ℤ × ℤ) (z : ℝ) :
    @Measurable Ω ℝ (fieldSigma X ({i} : Set (ℤ × ℤ))) _ (indLe X i z) := by
  unfold indLe
  exact Measurable.ite ((measurable_fieldSigma_apply X (Set.mem_singleton i)) measurableSet_Iic)
    measurable_const measurable_const

private theorem measurable_indLe (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ j, Measurable (X j))
    (i : ℤ × ℤ) (z : ℝ) : Measurable (indLe X i z) :=
  (measurable_indLe_field X i z).mono (fieldSigma_le X hXm {i}) le_rfl

private theorem abs_indLe_le_one (X : (ℤ × ℤ) → Ω → ℝ) (i : ℤ × ℤ) (z : ℝ) (ω : Ω) :
    |indLe X i z ω| ≤ 1 := by
  unfold indLe; split_ifs <;> norm_num

private theorem integrable_indLe (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ j, Measurable (X j))
    (i : ℤ × ℤ) (z : ℝ) : Integrable (indLe X i z) μ :=
  Integrable.mono' (integrable_const 1) (measurable_indLe X hXm i z).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact abs_indLe_le_one X i z ω)

private theorem abs_integral_indLe_le_one (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ j, Measurable (X j))
    (i : ℤ × ℤ) (z : ℝ) : |∫ ω, indLe X i z ω ∂μ| ≤ 1 := by
  calc |∫ ω, indLe X i z ω ∂μ| ≤ ∫ ω, |indLe X i z ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ω : Ω, (1 : ℝ) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _)
          (integrable_const 1) (Filter.Eventually.of_forall (abs_indLe_le_one X i z))
    _ = 1 := by rw [integral_const, smul_eq_mul, probReal_univ, mul_one]

/-- **Diagonal covariance bound.** `Var(indLe X i z) ≤ 1` — trivial, since `indLe` is
idempotent (`indLe² = indLe`, an indicator), so `Var = E[indLe] - E[indLe]² ≤ E[indLe] ≤ 1`. -/
private theorem abs_cov_indLe_diag_le (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ j, Measurable (X j))
    (i : ℤ × ℤ) (z : ℝ) :
    |(∫ ω, indLe X i z ω * indLe X i z ω ∂μ) - (∫ ω, indLe X i z ω ∂μ) * (∫ ω, indLe X i z ω ∂μ)|
      ≤ (1 : ℝ) := by
  have hsq : ∀ ω, indLe X i z ω * indLe X i z ω = indLe X i z ω := by
    intro ω; unfold indLe; split_ifs <;> ring
  have heq : (∫ ω, indLe X i z ω * indLe X i z ω ∂μ)
      = ∫ ω, indLe X i z ω ∂μ := integral_congr_ae (Filter.Eventually.of_forall hsq)
  rw [heq]
  have h1 : 0 ≤ ∫ ω, indLe X i z ω ∂μ :=
    integral_nonneg fun ω => by unfold indLe; split_ifs <;> norm_num
  have h2 : ∫ ω, indLe X i z ω ∂μ ≤ 1 := by
    have := abs_integral_indLe_le_one (μ := μ) X hXm i z
    rwa [abs_of_nonneg h1] at this
  rw [abs_of_nonneg (by nlinarith : (0:ℝ) ≤ (∫ ω, indLe X i z ω ∂μ)
      - (∫ ω, indLe X i z ω ∂μ) * (∫ ω, indLe X i z ω ∂μ))]
  nlinarith

/-- **Off-diagonal covariance bound.** For `i ≠ j`, under a field-mixing domination
`alphaMixCoef(fieldSigma X {i}, fieldSigma X {j}) ≤ α d`, `|Cov(indLe X i z, indLe X j z')|
≤ 4α d` — direct instantiation of `abs_cov_le_four_mul_alphaMixCoef_field` with `C₁=C₂=1`. -/
private theorem abs_cov_indLe_le (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ j, Measurable (X j))
    (i j : ℤ × ℤ) (z z' d : ℝ)
    (hmix : @alphaMixCoef Ω m0 μ (fieldSigma X ({i} : Set (ℤ × ℤ)))
        (fieldSigma X ({j} : Set (ℤ × ℤ))) ≤ d) :
    |(∫ ω, indLe X i z ω * indLe X j z' ω ∂μ)
        - (∫ ω, indLe X i z ω ∂μ) * (∫ ω, indLe X j z' ω ∂μ)|
      ≤ 4 * d := by
  have hkey := abs_cov_le_four_mul_alphaMixCoef_field (μ := μ) X hXm
    (measurable_indLe_field X i z) (measurable_indLe_field X j z')
    (abs_indLe_le_one X i z) (abs_indLe_le_one X j z') (by norm_num) (by norm_num)
  calc |(∫ ω, indLe X i z ω * indLe X j z' ω ∂μ)
        - (∫ ω, indLe X i z ω ∂μ) * (∫ ω, indLe X j z' ω ∂μ)|
      ≤ 4 * 1 * 1 * @alphaMixCoef Ω m0 μ (fieldSigma X ({i} : Set (ℤ × ℤ)))
          (fieldSigma X ({j} : Set (ℤ × ℤ))) := hkey
    _ ≤ 4 * d := by nlinarith [hmix]

/-- **Variance of the raw (un-differenced) window indicator sum.** *For a window `s`, under
a uniform field-mixing domination by `α` at the shifted sites,*
$$\mathrm{Var}\Bigl(\sum_{a\in s} \mathbb 1\{X_{a+\mathrm{shift}}\le z\}\Bigr)
  \le |s|\cdot\bigl(1 + 32\,{\textstyle\sum'_{k\ge1}} k\,\alpha(k)\bigr).$$
Diagonal terms (`a=b`) contribute `≤1` (`abs_cov_indLe_diag_le`); off-diagonal terms use
the field-covariance bound (`abs_cov_indLe_le`) plus `Z2.sum_dist_far_le`'s shell-counting
at `m=0`. -/
theorem windowIndicatorSum_variance_le
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (s : Finset (ℤ × ℤ))
    (shift : ℤ × ℤ) (z : ℝ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 ≤ α k)
    (hαsum : Summable (fun k : ℕ => (k : ℝ) * α k))
    (hmix : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → @alphaMixCoef Ω m0 μ
        (fieldSigma X ({a + shift} : Set (ℤ × ℤ))) (fieldSigma X ({b + shift} : Set (ℤ × ℤ)))
        ≤ α (distInf a b)) :
    variance (fun ω => ∑ a ∈ s, indLe X (a + shift) z ω) μ
      ≤ s.card * (1 + 32 * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * α k else 0)) := by
  set T : ℝ := ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * α k else 0) with hT_def
  have hT0 : 0 ≤ T := by
    rw [hT_def]; apply tsum_nonneg; intro k; split_ifs
    · exact mul_nonneg (Nat.cast_nonneg k) (hα0 k)
    · exact le_rfl
  set g : ℤ × ℤ → ℤ × ℤ := fun a => a + shift with hg_def
  have hginj : Function.Injective g := fun a b hab => by
    simp only [hg_def, add_left_inj] at hab; exact hab
  have hcov : ∀ a ∈ s, ∀ b ∈ s,
      |(∫ ω, indLe X (g a) z ω * indLe X (g b) z ω ∂μ)
          - (∫ ω, indLe X (g a) z ω ∂μ) * (∫ ω, indLe X (g b) z ω ∂μ)|
        ≤ (if a = b then (1 : ℝ) else 4 * α (distInf a b)) := by
    intro a _ b _
    split_ifs with hab
    · subst hab; exact abs_cov_indLe_diag_le X hXm (g a) z
    · exact abs_cov_indLe_le X hXm (g a) (g b) z z (α (distInf a b))
        (hmix a ‹a ∈ s› b ‹b ∈ s› hab)
  have hrow : ∀ a ∈ s, ∑ b ∈ s, (if a = b then (1 : ℝ) else 4 * α (distInf a b)) ≤ 1 + 32 * T := by
    intro a ha
    have hsplit : ∑ b ∈ s, (if a = b then (1 : ℝ) else 4 * α (distInf a b))
        = ∑ b ∈ s.filter (fun b => a = b), (if a = b then (1 : ℝ) else 4 * α (distInf a b))
          + ∑ b ∈ s.filter (fun b => a ≠ b), (if a = b then (1 : ℝ) else 4 * α (distInf a b)) := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun b => a = b)]
    rw [hsplit]
    have hdiag : ∑ b ∈ s.filter (fun b => a = b), (if a = b then (1 : ℝ) else 4 * α (distInf a b))
        ≤ 1 := by
      have hcard : (s.filter (fun b => a = b)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro b hb c hc
        rw [Finset.mem_filter] at hb hc
        rw [← hb.2, ← hc.2]
      calc ∑ b ∈ s.filter (fun b => a = b), (if a = b then (1 : ℝ) else 4 * α (distInf a b))
          ≤ ∑ b ∈ s.filter (fun b => a = b), (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro b hb
            rw [Finset.mem_filter] at hb
            rw [ite_eq_left hb.2]
        _ = (s.filter (fun b => a = b)).card * 1 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * 1 := by
            apply mul_le_mul_of_nonneg_right _ (by norm_num)
            exact_mod_cast hcard
        _ = 1 := by ring
    have hoffdiag : ∑ b ∈ s.filter (fun b => a ≠ b),
        (if a = b then (1 : ℝ) else 4 * α (distInf a b)) ≤ 32 * T := by
      have heq : ∑ b ∈ s.filter (fun b => a ≠ b),
          (if a = b then (1 : ℝ) else 4 * α (distInf a b))
          = ∑ b ∈ s.filter (fun b => a ≠ b), 4 * α (distInf a b) := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [Finset.mem_filter] at hb
        rw [ite_eq_right hb.2]
      rw [heq, ← Finset.mul_sum]
      have hfilter_eq : s.filter (fun b => a ≠ b) = s.filter (fun b => 1 ≤ distInf a b) := by
        apply Finset.filter_congr
        intro b _
        unfold distInf
        rw [ne_eq, Prod.ext_iff, not_and_or]
        omega
      rw [hfilter_eq]
      have := sum_dist_far_le s a 0 α hα0 hαsum
      simp only [Nat.zero_add] at this
      calc 4 * ∑ b ∈ s.filter (fun b => 1 ≤ distInf a b), α (distInf a b)
          ≤ 4 * (8 * T) := by
            apply mul_le_mul_of_nonneg_left this (by norm_num)
        _ = 32 * T := by ring
    linarith [hdiag, hoffdiag]
  have hmeas : ∀ a, Measurable (fun ω => indLe X (g a) z ω) := fun a => measurable_indLe X hXm (g a) z
  have hbdd : ∀ a ω, |indLe X (g a) z ω| ≤ (1 : ℝ) := fun a ω => abs_indLe_le_one X (g a) z ω
  have hengine := abs_var_sum_le_sum_covBound (μ := μ) s (fun a => indLe X (g a) z)
    hmeas hbdd hcov
  have hsum_le : ∑ a ∈ s, ∑ b ∈ s, (if a = b then (1 : ℝ) else 4 * α (distInf a b))
      ≤ s.card * (1 + 32 * T) := by
    calc ∑ a ∈ s, ∑ b ∈ s, (if a = b then (1 : ℝ) else 4 * α (distInf a b))
        ≤ ∑ _a ∈ s, (1 + 32 * T) := Finset.sum_le_sum hrow
      _ = s.card * (1 + 32 * T) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hSmeas : Measurable (fun ω => ∑ a ∈ s, indLe X (g a) z ω) :=
    Finset.measurable_sum s (fun a _ => hmeas a)
  have hSmem : MemLp (fun ω => ∑ a ∈ s, indLe X (g a) z ω) 2 μ := by
    apply MemLp.of_bound hSmeas.aestronglyMeasurable (s.card : ℝ)
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    calc |∑ a ∈ s, indLe X (g a) z ω| ≤ ∑ a ∈ s, |indLe X (g a) z ω| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ s, (1 : ℝ) := Finset.sum_le_sum (fun a _ => hbdd a ω)
      _ = s.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  calc variance (fun ω => ∑ a ∈ s, indLe X (g a) z ω) μ
      = (∫ ω, (∑ a ∈ s, indLe X (g a) z ω) ^ 2 ∂μ)
        - (∫ ω, ∑ a ∈ s, indLe X (g a) z ω ∂μ) ^ 2 := variance_eq_sub hSmem
    _ ≤ |(∫ ω, (∑ a ∈ s, indLe X (g a) z ω) ^ 2 ∂μ)
        - (∫ ω, ∑ a ∈ s, indLe X (g a) z ω ∂μ) ^ 2| := le_abs_self _
    _ ≤ ∑ a ∈ s, ∑ b ∈ s, (if a = b then (1 : ℝ) else 4 * α (distInf a b)) := hengine
    _ ≤ s.card * (1 + 32 * T) := hsum_le

/-- **The `n`-scaled corollary: `Var(F̂_n(z)) = O(1/n)`.** *For a nonempty window `s`,*
$$\mathrm{Var}(\widehat F_n(z)) \le \bigl(1 + 32\,{\textstyle\sum'_{k\ge1}} k\,\alpha(k)\bigr)
  \big/ |s|.$$
Pure rescaling of `windowIndicatorSum_variance_le` (`Var(cX)=c²Var(X)`, `c=|s|⁻¹`). -/
theorem windowIndicatorMean_variance_le
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (shift : ℤ × ℤ) (z : ℝ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 ≤ α k)
    (hαsum : Summable (fun k : ℕ => (k : ℝ) * α k))
    (hmix : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → @alphaMixCoef Ω m0 μ
        (fieldSigma X ({a + shift} : Set (ℤ × ℤ))) (fieldSigma X ({b + shift} : Set (ℤ × ℤ)))
        ≤ α (distInf a b)) :
    variance (windowIndicatorMean X s shift z) μ
      ≤ (1 + 32 * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * α k else 0)) / s.card := by
  have hn_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  set T : ℝ := ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * α k else 0) with hT_def
  have heq : windowIndicatorMean X s shift z
      = fun ω => (s.card : ℝ)⁻¹ * ∑ a ∈ s, indLe X (a + shift) z ω := by
    funext ω
    unfold windowIndicatorMean
    simp_rw [indLe_eq_indicator]
  rw [heq, variance_const_mul]
  have hvar := windowIndicatorSum_variance_le X hXm s shift z α hα0 hαsum hmix
  rw [← hT_def] at hvar
  calc (s.card : ℝ)⁻¹ ^ 2 * variance (fun ω => ∑ a ∈ s, indLe X (a + shift) z ω) μ
      ≤ (s.card : ℝ)⁻¹ ^ 2 * (s.card * (1 + 32 * T)) :=
        mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = (1 + 32 * T) / s.card := by field_simp

private theorem windowIndicatorMean_eq_indLe_sum (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (shift : ℤ × ℤ) (z : ℝ) :
    windowIndicatorMean X s shift z
      = fun ω => (s.card : ℝ)⁻¹ * ∑ a ∈ s, indLe X (a + shift) z ω := by
  funext ω; unfold windowIndicatorMean; simp_rw [indLe_eq_indicator]

theorem measurable_windowIndicatorMean (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ j, Measurable (X j))
    (s : Finset (ℤ × ℤ)) (shift : ℤ × ℤ) (z : ℝ) :
    Measurable (windowIndicatorMean X s shift z) := by
  rw [windowIndicatorMean_eq_indLe_sum]
  exact measurable_const.mul (Finset.measurable_sum s (fun a _ => measurable_indLe X hXm (a + shift) z))

theorem abs_windowIndicatorMean_le_one (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ j, Measurable (X j))
    (s : Finset (ℤ × ℤ)) (shift : ℤ × ℤ) (z : ℝ) (ω : Ω) :
    |windowIndicatorMean X s shift z ω| ≤ 1 := by
  rw [windowIndicatorMean_eq_indLe_sum]
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  have hn_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  calc (s.card : ℝ)⁻¹ * |∑ a ∈ s, indLe X (a + shift) z ω|
      ≤ (s.card : ℝ)⁻¹ * ∑ a ∈ s, |indLe X (a + shift) z ω| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (s.card : ℝ)⁻¹ * ∑ _a ∈ s, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun a _ => abs_indLe_le_one X (a + shift) z ω)) (inv_nonneg.mpr hn_pos.le)
    _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; field_simp

/-- **The mean of `F̂_n(z)` under stationarity.** *If `μ.real{X_{a+shift}≤z}` is the same
value `F_z` for every `a ∈ s` (a nonempty window), then `E[F̂_n(z)] = F_z` exactly.* -/
theorem integral_windowIndicatorMean_eq
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ j, Measurable (X j)) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (shift : ℤ × ℤ) (z F_z : ℝ)
    (hF : ∀ a ∈ s, μ.real {ω' | X (a + shift) ω' ≤ z} = F_z) :
    ∫ ω, windowIndicatorMean X s shift z ω ∂μ = F_z := by
  have heq : windowIndicatorMean X s shift z
      = fun ω => (s.card : ℝ)⁻¹ * ∑ a ∈ s, indLe X (a + shift) z ω := by
    funext ω; unfold windowIndicatorMean; simp_rw [indLe_eq_indicator]
  rw [heq, integral_const_mul]
  have hint : ∀ a ∈ s, Integrable (indLe X (a + shift) z) μ := fun a _ =>
    integrable_indLe X hXm (a + shift) z
  rw [integral_finsetSum s hint]
  have hterm : ∀ a ∈ s, ∫ ω, indLe X (a + shift) z ω ∂μ = F_z := by
    intro a ha
    have heq2 : (fun ω => indLe X (a + shift) z ω)
        = ({ω' | X (a + shift) ω' ≤ z}).indicator (1 : Ω → ℝ) :=
      funext (indLe_eq_indicator X (a + shift) z)
    have hmeasSet : MeasurableSet {ω' | X (a + shift) ω' ≤ z} :=
      (hXm (a + shift)) measurableSet_Iic
    have : ∫ ω, indLe X (a + shift) z ω ∂μ = μ.real {ω' | X (a + shift) ω' ≤ z} := by
      rw [heq2, integral_indicator hmeasSet]
      simp [setIntegral_const]
    rw [this]; exact hF a ha
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  field_simp

/-- **Pointwise negligibility of the remainder, in expectation.** *Under stationarity of
both marginals across the window `s` (nonempty),*
$$\mathbb{E}\bigl[|R_n(x,y)|\bigr]
  \le \sqrt{\bigl(1+32T_x\bigr)\bigl(1+32T_y\bigr)} \,\big/\, |s|,$$
*where `R_n(x,y)(ω) = (F̂_n(x)(ω)-F(x))(Ĝ_n(y)(ω)-F(y))`, `T_x, T_y` the respective
`Σ'k·α(k)` tails.* Cauchy–Schwarz (`abs_integral_mul_le_sqrt_mul_sqrt`) applied to
`|F̂_n(x)-F(x)|` and `|Ĝ_n(y)-F(y)|`, whose second moments are exactly
`Var(F̂_n(x)), Var(Ĝ_n(y))` by `integral_windowIndicatorMean_eq`. -/
theorem remainder_expectation_le
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ j, Measurable (X j)) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (t : ℤ × ℤ) (x y F_x F_y : ℝ)
    (hFx : ∀ a ∈ s, μ.real {ω' | X a ω' ≤ x} = F_x)
    (hFy : ∀ a ∈ s, μ.real {ω' | X (a + t) ω' ≤ y} = F_y)
    (αx : ℕ → ℝ) (hαx0 : ∀ k, 0 ≤ αx k) (hαxsum : Summable (fun k : ℕ => (k : ℝ) * αx k))
    (hmixx : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → @alphaMixCoef Ω m0 μ
        (fieldSigma X ({a} : Set (ℤ × ℤ))) (fieldSigma X ({b} : Set (ℤ × ℤ))) ≤ αx (distInf a b))
    (αy : ℕ → ℝ) (hαy0 : ∀ k, 0 ≤ αy k) (hαysum : Summable (fun k : ℕ => (k : ℝ) * αy k))
    (hmixy : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → @alphaMixCoef Ω m0 μ
        (fieldSigma X ({a + t} : Set (ℤ × ℤ))) (fieldSigma X ({b + t} : Set (ℤ × ℤ)))
        ≤ αy (distInf a b)) :
    (∫ ω, |(windowIndicatorMean X s 0 x ω - F_x) * (windowIndicatorMean X s t y ω - F_y)| ∂μ)
      ≤ Real.sqrt ((1 + 32 * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * αx k else 0))
          * (1 + 32 * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * αy k else 0))) / s.card := by
  set A : Ω → ℝ := fun ω => windowIndicatorMean X s 0 x ω - F_x with hA_def
  set B : Ω → ℝ := fun ω => windowIndicatorMean X s t y ω - F_y with hB_def
  set Tx : ℝ := ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * αx k else 0) with hTx_def
  set Ty : ℝ := ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * αy k else 0) with hTy_def
  have hTx0 : 0 ≤ Tx := by
    rw [hTx_def]; apply tsum_nonneg; intro k; split_ifs
    · exact mul_nonneg (Nat.cast_nonneg k) (hαx0 k)
    · exact le_rfl
  have hTy0 : 0 ≤ Ty := by
    rw [hTy_def]; apply tsum_nonneg; intro k; split_ifs
    · exact mul_nonneg (Nat.cast_nonneg k) (hαy0 k)
    · exact le_rfl
  have hmeanX : ∫ ω, windowIndicatorMean X s 0 x ω ∂μ = F_x :=
    integral_windowIndicatorMean_eq X hXm s hs 0 x F_x (fun a ha => by simpa using hFx a ha)
  have hmeanY : ∫ ω, windowIndicatorMean X s t y ω ∂μ = F_y :=
    integral_windowIndicatorMean_eq X hXm s hs t y F_y hFy
  have hintX : Integrable (windowIndicatorMean X s 0 x) μ :=
    Integrable.mono' (integrable_const 1) (measurable_windowIndicatorMean X hXm s 0 x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_windowIndicatorMean_le_one X hXm s 0 x ω)
  have hintY : Integrable (windowIndicatorMean X s t y) μ :=
    Integrable.mono' (integrable_const 1) (measurable_windowIndicatorMean X hXm s t y).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_windowIndicatorMean_le_one X hXm s t y ω)
  have hintX2 : Integrable (fun ω => (windowIndicatorMean X s 0 x ω) ^ 2) μ :=
    Integrable.mono' (integrable_const 1)
      ((measurable_windowIndicatorMean X hXm s 0 x).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        calc (windowIndicatorMean X s 0 x ω) ^ 2 = |windowIndicatorMean X s 0 x ω| ^ 2 :=
              (sq_abs _).symm
          _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
              (abs_windowIndicatorMean_le_one X hXm s 0 x ω) 2
          _ = 1 := by norm_num)
  have hintY2 : Integrable (fun ω => (windowIndicatorMean X s t y ω) ^ 2) μ :=
    Integrable.mono' (integrable_const 1)
      ((measurable_windowIndicatorMean X hXm s t y).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        calc (windowIndicatorMean X s t y ω) ^ 2 = |windowIndicatorMean X s t y ω| ^ 2 :=
              (sq_abs _).symm
          _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
              (abs_windowIndicatorMean_le_one X hXm s t y ω) 2
          _ = 1 := by norm_num)
  have hMemLpX : MemLp (windowIndicatorMean X s 0 x) 2 μ :=
    MemLp.of_bound (measurable_windowIndicatorMean X hXm s 0 x).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_windowIndicatorMean_le_one X hXm s 0 x ω)
  have hMemLpY : MemLp (windowIndicatorMean X s t y) 2 μ :=
    MemLp.of_bound (measurable_windowIndicatorMean X hXm s t y).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact abs_windowIndicatorMean_le_one X hXm s t y ω)
  have hvarX_eq : variance (windowIndicatorMean X s 0 x) μ
      = (∫ ω, (windowIndicatorMean X s 0 x ω) ^ 2 ∂μ) - F_x ^ 2 := by
    rw [variance_eq_sub hMemLpX, hmeanX]
    simp only [Pi.pow_apply]
  have hvarY_eq : variance (windowIndicatorMean X s t y) μ
      = (∫ ω, (windowIndicatorMean X s t y ω) ^ 2 ∂μ) - F_y ^ 2 := by
    rw [variance_eq_sub hMemLpY, hmeanY]
    simp only [Pi.pow_apply]
  have hAsq_integral : ∫ ω, A ω ^ 2 ∂μ = variance (windowIndicatorMean X s 0 x) μ := by
    have hptw : ∀ ω, A ω ^ 2 = (windowIndicatorMean X s 0 x ω) ^ 2
        - 2 * F_x * windowIndicatorMean X s 0 x ω + F_x ^ 2 := by
      intro ω; rw [hA_def]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hptw),
      integral_add (hintX2.sub' (hintX.const_mul (2 * F_x))) (integrable_const (F_x ^ 2)),
      integral_sub hintX2 (hintX.const_mul (2 * F_x)), integral_const_mul, hmeanX,
      integral_const, smul_eq_mul, probReal_univ, one_mul, hvarX_eq]
    ring
  have hBsq_integral : ∫ ω, B ω ^ 2 ∂μ = variance (windowIndicatorMean X s t y) μ := by
    have hptw : ∀ ω, B ω ^ 2 = (windowIndicatorMean X s t y ω) ^ 2
        - 2 * F_y * windowIndicatorMean X s t y ω + F_y ^ 2 := by
      intro ω; rw [hB_def]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hptw),
      integral_add (hintY2.sub' (hintY.const_mul (2 * F_y))) (integrable_const (F_y ^ 2)),
      integral_sub hintY2 (hintY.const_mul (2 * F_y)), integral_const_mul, hmeanY,
      integral_const, smul_eq_mul, probReal_univ, one_mul, hvarY_eq]
    ring
  have hvarX_le : variance (windowIndicatorMean X s 0 x) μ ≤ (1 + 32 * Tx) / s.card :=
    windowIndicatorMean_variance_le X hXm s hs 0 x αx hαx0 hαxsum
      (fun a ha b hb hab => by simpa using hmixx a ha b hb hab)
  have hvarY_le : variance (windowIndicatorMean X s t y) μ ≤ (1 + 32 * Ty) / s.card :=
    windowIndicatorMean_variance_le X hXm s hs t y αy hαy0 hαysum hmixy
  have hAbdd : ∀ ω, |A ω| ≤ 1 + |F_x| := fun ω => by
    rw [hA_def]
    calc |windowIndicatorMean X s 0 x ω - F_x|
        ≤ |windowIndicatorMean X s 0 x ω| + |F_x| := abs_sub _ _
      _ ≤ 1 + |F_x| := by linarith [abs_windowIndicatorMean_le_one X hXm s 0 x ω]
  have hBbdd : ∀ ω, |B ω| ≤ 1 + |F_y| := fun ω => by
    rw [hB_def]
    calc |windowIndicatorMean X s t y ω - F_y|
        ≤ |windowIndicatorMean X s t y ω| + |F_y| := abs_sub _ _
      _ ≤ 1 + |F_y| := by linarith [abs_windowIndicatorMean_le_one X hXm s t y ω]
  have hAmeas : Measurable A := (measurable_windowIndicatorMean X hXm s 0 x).sub measurable_const
  have hBmeas : Measurable B := (measurable_windowIndicatorMean X hXm s t y).sub measurable_const
  have hA2int : Integrable (fun ω => A ω ^ 2) μ :=
    Integrable.mono' (integrable_const ((1 + |F_x|) ^ 2)) (hAmeas.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        calc A ω ^ 2 = |A ω| ^ 2 := (sq_abs _).symm
          _ ≤ (1 + |F_x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hAbdd ω) 2)
  have hB2int : Integrable (fun ω => B ω ^ 2) μ :=
    Integrable.mono' (integrable_const ((1 + |F_y|) ^ 2)) (hBmeas.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        calc B ω ^ 2 = |B ω| ^ 2 := (sq_abs _).symm
          _ ≤ (1 + |F_y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hBbdd ω) 2)
  have hABint : Integrable (fun ω => A ω * B ω) μ :=
    Integrable.mono' (integrable_const ((1 + |F_x|) * (1 + |F_y|))) (hAmeas.mul hBmeas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        calc |A ω * B ω| = |A ω| * |B ω| := abs_mul _ _
          _ ≤ (1 + |F_x|) * (1 + |F_y|) :=
              mul_le_mul (hAbdd ω) (hBbdd ω) (abs_nonneg _) (by positivity))
  have habsA2 : Integrable (fun ω => |A ω| ^ 2) μ := by simpa [sq_abs] using hA2int
  have habsB2 : Integrable (fun ω => |B ω| ^ 2) μ := by simpa [sq_abs] using hB2int
  have habsAB : Integrable (fun ω => |A ω| * |B ω|) μ := by
    have hrw : (fun ω => |A ω| * |B ω|) = fun ω => |A ω * B ω| :=
      funext fun ω => (abs_mul _ _).symm
    rw [hrw]; exact hABint.abs
  have hcs := abs_integral_mul_le_sqrt_mul_sqrt (μ := μ) habsA2 habsB2 habsAB
  have hnonneg : 0 ≤ ∫ ω, |A ω| * |B ω| ∂μ :=
    integral_nonneg fun ω => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [abs_of_nonneg hnonneg] at hcs
  have heqLHS : ∫ ω, |A ω * B ω| ∂μ = ∫ ω, |A ω| * |B ω| ∂μ := by
    apply integral_congr_ae; filter_upwards with ω; rw [abs_mul]
  have heqA2 : ∫ ω, |A ω| ^ 2 ∂μ = ∫ ω, A ω ^ 2 ∂μ := by
    apply integral_congr_ae; filter_upwards with ω; rw [sq_abs]
  have heqB2 : ∫ ω, |B ω| ^ 2 ∂μ = ∫ ω, B ω ^ 2 ∂μ := by
    apply integral_congr_ae; filter_upwards with ω; rw [sq_abs]
  have hn_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hfinal : Real.sqrt ((1 + 32 * Tx) / s.card) * Real.sqrt ((1 + 32 * Ty) / s.card)
      = Real.sqrt ((1 + 32 * Tx) * (1 + 32 * Ty)) / s.card := by
    rw [Real.sqrt_div (by linarith : (0:ℝ) ≤ 1 + 32 * Tx) (s.card : ℝ),
      Real.sqrt_div (by linarith : (0:ℝ) ≤ 1 + 32 * Ty) (s.card : ℝ),
      div_mul_div_comm, ← Real.sqrt_mul (by linarith), Real.mul_self_sqrt hn_pos.le]
  calc ∫ ω, |A ω * B ω| ∂μ
      = ∫ ω, |A ω| * |B ω| ∂μ := heqLHS
    _ ≤ Real.sqrt (∫ ω, |A ω| ^ 2 ∂μ) * Real.sqrt (∫ ω, |B ω| ^ 2 ∂μ) := hcs
    _ = Real.sqrt (∫ ω, A ω ^ 2 ∂μ) * Real.sqrt (∫ ω, B ω ^ 2 ∂μ) := by rw [heqA2, heqB2]
    _ = Real.sqrt (variance (windowIndicatorMean X s 0 x) μ)
          * Real.sqrt (variance (windowIndicatorMean X s t y) μ) := by
        rw [hAsq_integral, hBsq_integral]
    _ ≤ Real.sqrt ((1 + 32 * Tx) / s.card) * Real.sqrt ((1 + 32 * Ty) / s.card) :=
        mul_le_mul (Real.sqrt_le_sqrt hvarX_le) (Real.sqrt_le_sqrt hvarY_le)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt ((1 + 32 * Tx) * (1 + 32 * Ty)) / s.card := hfinal

/-- **The tail bound — `R_n(x,y) = O_p(1/n)`, explicitly.** *Markov's inequality applied to
`remainder_expectation_le`: for any `ε > 0`,*
$$\mathbb{P}\bigl(\varepsilon \le |R_n(x,y)|\bigr)
  \le \sqrt{(1+32T_x)(1+32T_y)} \,\big/\, (|s|\,\varepsilon).$$
This is the explicit `O(1/n)` rate the paper's Gap A roadmap asked for: for any fixed `ε`,
the right-hand side `→ 0` as `|s| → ∞`. -/
theorem measureReal_abs_remainder_ge_le
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ j, Measurable (X j)) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (t : ℤ × ℤ) (x y F_x F_y : ℝ)
    (hFx : ∀ a ∈ s, μ.real {ω' | X a ω' ≤ x} = F_x)
    (hFy : ∀ a ∈ s, μ.real {ω' | X (a + t) ω' ≤ y} = F_y)
    (αx : ℕ → ℝ) (hαx0 : ∀ k, 0 ≤ αx k) (hαxsum : Summable (fun k : ℕ => (k : ℝ) * αx k))
    (hmixx : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → @alphaMixCoef Ω m0 μ
        (fieldSigma X ({a} : Set (ℤ × ℤ))) (fieldSigma X ({b} : Set (ℤ × ℤ))) ≤ αx (distInf a b))
    (αy : ℕ → ℝ) (hαy0 : ∀ k, 0 ≤ αy k) (hαysum : Summable (fun k : ℕ => (k : ℝ) * αy k))
    (hmixy : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → @alphaMixCoef Ω m0 μ
        (fieldSigma X ({a + t} : Set (ℤ × ℤ))) (fieldSigma X ({b + t} : Set (ℤ × ℤ)))
        ≤ αy (distInf a b))
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |(windowIndicatorMean X s 0 x ω - F_x) * (windowIndicatorMean X s t y ω - F_y)|}
      ≤ Real.sqrt ((1 + 32 * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * αx k else 0))
          * (1 + 32 * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * αy k else 0))) / (s.card * ε) := by
  set R : Ω → ℝ := fun ω =>
    |(windowIndicatorMean X s 0 x ω - F_x) * (windowIndicatorMean X s t y ω - F_y)| with hR_def
  have hRnonneg : 0 ≤ᵐ[μ] R := Filter.Eventually.of_forall fun ω => abs_nonneg _
  have hRmeas : Measurable R :=
    (((measurable_windowIndicatorMean X hXm s 0 x).sub measurable_const).mul
      ((measurable_windowIndicatorMean X hXm s t y).sub measurable_const)).abs
  have hAbdd : ∀ ω, |windowIndicatorMean X s 0 x ω - F_x| ≤ 1 + |F_x| := fun ω => by
    calc |windowIndicatorMean X s 0 x ω - F_x|
        ≤ |windowIndicatorMean X s 0 x ω| + |F_x| := abs_sub _ _
      _ ≤ 1 + |F_x| := by linarith [abs_windowIndicatorMean_le_one X hXm s 0 x ω]
  have hBbdd : ∀ ω, |windowIndicatorMean X s t y ω - F_y| ≤ 1 + |F_y| := fun ω => by
    calc |windowIndicatorMean X s t y ω - F_y|
        ≤ |windowIndicatorMean X s t y ω| + |F_y| := abs_sub _ _
      _ ≤ 1 + |F_y| := by linarith [abs_windowIndicatorMean_le_one X hXm s t y ω]
  have hRint : Integrable R μ := by
    apply Integrable.mono' (integrable_const ((1 + |F_x|) * (1 + |F_y|))) hRmeas.aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, hR_def, abs_abs]
    calc |(windowIndicatorMean X s 0 x ω - F_x) * (windowIndicatorMean X s t y ω - F_y)|
        = |windowIndicatorMean X s 0 x ω - F_x| * |windowIndicatorMean X s t y ω - F_y| := abs_mul _ _
      _ ≤ (1 + |F_x|) * (1 + |F_y|) := mul_le_mul (hAbdd ω) (hBbdd ω) (abs_nonneg _) (by positivity)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hRnonneg hRint ε
  have hexp := remainder_expectation_le X hXm s hs t x y F_x F_y hFx hFy
    αx hαx0 hαxsum hmixx αy hαy0 hαysum hmixy
  have hdiv : μ.real {ω | ε ≤ R ω}
      ≤ Real.sqrt ((1 + 32 * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * αx k else 0))
          * (1 + 32 * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * αy k else 0))) / (s.card * ε) := by
    rw [le_div_iff₀ (by positivity)]
    calc μ.real {ω | ε ≤ R ω} * (s.card * ε)
        = ε * μ.real {x_1 | ε ≤ R x_1} * s.card := by ring
      _ ≤ (∫ ω, R ω ∂μ) * s.card :=
          mul_le_mul_of_nonneg_right hmarkov (by positivity)
      _ ≤ (Real.sqrt ((1 + 32 * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * αx k else 0))
            * (1 + 32 * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * αy k else 0))) / s.card) * s.card :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = Real.sqrt ((1 + 32 * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * αx k else 0))
            * (1 + 32 * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * αy k else 0))) := by
          have hn_pos : (0 : ℝ) < (s.card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr hs
          field_simp
  exact hdiv

end RemainderNegligibility

end SteinGate
