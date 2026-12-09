/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The unbounded-moment Davydov covariance inequality (the Rio residual, moment form)

The bounded covariance bound M2a (`abs_cov_le_four_mul_alphaMixCoef`,
`lean/SteinGate/CovarianceBound.lean`) requires `|X| ≤ C₁`, `|Y| ≤ C₂`.  Every ledger
in this chain lists its unbounded extension — Davydov's inequality, the moment
step of Rio's theory (Rio 2017 §1.4; Davydov 1968; Doukhan 1994 §1.2.2) — as a
named published-theorem residual: `BoundedFunctoriality.lean` (the unbounded
half of CORE-3/SB-H8), the `StationaryAlphaMixing` interface docstring (the
canonical envelope `Γ(d) ≍ M² α(d)^{δ/(2+δ)}`), and the obligation ledger
(#2–#4 "de-vacuified to named published-theorem residuals (Davydov, …)").
This file closes the moment form in the kernel:

* `clamp` — the two-sided truncation `x ↦ max (−τ) (min x τ)`, continuous,
  bounded by `τ`, with `|x − clamp τ x| ≤ |x|` and
  `x − clamp τ x ≠ 0 → τ < |x|`;
* `abs_cov_le_truncation_of_moment` — **the master truncated bound**: for
  `σ(mM)`- and `σ(mN)`-measurable `X, Y` with `p`-th absolute moments (`p > 2`)
  bounded by `Mp`, every truncation level `τ > 0` gives
  `|Cov(X,Y)| ≤ 4τ²α + 5·Mp·τ^{2−p} + Mp²·τ^{2−2p}`,
  by the four-way split `Cov(X̄,Ȳ) + Cov(X̄,Ỹ) + Cov(X̃,Ȳ) + Cov(X̃,Ỹ)`
  (M2a on the bounded block; Markov-type tail bounds and the pointwise AM–GM
  `|bd| ≤ (b²+d²)/2` elsewhere — no Hölder machinery needed);
* `abs_cov_le_davydov` — **Davydov's inequality**: optimizing
  `τ = M·α^{−1/p}` (with `Mp = M^p`),
  `|Cov(X,Y)| ≤ 10·M²·α^{1−2/p}`.
  With `p = 2 + δ` the exponent is `δ/(2+δ)` — exactly the Künsch (1989)
  condition-(H) envelope shape the `StationaryAlphaMixing` interface asks for,
  so `Summable (α^{δ/(2+δ)})` now *implies* `Summable Γ` with
  `Γ(d) = 10·M²·α(d)^{δ/(2+δ)}` for `(2+δ)`-moment-bounded field functionals.
  The `α = 0` case is included (the master bound forces `Cov = 0` as
  `τ → ∞`), so no positivity side condition is needed.

The classical statement carries constant `8` (Davydov) or `4` with quantile
sharpness (Rio); the constant `10` here reflects the elementary four-way-split
route and is not optimized.  What remains genuinely open of Rio's theory is the
*quantile-function* refinement (Rio 2017, Theorem 1.1), which is strictly
sharper than any moment form; the moment form formalized here is the one every
consumer in this chain actually cites.
-/
import Mathlib
import SteinGate.Lattice.CovarianceBound

namespace SteinGate

open Real MeasureTheory Filter Topology

/-! ## The two-sided truncation -/

/-- **Two-sided truncation (clamp).** `clamp τ x = max (−τ) (min x τ)`:
the value `x` pushed into `[−τ, τ]`. -/
noncomputable def clamp (τ x : ℝ) : ℝ := max (-τ) (min x τ)

lemma continuous_clamp (τ : ℝ) : Continuous (clamp τ) :=
  continuous_const.max (continuous_id.min continuous_const)

lemma abs_clamp_le {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) : |clamp τ x| ≤ τ := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

lemma abs_sub_clamp_le {τ : ℝ} (hτ : 0 ≤ τ) (x : ℝ) : |x - clamp τ x| ≤ |x| := by
  unfold clamp
  rcases le_total x (-τ) with h | h
  · rw [max_eq_left (le_trans (min_le_left _ _) h)]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith : x ≤ 0)]
    linarith
  · rcases le_total x τ with h' | h'
    · rw [min_eq_left h', max_eq_right h, sub_self, abs_zero]
      exact abs_nonneg x
    · rw [min_eq_right h', max_eq_right (by linarith)]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith : 0 ≤ x)]
      linarith

lemma lt_abs_of_sub_clamp_ne_zero {τ x : ℝ} (hτ : 0 ≤ τ)
    (h : x - clamp τ x ≠ 0) : τ < |x| := by
  unfold clamp at h
  by_contra hle
  push Not at hle
  rw [abs_le] at hle
  apply h
  rw [min_eq_left hle.2, max_eq_right hle.1, sub_self]

/-! ## Pointwise majorants -/

/-- `|x| ≤ 1 + |x|^p` for `p ≥ 1` — the integrability majorant. -/
lemma abs_le_one_add_abs_rpow {p : ℝ} (hp : 1 ≤ p) (x : ℝ) :
    |x| ≤ 1 + |x| ^ p := by
  rcases le_total (|x|) 1 with h | h
  · have : (0:ℝ) ≤ |x| ^ p := Real.rpow_nonneg (abs_nonneg x) p
    linarith
  · calc |x| = |x| ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ |x| ^ p := Real.rpow_le_rpow_of_exponent_le h hp
      _ ≤ 1 + |x| ^ p := by linarith

/-- `x² ≤ 1 + |x|^p` for `p ≥ 2` — the square-integrability majorant. -/
lemma sq_le_one_add_abs_rpow {p : ℝ} (hp : 2 ≤ p) (x : ℝ) :
    x ^ 2 ≤ 1 + |x| ^ p := by
  rcases le_total (|x|) 1 with h | h
  · have h1 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    have : (0:ℝ) ≤ |x| ^ p := Real.rpow_nonneg (abs_nonneg x) p
    linarith
  · have h1 : x ^ 2 = |x| ^ ((2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, sq_abs]
    have h2 : |x| ^ ((2 : ℕ) : ℝ) ≤ |x| ^ p :=
      Real.rpow_le_rpow_of_exponent_le h (by push_cast; linarith)
    rw [h1]
    linarith

/-- **Pointwise tail estimate.** For `x` outside the truncation window the
`k`-th power of the tail, weighted by `τ^e`, is dominated by `|x|^p`
(`p = k + e`). -/
lemma abs_sub_clamp_pow_mul_rpow_le {τ p e : ℝ} (hτ : 0 < τ) (he : 0 ≤ e)
    {k : ℕ} (hk : k ≠ 0) (hpe : (k : ℝ) + e = p) (x : ℝ) :
    |x - clamp τ x| ^ k * τ ^ e ≤ |x| ^ p := by
  rcases eq_or_ne (x - clamp τ x) 0 with h | h
  · rw [h, abs_zero, zero_pow hk, zero_mul]
    exact Real.rpow_nonneg (abs_nonneg x) p
  · have hlt : τ < |x| := lt_abs_of_sub_clamp_ne_zero hτ.le h
    have hx : 0 < |x| := hτ.trans hlt
    have h1 : |x - clamp τ x| ^ k ≤ |x| ^ k :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_sub_clamp_le hτ.le x) k
    have h2 : τ ^ e ≤ |x| ^ e := Real.rpow_le_rpow hτ.le hlt.le he
    calc |x - clamp τ x| ^ k * τ ^ e
        ≤ |x| ^ k * |x| ^ e :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hτ.le e)
            (pow_nonneg (abs_nonneg _) k)
      _ = |x| ^ ((k : ℝ) + e) := by
          rw [Real.rpow_add hx, Real.rpow_natCast]
      _ = |x| ^ p := by rw [hpe]

/-- `|a − b| ≤ |a| + |b|`. -/
private lemma abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  calc |a - b| = |a + -b| := by rw [sub_eq_add_neg]
    _ ≤ |a| + |-b| := abs_add_le _ _
    _ = |a| + |b| := by rw [abs_neg]

/-! ## The master truncated covariance bound (ambient core) -/

variable {Ω : Type*}

set_option maxHeartbeats 1000000 in
/-- **Master truncated Davydov bound, ambient core.**  *For measurable `X, Y`
on a probability space with `∫|X|^p, ∫|Y|^p ≤ Mp` (`p > 2`) and truncation
level `τ > 0`, IF the truncated pair satisfies the bounded covariance bound
`|Cov(clamp τ ∘ X, clamp τ ∘ Y)| ≤ 4τ²·α` (the M2a input, taken as a
hypothesis so this core never mentions sub-σ-algebras), THEN*
`|Cov(X,Y)| ≤ 4τ²·α + 5·Mp·τ^{2−p} + Mp²·τ^{2−2p}`.

Four-way split at level `τ`: `X = X̄ + X̃`, `Y = Ȳ + Ỹ` with `X̄ = clamp τ X`.
The `(X̄,Ȳ)` block is the hypothesis; the mixed blocks are `≤ 2τ·E|Ỹ|`-type
bounds; the `(X̃,Ỹ)` block uses `|bd| ≤ (b²+d²)/2` and the product of first
tail moments.  Markov's inequality in the multiplied form
`|X̃|^k·τ^e ≤ |X|^p` supplies the tail moments. -/
theorem abs_cov_le_truncation_core
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hXa : Measurable X) (hYa : Measurable Y)
    {p Mp τ α : ℝ} (hp : 2 < p) (hMp : 0 ≤ Mp) (hτ : 0 < τ)
    (hXi : Integrable (fun ω => |X ω| ^ p) μ)
    (hYi : Integrable (fun ω => |Y ω| ^ p) μ)
    (hXm : ∫ ω, |X ω| ^ p ∂μ ≤ Mp) (hYm : ∫ ω, |Y ω| ^ p ∂μ ≤ Mp)
    (hAC : |(∫ ω, clamp τ (X ω) * clamp τ (Y ω) ∂μ)
        - (∫ ω, clamp τ (X ω) ∂μ) * (∫ ω, clamp τ (Y ω) ∂μ)|
        ≤ 4 * τ ^ 2 * α) :
    |(∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)|
      ≤ 4 * τ ^ 2 * α + 5 * Mp * τ ^ (2 - p) + Mp ^ 2 * τ ^ (2 - 2 * p) := by
  -- the four pieces
  set A : Ω → ℝ := fun ω => clamp τ (X ω) with hA_def
  set B : Ω → ℝ := fun ω => X ω - A ω with hB_def
  set C : Ω → ℝ := fun ω => clamp τ (Y ω) with hC_def
  set D : Ω → ℝ := fun ω => Y ω - C ω with hD_def
  have hAa : Measurable A := (continuous_clamp τ).measurable.comp hXa
  have hCa : Measurable C := (continuous_clamp τ).measurable.comp hYa
  have hBa : Measurable B := hXa.sub hAa
  have hDa : Measurable D := hYa.sub hCa
  have hAb : ∀ ω, |A ω| ≤ τ := fun ω => abs_clamp_le hτ.le (X ω)
  have hCb : ∀ ω, |C ω| ≤ τ := fun ω => abs_clamp_le hτ.le (Y ω)
  have hBb : ∀ ω, |B ω| ≤ |X ω| := fun ω => abs_sub_clamp_le hτ.le (X ω)
  have hDb : ∀ ω, |D ω| ≤ |Y ω| := fun ω => abs_sub_clamp_le hτ.le (Y ω)
  -- integrability battery
  have hmaj : ∀ {Z : Ω → ℝ}, Integrable (fun ω => |Z ω| ^ p) μ →
      Integrable (fun ω => 1 + |Z ω| ^ p) μ :=
    fun hZ => (integrable_const 1).add hZ
  have iX : Integrable X μ :=
    (hmaj hXi).mono' hXa.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact abs_le_one_add_abs_rpow (by linarith) (X ω))
  have iY : Integrable Y μ :=
    (hmaj hYi).mono' hYa.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact abs_le_one_add_abs_rpow (by linarith) (Y ω))
  have iA : Integrable A μ :=
    (integrable_const τ).mono' hAa.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hAb ω)
  have iC : Integrable C μ :=
    (integrable_const τ).mono' hCa.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hCb ω)
  have iB : Integrable B μ := iX.sub iA
  have iD : Integrable D μ := iY.sub iC
  have iB2 : Integrable (fun ω => B ω ^ 2) μ :=
    (hmaj hXi).mono' (hBa.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : B ω ^ 2 ≤ X ω ^ 2 := by
          nlinarith [hBb ω, abs_nonneg (B ω), sq_abs (B ω), sq_abs (X ω)]
        exact h1.trans (sq_le_one_add_abs_rpow hp.le (X ω)))
  have iD2 : Integrable (fun ω => D ω ^ 2) μ :=
    (hmaj hYi).mono' (hDa.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : D ω ^ 2 ≤ Y ω ^ 2 := by
          nlinarith [hDb ω, abs_nonneg (D ω), sq_abs (D ω), sq_abs (Y ω)]
        exact h1.trans (sq_le_one_add_abs_rpow hp.le (Y ω)))
  have iAC : Integrable (fun ω => A ω * C ω) μ :=
    iC.bdd_mul hAa.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hAb ω)
  have iAD : Integrable (fun ω => A ω * D ω) μ :=
    iD.bdd_mul hAa.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hAb ω)
  have iBC : Integrable (fun ω => B ω * C ω) μ := by
    have := iB.bdd_mul hCa.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hCb ω)
    simpa [mul_comm] using this
  have iBD : Integrable (fun ω => B ω * D ω) μ :=
    ((iB2.add iD2).div_const 2).mono' (hBa.mul hDa).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        simp only [Pi.add_apply]
        nlinarith [sq_nonneg (|B ω| - |D ω|), sq_abs (B ω), sq_abs (D ω),
          abs_nonneg (B ω), abs_nonneg (D ω)])
  -- tail moment bounds (Markov in multiplied form)
  have tail1 : ∀ {Z : Ω → ℝ}, Measurable Z →
      Integrable (fun ω => |Z ω| ^ p) μ → (∫ ω, |Z ω| ^ p ∂μ ≤ Mp) →
      ∫ ω, |Z ω - clamp τ (Z ω)| ∂μ ≤ Mp * τ ^ (1 - p) := by
    intro Z hZa hZi hZm
    have hZta : Measurable fun ω => Z ω - clamp τ (Z ω) :=
      hZa.sub ((continuous_clamp τ).measurable.comp hZa)
    have iZt : Integrable (fun ω => |Z ω - clamp τ (Z ω)|) μ := by
      refine (hmaj hZi).mono' hZta.abs.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub_clamp_le hτ.le (Z ω)).trans
        (abs_le_one_add_abs_rpow (by linarith) (Z ω))
    have hpt : ∀ ω, |Z ω - clamp τ (Z ω)| * τ ^ (p - 1) ≤ |Z ω| ^ p := by
      intro ω
      have := abs_sub_clamp_pow_mul_rpow_le hτ
        (by linarith : (0:ℝ) ≤ p - 1) (k := 1) one_ne_zero
        (by push_cast; ring) (Z ω)
      simpa using this
    have hint : (∫ ω, |Z ω - clamp τ (Z ω)| ∂μ) * τ ^ (p - 1) ≤ Mp := by
      rw [← integral_mul_const]
      exact (integral_mono (iZt.mul_const _) hZi hpt).trans hZm
    have hτp : (0:ℝ) < τ ^ (p - 1) := Real.rpow_pos_of_pos hτ _
    rw [show (1 - p : ℝ) = -(p - 1) by ring, Real.rpow_neg hτ.le,
      ← div_eq_mul_inv, le_div_iff₀ hτp]
    exact hint
  have tail2 : ∀ {Z : Ω → ℝ}, Measurable Z →
      Integrable (fun ω => |Z ω| ^ p) μ → (∫ ω, |Z ω| ^ p ∂μ ≤ Mp) →
      ∫ ω, (Z ω - clamp τ (Z ω)) ^ 2 ∂μ ≤ Mp * τ ^ (2 - p) := by
    intro Z hZa hZi hZm
    have hZta : Measurable fun ω => Z ω - clamp τ (Z ω) :=
      hZa.sub ((continuous_clamp τ).measurable.comp hZa)
    have iZt : Integrable (fun ω => (Z ω - clamp τ (Z ω)) ^ 2) μ := by
      refine (hmaj hZi).mono' (hZta.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : (Z ω - clamp τ (Z ω)) ^ 2 ≤ Z ω ^ 2 := by
        nlinarith [abs_sub_clamp_le hτ.le (Z ω),
          abs_nonneg (Z ω - clamp τ (Z ω)),
          sq_abs (Z ω - clamp τ (Z ω)), sq_abs (Z ω)]
      exact h1.trans (sq_le_one_add_abs_rpow hp.le (Z ω))
    have hpt : ∀ ω, (Z ω - clamp τ (Z ω)) ^ 2 * τ ^ (p - 2) ≤ |Z ω| ^ p := by
      intro ω
      have := abs_sub_clamp_pow_mul_rpow_le hτ
        (by linarith : (0:ℝ) ≤ p - 2) (k := 2) two_ne_zero
        (by push_cast; ring) (Z ω)
      simpa [sq_abs] using this
    have hint : (∫ ω, (Z ω - clamp τ (Z ω)) ^ 2 ∂μ) * τ ^ (p - 2) ≤ Mp := by
      rw [← integral_mul_const]
      exact (integral_mono (iZt.mul_const _) hZi hpt).trans hZm
    have hτp : (0:ℝ) < τ ^ (p - 2) := Real.rpow_pos_of_pos hτ _
    rw [show (2 - p : ℝ) = -(p - 2) by ring, Real.rpow_neg hτ.le,
      ← div_eq_mul_inv, le_div_iff₀ hτp]
    exact hint
  have hB1 : ∫ ω, |B ω| ∂μ ≤ Mp * τ ^ (1 - p) := tail1 hXa hXi hXm
  have hD1 : ∫ ω, |D ω| ∂μ ≤ Mp * τ ^ (1 - p) := tail1 hYa hYi hYm
  have hB2 : ∫ ω, B ω ^ 2 ∂μ ≤ Mp * τ ^ (2 - p) := tail2 hXa hXi hXm
  have hD2 : ∫ ω, D ω ^ 2 ∂μ ≤ Mp * τ ^ (2 - p) := tail2 hYa hYi hYm
  have hB1nn : (0:ℝ) ≤ ∫ ω, |B ω| ∂μ := integral_nonneg fun ω => abs_nonneg _
  -- decomposition of the covariance
  have hIX : ∫ ω, X ω ∂μ = (∫ ω, A ω ∂μ) + ∫ ω, B ω ∂μ := by
    rw [← integral_add iA iB]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
      simp [hB_def])
  have hIY : ∫ ω, Y ω ∂μ = (∫ ω, C ω ∂μ) + ∫ ω, D ω ∂μ := by
    rw [← integral_add iC iD]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by
      simp [hD_def])
  have iACAD : Integrable (fun ω => A ω * C ω + A ω * D ω) μ := iAC.add iAD
  have iACADBC : Integrable
      (fun ω => A ω * C ω + A ω * D ω + B ω * C ω) μ := iACAD.add iBC
  have hIXY : ∫ ω, X ω * Y ω ∂μ
      = (∫ ω, A ω * C ω ∂μ) + (∫ ω, A ω * D ω ∂μ)
        + (∫ ω, B ω * C ω ∂μ) + ∫ ω, B ω * D ω ∂μ := by
    have h0 : ∫ ω, X ω * Y ω ∂μ
        = ∫ ω, (A ω * C ω + A ω * D ω + B ω * C ω + B ω * D ω) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω => by
        simp only [hB_def, hD_def]; ring)
    rw [h0, integral_add iACADBC iBD, integral_add iACAD iBC,
      integral_add iAC iAD]
  have hdecomp :
      (∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)
      = ((∫ ω, A ω * C ω ∂μ) - (∫ ω, A ω ∂μ) * (∫ ω, C ω ∂μ))
        + (((∫ ω, A ω * D ω ∂μ) - (∫ ω, A ω ∂μ) * (∫ ω, D ω ∂μ))
        + (((∫ ω, B ω * C ω ∂μ) - (∫ ω, B ω ∂μ) * (∫ ω, C ω ∂μ))
        + ((∫ ω, B ω * D ω ∂μ) - (∫ ω, B ω ∂μ) * (∫ ω, D ω ∂μ)))) := by
    rw [hIXY, hIX, hIY]; ring
  -- bounded first-moment facts
  have habsA : |∫ ω, A ω ∂μ| ≤ τ := by
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ ω, |A ω| ∂μ ≤ ∫ _, τ ∂μ :=
          integral_mono iA.abs (integrable_const τ) fun ω => hAb ω
      _ = τ := by simp
  have habsC : |∫ ω, C ω ∂μ| ≤ τ := by
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ ω, |C ω| ∂μ ≤ ∫ _, τ ∂μ :=
          integral_mono iC.abs (integrable_const τ) fun ω => hCb ω
      _ = τ := by simp
  -- block 2 : bounded × tail
  have hblock2 :
      |(∫ ω, A ω * D ω ∂μ) - (∫ ω, A ω ∂μ) * (∫ ω, D ω ∂μ)|
        ≤ 2 * τ * (Mp * τ ^ (1 - p)) := by
    have h1 : |∫ ω, A ω * D ω ∂μ| ≤ τ * ∫ ω, |D ω| ∂μ := by
      refine abs_integral_le_integral_abs.trans ?_
      rw [← integral_const_mul]
      refine integral_mono iAD.abs (iD.abs.const_mul τ) fun ω => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hAb ω) (abs_nonneg _)
    have h2 : |(∫ ω, A ω ∂μ) * ∫ ω, D ω ∂μ| ≤ τ * ∫ ω, |D ω| ∂μ := by
      rw [abs_mul]
      exact mul_le_mul habsA abs_integral_le_integral_abs
        (abs_nonneg _) hτ.le
    calc |(∫ ω, A ω * D ω ∂μ) - (∫ ω, A ω ∂μ) * (∫ ω, D ω ∂μ)|
        ≤ |∫ ω, A ω * D ω ∂μ| + |(∫ ω, A ω ∂μ) * ∫ ω, D ω ∂μ| :=
          abs_sub_le_abs_add_abs _ _
      _ ≤ τ * (∫ ω, |D ω| ∂μ) + τ * ∫ ω, |D ω| ∂μ := add_le_add h1 h2
      _ = 2 * τ * ∫ ω, |D ω| ∂μ := by ring
      _ ≤ 2 * τ * (Mp * τ ^ (1 - p)) :=
          mul_le_mul_of_nonneg_left hD1 (by linarith)
  -- block 3 : tail × bounded (symmetric)
  have hblock3 :
      |(∫ ω, B ω * C ω ∂μ) - (∫ ω, B ω ∂μ) * (∫ ω, C ω ∂μ)|
        ≤ 2 * τ * (Mp * τ ^ (1 - p)) := by
    have h1 : |∫ ω, B ω * C ω ∂μ| ≤ τ * ∫ ω, |B ω| ∂μ := by
      refine abs_integral_le_integral_abs.trans ?_
      rw [← integral_const_mul]
      refine integral_mono iBC.abs (iB.abs.const_mul τ) fun ω => ?_
      rw [abs_mul, mul_comm (|B ω|) (|C ω|)]
      exact mul_le_mul_of_nonneg_right (hCb ω) (abs_nonneg _)
    have h2 : |(∫ ω, B ω ∂μ) * ∫ ω, C ω ∂μ| ≤ τ * ∫ ω, |B ω| ∂μ := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul habsC abs_integral_le_integral_abs
        (abs_nonneg _) hτ.le
    calc |(∫ ω, B ω * C ω ∂μ) - (∫ ω, B ω ∂μ) * (∫ ω, C ω ∂μ)|
        ≤ |∫ ω, B ω * C ω ∂μ| + |(∫ ω, B ω ∂μ) * ∫ ω, C ω ∂μ| :=
          abs_sub_le_abs_add_abs _ _
      _ ≤ τ * (∫ ω, |B ω| ∂μ) + τ * ∫ ω, |B ω| ∂μ := add_le_add h1 h2
      _ = 2 * τ * ∫ ω, |B ω| ∂μ := by ring
      _ ≤ 2 * τ * (Mp * τ ^ (1 - p)) :=
          mul_le_mul_of_nonneg_left hB1 (by linarith)
  -- block 4 : tail × tail
  have hblock4 :
      |(∫ ω, B ω * D ω ∂μ) - (∫ ω, B ω ∂μ) * (∫ ω, D ω ∂μ)|
        ≤ Mp * τ ^ (2 - p) + (Mp * τ ^ (1 - p)) ^ 2 := by
    have h1 : |∫ ω, B ω * D ω ∂μ|
        ≤ ((∫ ω, B ω ^ 2 ∂μ) + ∫ ω, D ω ^ 2 ∂μ) / 2 := by
      refine abs_integral_le_integral_abs.trans ?_
      rw [← integral_add iB2 iD2, ← integral_div]
      refine integral_mono iBD.abs ((iB2.add iD2).div_const 2) fun ω => ?_
      rw [abs_mul]
      nlinarith [sq_nonneg (|B ω| - |D ω|), sq_abs (B ω), sq_abs (D ω),
        abs_nonneg (B ω), abs_nonneg (D ω)]
    have h2 : |(∫ ω, B ω ∂μ) * ∫ ω, D ω ∂μ| ≤ (Mp * τ ^ (1 - p)) ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (abs_integral_le_integral_abs.trans hB1)
        (abs_integral_le_integral_abs.trans hD1) (abs_nonneg _)
        (le_trans hB1nn hB1)
    calc |(∫ ω, B ω * D ω ∂μ) - (∫ ω, B ω ∂μ) * (∫ ω, D ω ∂μ)|
        ≤ |∫ ω, B ω * D ω ∂μ| + |(∫ ω, B ω ∂μ) * ∫ ω, D ω ∂μ| :=
          abs_sub_le_abs_add_abs _ _
      _ ≤ ((∫ ω, B ω ^ 2 ∂μ) + ∫ ω, D ω ^ 2 ∂μ) / 2
            + (Mp * τ ^ (1 - p)) ^ 2 := add_le_add h1 h2
      _ ≤ (Mp * τ ^ (2 - p) + Mp * τ ^ (2 - p)) / 2
            + (Mp * τ ^ (1 - p)) ^ 2 := by linarith [hB2, hD2]
      _ = Mp * τ ^ (2 - p) + (Mp * τ ^ (1 - p)) ^ 2 := by ring
  -- rpow arithmetic to normalize the bounds
  have hτ1 : τ * τ ^ (1 - p) = τ ^ (2 - p) := by
    rw [show (2 - p : ℝ) = 1 + (1 - p) by ring, Real.rpow_add hτ, Real.rpow_one]
  have hτ2 : (τ ^ (1 - p)) ^ 2 = τ ^ (2 - 2 * p) := by
    rw [show (2 - 2 * p : ℝ) = (1 - p) + (1 - p) by ring, Real.rpow_add hτ, sq]
  -- assembly
  calc |(∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)|
      ≤ |(∫ ω, A ω * C ω ∂μ) - (∫ ω, A ω ∂μ) * (∫ ω, C ω ∂μ)|
        + (|(∫ ω, A ω * D ω ∂μ) - (∫ ω, A ω ∂μ) * (∫ ω, D ω ∂μ)|
        + (|(∫ ω, B ω * C ω ∂μ) - (∫ ω, B ω ∂μ) * (∫ ω, C ω ∂μ)|
        + |(∫ ω, B ω * D ω ∂μ) - (∫ ω, B ω ∂μ) * (∫ ω, D ω ∂μ)|)) := by
        rw [hdecomp]
        exact (abs_add_le _ _).trans (add_le_add le_rfl
          ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))))
    _ ≤ 4 * τ ^ 2 * α
        + (2 * τ * (Mp * τ ^ (1 - p))
        + (2 * τ * (Mp * τ ^ (1 - p))
        + (Mp * τ ^ (2 - p) + (Mp * τ ^ (1 - p)) ^ 2))) :=
        add_le_add hAC (add_le_add hblock2 (add_le_add hblock3 hblock4))
    _ = 4 * τ ^ 2 * α
        + 4 * Mp * (τ * τ ^ (1 - p)) + Mp * τ ^ (2 - p)
        + Mp ^ 2 * (τ ^ (1 - p)) ^ 2 := by ring
    _ = 4 * τ ^ 2 * α + 5 * Mp * τ ^ (2 - p) + Mp ^ 2 * τ ^ (2 - 2 * p) := by
        rw [hτ1, hτ2]; ring

/-! ## The τ-optimization (pure real analysis) -/

/-- **Davydov optimization step** (no measure theory).  *If
`c ≤ 4τ²α + 5·M^p·τ^{2−p} + (M^p)²·τ^{2−2p}` for every `τ > 0`, with `p > 2`,
`M > 0`, `0 ≤ α ≤ 1`, then* `c ≤ 10·M²·α^{1−2/p}` *(optimal choice
`τ = M·α^{−1/p}`; the case `α = 0` follows by `τ → ∞`).* -/
theorem davydov_optimize {c p M α : ℝ} (hp : 2 < p) (hM : 0 < M)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hmaster : ∀ τ : ℝ, 0 < τ →
      c ≤ 4 * τ ^ 2 * α + 5 * M ^ p * τ ^ (2 - p)
        + (M ^ p) ^ 2 * τ ^ (2 - 2 * p)) :
    c ≤ 10 * M ^ 2 * α ^ (1 - 2 / p) := by
  have hp0 : (0:ℝ) < p := by linarith
  rcases hα0.eq_or_lt with hα | hα
  · -- α = 0 : the master bound forces c ≤ 0 as τ → ∞
    have hexp : (0:ℝ) < 1 - 2 / p := by
      rw [sub_pos, div_lt_one hp0]; linarith
    rw [← hα, Real.zero_rpow (by linarith : (1 - 2 / p : ℝ) ≠ 0), mul_zero]
    have htend : Tendsto
        (fun τ : ℝ => 5 * M ^ p * τ ^ (2 - p) + (M ^ p) ^ 2 * τ ^ (2 - 2 * p))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun τ : ℝ => τ ^ (2 - p)) atTop (𝓝 0) := by
        have h := tendsto_rpow_neg_atTop (by linarith : (0:ℝ) < p - 2)
        refine h.congr' ?_
        filter_upwards with τ
        rw [show -(p - 2) = 2 - p by ring]
      have h2 : Tendsto (fun τ : ℝ => τ ^ (2 - 2 * p)) atTop (𝓝 0) := by
        have h := tendsto_rpow_neg_atTop (by linarith : (0:ℝ) < 2 * p - 2)
        refine h.congr' ?_
        filter_upwards with τ
        rw [show -(2 * p - 2) = 2 - 2 * p by ring]
      have := (h1.const_mul (5 * M ^ p)).add (h2.const_mul ((M ^ p) ^ 2))
      simpa using this
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with τ hτ
    have := hmaster τ hτ
    rw [← hα] at this
    linarith [this]
  · -- α > 0 : optimize τ = M · α^{−1/p}
    set τ := M * α ^ (-(1 / p)) with hτ_def
    have hτ : 0 < τ := mul_pos hM (Real.rpow_pos_of_pos hα _)
    have master := hmaster τ hτ
    -- term 1 : 4τ²α = 4M²α^{1−2/p}
    have hβ2 : (α ^ (-(1 / p))) ^ 2 = α ^ (-(2 / p)) := by
      rw [← Real.rpow_natCast (α ^ (-(1 / p))) 2, ← Real.rpow_mul hα0]
      congr 1
      push_cast
      ring
    have hT1 : 4 * τ ^ 2 * α = 4 * M ^ 2 * α ^ (1 - 2 / p) := by
      rw [hτ_def, mul_pow, hβ2,
        show α ^ (1 - 2 / p) = α ^ (-(2 / p)) * α from by
          rw [show (1 - 2 / p : ℝ) = -(2 / p) + 1 by ring,
            Real.rpow_add hα, Real.rpow_one]]
      ring
    -- τ powers factor through M and α
    have hτ_pow : ∀ e : ℝ, τ ^ e = M ^ e * α ^ (-(1 / p) * e) := by
      intro e
      rw [hτ_def, Real.mul_rpow hM.le (Real.rpow_nonneg hα0 _),
        ← Real.rpow_mul hα0]
    -- term 2 : 5·M^p·τ^{2−p} = 5M²α^{1−2/p}
    have hT2 : 5 * M ^ p * τ ^ (2 - p) = 5 * M ^ 2 * α ^ (1 - 2 / p) := by
      have hMM : M ^ p * M ^ (2 - p) = M ^ 2 := by
        rw [← Real.rpow_add hM,
          show (p + (2 - p) : ℝ) = ((2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      rw [hτ_pow (2 - p),
        show (-(1 / p) * (2 - p) : ℝ) = 1 - 2 / p from by
          field_simp
          ring,
        show (5 * M ^ p * (M ^ (2 - p) * α ^ (1 - 2 / p)) : ℝ)
          = 5 * (M ^ p * M ^ (2 - p)) * α ^ (1 - 2 / p) from by ring,
        hMM]
    -- term 3 : (M^p)²·τ^{2−2p} = M²α^{2−2/p} ≤ M²α^{1−2/p}
    have hT3 : (M ^ p) ^ 2 * τ ^ (2 - 2 * p) = M ^ 2 * α ^ (2 - 2 / p) := by
      have hMp2 : (M ^ p) ^ 2 = M ^ (p * 2) := by
        rw [← Real.rpow_natCast (M ^ p) 2, ← Real.rpow_mul hM.le]
        norm_num
      have hMM : M ^ (p * 2) * M ^ (2 - 2 * p) = M ^ 2 := by
        rw [← Real.rpow_add hM,
          show (p * 2 + (2 - 2 * p) : ℝ) = ((2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      rw [hMp2, hτ_pow (2 - 2 * p),
        show (-(1 / p) * (2 - 2 * p) : ℝ) = 2 - 2 / p from by
          field_simp; ring,
        show (M ^ (p * 2) * (M ^ (2 - 2 * p) * α ^ (2 - 2 / p)) : ℝ)
          = (M ^ (p * 2) * M ^ (2 - 2 * p)) * α ^ (2 - 2 / p) from by ring,
        hMM]
    have hT3le : M ^ 2 * α ^ (2 - 2 / p) ≤ M ^ 2 * α ^ (1 - 2 / p) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_ge hα hα1 (by linarith)
    calc c ≤ 4 * τ ^ 2 * α + 5 * M ^ p * τ ^ (2 - p)
          + (M ^ p) ^ 2 * τ ^ (2 - 2 * p) := master
      _ = 4 * M ^ 2 * α ^ (1 - 2 / p) + 5 * M ^ 2 * α ^ (1 - 2 / p)
          + M ^ 2 * α ^ (2 - 2 / p) := by rw [hT1, hT2, hT3]
      _ ≤ 4 * M ^ 2 * α ^ (1 - 2 / p) + 5 * M ^ 2 * α ^ (1 - 2 / p)
          + M ^ 2 * α ^ (1 - 2 / p) := by linarith [hT3le]
      _ = 10 * M ^ 2 * α ^ (1 - 2 / p) := by ring

/-! ## The mixing wrappers -/

/-- **Master truncated Davydov bound** (mixing form).  Thin `@`-pinned wrapper
around `abs_cov_le_truncation_core`, discharging the bounded block via M2a
(`abs_cov_le_four_mul_alphaMixCoef`) applied to the clamped pair. -/
theorem abs_cov_le_truncation_of_moment
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {mM mN : MeasurableSpace Ω} (hmM : mM ≤ m0) (hmN : mN ≤ m0)
    {X Y : Ω → ℝ}
    (hX : @Measurable Ω ℝ mM _ X) (hY : @Measurable Ω ℝ mN _ Y)
    {p Mp τ : ℝ} (hp : 2 < p) (hMp : 0 ≤ Mp) (hτ : 0 < τ)
    (hXi : Integrable (fun ω => |X ω| ^ p) μ)
    (hYi : Integrable (fun ω => |Y ω| ^ p) μ)
    (hXm : ∫ ω, |X ω| ^ p ∂μ ≤ Mp) (hYm : ∫ ω, |Y ω| ^ p ∂μ ≤ Mp) :
    |(∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)|
      ≤ 4 * τ ^ 2 * @alphaMixCoef Ω m0 μ mM mN
        + 5 * Mp * τ ^ (2 - p) + Mp ^ 2 * τ ^ (2 - 2 * p) := by
  have hXa : @Measurable Ω ℝ m0 _ X :=
    @Measurable.mono Ω ℝ mM m0 _ _ X hX hmM le_rfl
  have hYa : @Measurable Ω ℝ m0 _ Y :=
    @Measurable.mono Ω ℝ mN m0 _ _ Y hY hmN le_rfl
  refine abs_cov_le_truncation_core (m0 := m0) hXa hYa hp hMp hτ hXi hYi hXm hYm ?_
  have hAmM : @Measurable Ω ℝ mM _ (fun ω => clamp τ (X ω)) :=
    Measurable.comp (g := clamp τ) (f := X)
      (continuous_clamp τ).measurable hX
  have hCmN : @Measurable Ω ℝ mN _ (fun ω => clamp τ (Y ω)) :=
    Measurable.comp (g := clamp τ) (f := Y)
      (continuous_clamp τ).measurable hY
  have h := abs_cov_le_four_mul_alphaMixCoef (m0 := m0) (μ := μ) hmM hmN hAmM hCmN
    (fun ω => abs_clamp_le hτ.le (X ω)) (fun ω => abs_clamp_le hτ.le (Y ω))
    hτ.le hτ.le
  calc |(∫ ω, clamp τ (X ω) * clamp τ (Y ω) ∂μ)
      - (∫ ω, clamp τ (X ω) ∂μ) * ∫ ω, clamp τ (Y ω) ∂μ|
      ≤ 4 * τ * τ * @alphaMixCoef Ω m0 μ mM mN := h
    _ = 4 * τ ^ 2 * @alphaMixCoef Ω m0 μ mM mN := by ring

/-- **Davydov's inequality, moment form** (Davydov 1968; Doukhan 1994 §1.2.2;
the moment shadow of Rio 2017 Thm 1.1).  *For `σ(mM)`- and `σ(mN)`-measurable
`X, Y` on a probability space with `∫|X|^p, ∫|Y|^p ≤ M^p` (`p > 2`, `M > 0`),*

  `|Cov(X, Y)| ≤ 10 · M² · α(mM, mN)^{1 − 2/p}`.

With `p = 2 + δ` the exponent is `δ/(2+δ)` — the Künsch (1989) condition-(H)
envelope: for `(2+δ)`-moment-bounded functionals of a mixing field the
`StationaryAlphaMixing.summable_Γ` residue now follows from
`Summable (α^{δ/(2+δ)})` with `Γ(d) = 10·M²·α(d)^{δ/(2+δ)}`.  No positivity
side condition on the mixing coefficient is needed (`α = 0` is handled by
`τ → ∞` inside `davydov_optimize`). -/
theorem abs_cov_le_davydov
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {mM mN : MeasurableSpace Ω} (hmM : mM ≤ m0) (hmN : mN ≤ m0)
    {X Y : Ω → ℝ}
    (hX : @Measurable Ω ℝ mM _ X) (hY : @Measurable Ω ℝ mN _ Y)
    {p M : ℝ} (hp : 2 < p) (hM : 0 < M)
    (hXi : Integrable (fun ω => |X ω| ^ p) μ)
    (hYi : Integrable (fun ω => |Y ω| ^ p) μ)
    (hXm : ∫ ω, |X ω| ^ p ∂μ ≤ M ^ p) (hYm : ∫ ω, |Y ω| ^ p ∂μ ≤ M ^ p) :
    |(∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, Y ω ∂μ)|
      ≤ 10 * M ^ 2 * (@alphaMixCoef Ω m0 μ mM mN) ^ (1 - 2 / p) := by
  have hMp0 : (0:ℝ) ≤ M ^ p := Real.rpow_nonneg hM.le p
  refine davydov_optimize hp hM (@alphaMixCoef_nonneg Ω m0 μ _ mM mN)
    ((@alphaMixCoef_le_quarter Ω m0 μ _ mM mN hmN).trans (by norm_num)) ?_
  intro τ hτ
  exact abs_cov_le_truncation_of_moment (m0 := m0) hmM hmN hX hY hp hMp0 hτ
    hXi hYi hXm hYm

end SteinGate
