/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# TB-L1: Localised blocking bound for bounded lattice fields (Stein blocking, L²-localisation)

**Main result.** *For a bounded, centred field `X` on `ℤ²` and a finite window `F` with
`σ² = E(Σ_F X_a)² > 0`, the Stein defect of `S̄ = Σ_F X_a / σ` satisfies
`‖ε_{S̄}(s)‖ ≤ M + b₁|s| + (b₂/2)s²` with explicit `M, b₁, b₂` in which the dependence
enters only through a pairwise covariance bound `γ`, a singleton-versus-far-field coefficient
`ε₁`, and a far-pair coefficient `ψ` (block-versus-block, or two-site).* A central limit theorem
for arrays follows from five elementary rate conditions.

This is Bolthausen's (1982) blocking decomposition for bounded variables, written out with
explicit constants. The local second moments are controlled in `L²` through pairwise
covariances (Bolthausen's own estimates of his terms `A₁`, `A₂` do the same), which replaces the
sup-norm control of block sums used in `LatticeCLT.lean`: the admissible block radius is
`o(|F|^{1/4})` instead of `o(|F|^{1/8})` when `σ² ≳ |F|`. The thresholds are the classical
ones; nothing here is a new qualitative CLT.

**Roadmap** (numbering of the Track B note).
- ✔ `rowsum_le`, `rowK` — Lemma 3.2, row sums `Σ_b |E X_a X_b| ≤ K = C² + 8·tailT γ 0`.
- ✔ `abs_one_sub_integral_V_le_loc` — Lemma 3.2, bias `|1 − E V| ≤ 8|F|·tailT γ m / σ²`.
- ✔ `integral_nearSum_sq_le`, `sum_integral_YT_sq_le_loc` — Lemma 3.3, `E T_a² ≤ (2m+1)²K/σ²`.
- ✔ `abs_var_V_le_loc_of_far` — Lemma 3.4, core: `Var V` from an abstract far-pair covariance
  bound; `abs_var_V_le_loc` derives it from block-versus-block mixing.
- ✔ `abs_cov_W_le_pair`, `abs_var_V_le_pair` — Lemma 3.5, the same bound from the mixing of
  two-site sets `{a,b}`, `{a',b'}` (Bolthausen's expansion into products of two sites).
- ✔ `steinDefect_localised_le_of_var` (core) and the wrappers `steinDefect_localised_le`,
  `steinDefect_localised_le_pair` — Theorem 3.1, with `locM`, `locB1`, `locB2`.
- ✔ `tendsto_gaussian_of_lattice_localised_of_var` (core) and the wrappers
  `tendsto_gaussian_of_lattice_localised`, `tendsto_gaussian_of_lattice_localised_pair` —
  Corollary 3.6, CLT for arrays.
- ⏳ Corollary 3.7 (uniform polynomial / exponential block radii, thresholds `θ > 2`): real
  analysis only, proved by hand in the note, not formalised.
- ✗ Unbounded variables, `ℤ^d` version of the localisation (`m^{2d}/|F| → 0`).

**Coefficient dictionary** (note → Lean): `γ k = 4C²·a_{1,1}(k)`, `ε₁ = a_{1,∞}(m+1)`,
`ψ k = a_{q,q}(k)` (block version) or `a_{2,2}(k)` (pair version), `q = (2m+1)²`;
`tailT γ m = 4C²·τ₁(m)`, `tailT ψ m = τ_q(m)` resp. `τ_{2,2}(m)`.

**Reference.** E. Bolthausen, *On the central limit theorem for stationary mixing random
fields*, Ann. Probab. **10**(4) (1982), 1047–1050, doi:10.1214/aop/1176993726 (Lemma 2 and the
proof for bounded variables on p. 1048–1049).
-/
import Mathlib
import SteinGate.Lattice.LatticeCLT

open MeasureTheory ProbabilityTheory Filter Topology

namespace SteinGate

section Localised

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : (ℤ × ℤ) → Ω → ℝ} {C : ℝ}

lemma one_le_distInf_of_ne {a b : ℤ × ℤ} (h : a ≠ b) : 1 ≤ distInf a b := by
  unfold distInf
  by_contra hlt
  push Not at hlt
  have h1 : (a.1 - b.1).natAbs < 1 := lt_of_le_of_lt (le_max_left _ _) hlt
  have h2 : (a.2 - b.2).natAbs < 1 := lt_of_le_of_lt (le_max_right _ _) hlt
  apply h
  ext <;> omega

lemma distInf_self (a : ℤ × ℤ) : distInf a a = 0 := by
  unfold distInf; simp

/-- The row-sum constant `K = C² + 8·tailT γ 0`. -/
noncomputable def rowK (γ : ℕ → ℝ) (C : ℝ) : ℝ := C ^ 2 + 8 * tailT γ 0

lemma rowK_nonneg {γ : ℕ → ℝ} (hγ0 : ∀ k, 0 ≤ γ k) : 0 ≤ rowK γ C := by
  unfold rowK
  have := tailT_nonneg hγ0 0
  positivity

/-- **Lemma 3.2 (row sums).** Under a pairwise covariance bound `γ`, every row of the covariance
matrix restricted to a finite set has absolute sum at most `K = C² + 8·tailT γ 0`. -/
lemma rowsum_le (hC0 : 0 ≤ C) (hXb : ∀ a ω, |X a ω| ≤ C)
    {γ : ℕ → ℝ} (hγ0 : ∀ k, 0 ≤ γ k)
    (hγsum : Summable (fun k : ℕ => (k : ℝ) * γ k))
    (hcov1 : ∀ a b, a ≠ b → |∫ ω, X a ω * X b ω ∂μ| ≤ γ (distInf a b))
    (F : Finset (ℤ × ℤ)) (a : ℤ × ℤ) :
    ∑ b ∈ F, |∫ ω, X a ω * X b ω ∂μ| ≤ rowK γ C := by
  have hdiag : |∫ ω, X a ω * X a ω ∂μ| ≤ C ^ 2 := by
    calc |∫ ω, X a ω * X a ω ∂μ| ≤ ∫ ω, |X a ω * X a ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, C ^ 2 ∂μ := by
          apply integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun ω => abs_nonneg _) (integrable_const _)
          refine Filter.Eventually.of_forall fun ω => ?_
          show |X a ω * X a ω| ≤ C ^ 2
          rw [abs_mul, sq]
          exact mul_le_mul (hXb a ω) (hXb a ω) (abs_nonneg _) hC0
      _ = C ^ 2 := by simp
  have hpt : ∀ b ∈ F, |∫ ω, X a ω * X b ω ∂μ|
      ≤ (if b = a then C ^ 2 else 0)
        + (if 1 ≤ distInf a b then γ (distInf a b) else 0) := by
    intro b _
    by_cases hb : b = a
    · subst hb
      have h0 : 0 ≤ (if 1 ≤ distInf b b then γ (distInf b b) else 0) := by
        split_ifs
        · exact hγ0 _
        · exact le_rfl
      simp only [↓reduceIte]
      linarith [hdiag]
    · have h1 : 1 ≤ distInf a b := one_le_distInf_of_ne (Ne.symm hb)
      simp only [hb, h1, ↓reduceIte, zero_add]
      exact hcov1 a b (Ne.symm hb)
  calc ∑ b ∈ F, |∫ ω, X a ω * X b ω ∂μ|
      ≤ ∑ b ∈ F, ((if b = a then C ^ 2 else 0)
          + (if 1 ≤ distInf a b then γ (distInf a b) else 0)) := Finset.sum_le_sum hpt
    _ = (∑ b ∈ F, if b = a then C ^ 2 else 0)
        + ∑ b ∈ F, (if 1 ≤ distInf a b then γ (distInf a b) else 0) :=
        Finset.sum_add_distrib
    _ ≤ C ^ 2 + 8 * tailT γ 0 := by
        apply add_le_add
        · rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact sq_nonneg C
        · rw [← Finset.sum_filter]
          have := sum_dist_far_le F a 0 γ hγ0 hγsum
          simpa [tailT] using this

omit m0 in
lemma abs_div_le_of_bound {σv : ℝ} (hσ : 0 < σv) (hXb : ∀ a ω, |X a ω| ≤ C) (a : ℤ × ℤ) (ω : Ω) :
    |X a ω / σv| ≤ C / σv := by
  rw [abs_div, abs_of_pos hσ]
  exact (div_le_div_iff_of_pos_right hσ).mpr (hXb a ω)

omit m0 in
lemma nearSet_subset (F : Finset (ℤ × ℤ)) (mrad : ℕ) (a : ℤ × ℤ) : nearSet F mrad a ⊆ F := by
  unfold nearSet; exact Finset.filter_subset _ _

/-- **Lemma 3.3 (L²-localisation).** `E T_a² ≤ (2m+1)² K / σ²`. -/
lemma integral_nearSum_sq_le (hC0 : 0 ≤ C) (hXm : ∀ a, Measurable (X a))
    (hXb : ∀ a ω, |X a ω| ≤ C)
    {γ : ℕ → ℝ} (hγ0 : ∀ k, 0 ≤ γ k)
    (hγsum : Summable (fun k : ℕ => (k : ℝ) * γ k))
    (hcov1 : ∀ a b, a ≠ b → |∫ ω, X a ω * X b ω ∂μ| ≤ γ (distInf a b))
    (F : Finset (ℤ × ℤ)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv) (a : ℤ × ℤ) :
    ∫ ω, (∑ b ∈ nearSet F mrad a, X b ω / σv) ^ 2 ∂μ
      ≤ (2 * mrad + 1) ^ 2 * rowK γ C / σv ^ 2 := by
  have hK0 := rowK_nonneg (C := C) hγ0
  have hexp := integral_sq_sum_eq (μ := μ) (nearSet F mrad a) (fun b ω => X b ω / σv)
    (fun b => (hXm b).div_const _) (Cb := fun _ => C / σv)
    (fun b ω => abs_div_le_of_bound hσ hXb b ω)
  rw [hexp]
  have hterm : ∀ b b' : ℤ × ℤ, ∫ ω, (X b ω / σv) * (X b' ω / σv) ∂μ
      ≤ |∫ ω, X b ω * X b' ω ∂μ| / σv ^ 2 := by
    intro b b'
    have hXX : (fun ω => (X b ω / σv) * (X b' ω / σv))
        = fun ω => (X b ω * X b' ω) / σv ^ 2 := by
      funext ω; field_simp
    rw [hXX, integral_div]
    exact div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
  calc ∑ b ∈ nearSet F mrad a, ∑ b' ∈ nearSet F mrad a, ∫ ω, (X b ω / σv) * (X b' ω / σv) ∂μ
      ≤ ∑ b ∈ nearSet F mrad a, ∑ b' ∈ nearSet F mrad a,
          |∫ ω, X b ω * X b' ω ∂μ| / σv ^ 2 :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ => hterm b b'
    _ ≤ ∑ b ∈ nearSet F mrad a, ∑ b' ∈ F, |∫ ω, X b ω * X b' ω ∂μ| / σv ^ 2 :=
        Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (nearSet_subset F mrad a)
            (fun _ _ _ => by positivity)
    _ = ∑ b ∈ nearSet F mrad a, (∑ b' ∈ F, |∫ ω, X b ω * X b' ω ∂μ|) / σv ^ 2 :=
        Finset.sum_congr rfl fun b _ => (Finset.sum_div _ _ _).symm
    _ ≤ ∑ _b ∈ nearSet F mrad a, rowK γ C / σv ^ 2 :=
        Finset.sum_le_sum fun b _ =>
          div_le_div_of_nonneg_right (rowsum_le hC0 hXb hγ0 hγsum hcov1 F b) (by positivity)
    _ = (nearSet F mrad a).card * (rowK γ C / σv ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * mrad + 1) ^ 2 : ℕ) * (rowK γ C / σv ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_nearSet_le F mrad a
    _ = (2 * mrad + 1) ^ 2 * rowK γ C / σv ^ 2 := by push_cast; ring

/-- Bounded measurable functions are integrable (helper). -/
lemma integrable_of_abs_le {f : Ω → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ ω, |f ω| ≤ K) :
    Integrable f μ :=
  Integrable.mono' (integrable_const K) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hK ω)

/-- **Localised `h2`.** `Σ_a E[|Y_a| T_a²] ≤ |F|·C·K·(2m+1)²/σ³`. -/
lemma sum_integral_YT_sq_le_loc (hC0 : 0 ≤ C) (hXm : ∀ a, Measurable (X a))
    (hXb : ∀ a ω, |X a ω| ≤ C)
    {γ : ℕ → ℝ} (hγ0 : ∀ k, 0 ≤ γ k)
    (hγsum : Summable (fun k : ℕ => (k : ℝ) * γ k))
    (hcov1 : ∀ a b, a ≠ b → |∫ ω, X a ω * X b ω ∂μ| ≤ γ (distInf a b))
    (F : Finset (ℤ × ℤ)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv) :
    ∑ a ∈ F, ∫ ω, |X a ω / σv| * (∑ b ∈ nearSet F mrad a, X b ω / σv) ^ 2 ∂μ
      ≤ F.card * (C * rowK γ C * (2 * mrad + 1) ^ 2) / σv ^ 3 := by
  have hcell : ∀ a ∈ F, ∫ ω, |X a ω / σv| * (∑ b ∈ nearSet F mrad a, X b ω / σv) ^ 2 ∂μ
      ≤ C * rowK γ C * (2 * mrad + 1) ^ 2 / σv ^ 3 := by
    intro a _
    have hTm : Measurable (fun ω => ∑ b ∈ nearSet F mrad a, X b ω / σv) :=
      Finset.measurable_sum _ fun b _ => (hXm b).div_const _
    have hTsq_int : Integrable (fun ω => (∑ b ∈ nearSet F mrad a, X b ω / σv) ^ 2) μ :=
      integrable_of_abs_le (hTm.pow_const 2) (K := ((2 * mrad + 1) ^ 2 * C / σv) ^ 2) (fun ω => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_nearSum_le hXb F mrad hσ a ω) 2)
    calc ∫ ω, |X a ω / σv| * (∑ b ∈ nearSet F mrad a, X b ω / σv) ^ 2 ∂μ
        ≤ ∫ ω, (C / σv) * (∑ b ∈ nearSet F mrad a, X b ω / σv) ^ 2 ∂μ := by
          apply integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun ω => mul_nonneg (abs_nonneg _) (sq_nonneg _))
            (hTsq_int.const_mul _)
          exact Filter.Eventually.of_forall fun ω =>
            mul_le_mul_of_nonneg_right (abs_div_le_of_bound hσ hXb a ω) (sq_nonneg _)
      _ = (C / σv) * ∫ ω, (∑ b ∈ nearSet F mrad a, X b ω / σv) ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ (C / σv) * ((2 * mrad + 1) ^ 2 * rowK γ C / σv ^ 2) :=
          mul_le_mul_of_nonneg_left
            (integral_nearSum_sq_le hC0 hXm hXb hγ0 hγsum hcov1 F mrad hσ a)
            (div_nonneg hC0 hσ.le)
      _ = C * rowK γ C * (2 * mrad + 1) ^ 2 / σv ^ 3 := by field_simp
  calc ∑ a ∈ F, ∫ ω, |X a ω / σv| * (∑ b ∈ nearSet F mrad a, X b ω / σv) ^ 2 ∂μ
      ≤ ∑ _a ∈ F, C * rowK γ C * (2 * mrad + 1) ^ 2 / σv ^ 3 := Finset.sum_le_sum hcell
    _ = F.card * (C * rowK γ C * (2 * mrad + 1) ^ 2) / σv ^ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Covariance by second moments.** For bounded measurable `W, W'`,
`|Cov(W,W')| ≤ (E W² + E W'²)/2`. -/
lemma abs_cov_le_half_sq {W W' : Ω → ℝ} (hW : Measurable W) (hW' : Measurable W')
    {D : ℝ} (hb : ∀ ω, |W ω| ≤ D) (hb' : ∀ ω, |W' ω| ≤ D) :
    |(∫ ω, W ω * W' ω ∂μ) - (∫ ω, W ω ∂μ) * (∫ ω, W' ω ∂μ)|
      ≤ ((∫ ω, W ω ^ 2 ∂μ) + ∫ ω, W' ω ^ 2 ∂μ) / 2 := by
  have hm : MemLp W 2 μ := MemLp.of_bound hW.aestronglyMeasurable D
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb ω)
  have hm' : MemLp W' 2 μ := MemLp.of_bound hW'.aestronglyMeasurable D
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb' ω)
  set c := ∫ ω, W ω ∂μ with hc
  set c' := ∫ ω, W' ω ∂μ with hc'
  have hcov' : covariance W W' μ = (∫ ω, W ω * W' ω ∂μ) - c * c' := covariance_eq_sub hm hm'
  have hcabs : ∀ (f : Ω → ℝ), (∀ ω, |f ω| ≤ D) → |∫ ω, f ω ∂μ| ≤ D := by
    intro f hf
    calc |∫ ω, f ω ∂μ| ≤ ∫ ω, |f ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, D ∂μ := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun ω => abs_nonneg _) (integrable_const _)
          (Filter.Eventually.of_forall hf)
      _ = D := by simp
  have hcb := hcabs W hb
  have hc'b := hcabs W' hb'
  have hUb : ∀ ω, |W ω - c| ≤ 2 * D := fun ω => by
    calc |W ω - c| ≤ |W ω| + |c| := abs_sub _ _
      _ ≤ 2 * D := by linarith [hb ω]
  have hU'b : ∀ ω, |W' ω - c'| ≤ 2 * D := fun ω => by
    calc |W' ω - c'| ≤ |W' ω| + |c'| := abs_sub _ _
      _ ≤ 2 * D := by linarith [hb' ω]
  have hUm : Measurable (fun ω => W ω - c) := hW.sub_const c
  have hU'm : Measurable (fun ω => W' ω - c') := hW'.sub_const c'
  have hD2 : ∀ ω, 0 ≤ 2 * D := fun ω => le_trans (abs_nonneg _) (hUb ω)
  have hprod : ∀ (f g : Ω → ℝ), Measurable f → Measurable g → (∀ ω, |f ω| ≤ 2 * D) →
      (∀ ω, |g ω| ≤ 2 * D) → Integrable (fun ω => f ω * g ω) μ := by
    intro f g hf hg hfb hgb
    refine integrable_of_abs_le (hf.mul hg) (K := 2 * D * (2 * D)) (fun ω => ?_)
    rw [abs_mul]
    exact mul_le_mul (hfb ω) (hgb ω) (abs_nonneg _) (hD2 ω)
  have hpt : ∀ ω, |(W ω - c) * (W' ω - c')|
      ≤ ((W ω - c) * (W ω - c) + (W' ω - c') * (W' ω - c')) / 2 := by
    intro ω
    rw [abs_le]
    constructor <;>
      nlinarith [sq_nonneg (W ω - c + (W' ω - c')), sq_nonneg (W ω - c - (W' ω - c'))]
  have hi1 := hprod _ _ hUm hU'm hUb hU'b
  have hi2 := hprod _ _ hUm hUm hUb hUb
  have hi3 := hprod _ _ hU'm hU'm hU'b hU'b
  have hvW : ∫ ω, (W ω - c) * (W ω - c) ∂μ ≤ ∫ ω, W ω ^ 2 ∂μ := by
    have h1 : covariance W W μ = ∫ ω, (W ω - c) * (W ω - c) ∂μ := rfl
    have h2 : covariance W W μ = variance W μ := covariance_self hW.aemeasurable
    have h3 := variance_le_expectation_sq (μ := μ) hW.aestronglyMeasurable
    rw [← h1, h2]
    simpa using h3
  have hvW' : ∫ ω, (W' ω - c') * (W' ω - c') ∂μ ≤ ∫ ω, W' ω ^ 2 ∂μ := by
    have h1 : covariance W' W' μ = ∫ ω, (W' ω - c') * (W' ω - c') ∂μ := rfl
    have h2 : covariance W' W' μ = variance W' μ := covariance_self hW'.aemeasurable
    have h3 := variance_le_expectation_sq (μ := μ) hW'.aestronglyMeasurable
    rw [← h1, h2]
    simpa using h3
  have hcovint : (∫ ω, W ω * W' ω ∂μ) - c * c' = ∫ ω, (W ω - c) * (W' ω - c') ∂μ := by
    rw [← hcov']; rfl
  rw [hcovint]
  calc |∫ ω, (W ω - c) * (W' ω - c') ∂μ|
      ≤ ∫ ω, |(W ω - c) * (W' ω - c')| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ((W ω - c) * (W ω - c) + (W' ω - c') * (W' ω - c')) / 2 ∂μ :=
        integral_mono hi1.abs ((hi2.add hi3).div_const 2) hpt
    _ = ((∫ ω, (W ω - c) * (W ω - c) ∂μ) + ∫ ω, (W' ω - c') * (W' ω - c') ∂μ) / 2 := by
        rw [integral_div, integral_add hi2 hi3]
    _ ≤ ((∫ ω, W ω ^ 2 ∂μ) + ∫ ω, W' ω ^ 2 ∂μ) / 2 := by linarith

/-- Every `W_a = Y_a T_a` has second moment at most `B = C²K(2m+1)²/σ⁴`. -/
lemma integral_W_sq_le (hC0 : 0 ≤ C) (hXm : ∀ a, Measurable (X a))
    (hXb : ∀ a ω, |X a ω| ≤ C)
    {γ : ℕ → ℝ} (hγ0 : ∀ k, 0 ≤ γ k)
    (hγsum : Summable (fun k : ℕ => (k : ℝ) * γ k))
    (hcov1 : ∀ a b, a ≠ b → |∫ ω, X a ω * X b ω ∂μ| ≤ γ (distInf a b))
    (F : Finset (ℤ × ℤ)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv) (a : ℤ × ℤ) :
    ∫ ω, ((X a ω / σv) * (∑ b ∈ nearSet F mrad a, X b ω / σv)) ^ 2 ∂μ
      ≤ C ^ 2 * rowK γ C * (2 * mrad + 1) ^ 2 / σv ^ 4 := by
  have hTm : Measurable (fun ω => ∑ b ∈ nearSet F mrad a, X b ω / σv) :=
    Finset.measurable_sum _ fun b _ => (hXm b).div_const _
  have hTsq_int : Integrable (fun ω => (∑ b ∈ nearSet F mrad a, X b ω / σv) ^ 2) μ :=
    integrable_of_abs_le (hTm.pow_const 2) (K := ((2 * mrad + 1) ^ 2 * C / σv) ^ 2) (fun ω => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_nearSum_le hXb F mrad hσ a ω) 2)
  calc ∫ ω, ((X a ω / σv) * (∑ b ∈ nearSet F mrad a, X b ω / σv)) ^ 2 ∂μ
      ≤ ∫ ω, (C / σv) ^ 2 * (∑ b ∈ nearSet F mrad a, X b ω / σv) ^ 2 ∂μ := by
        apply integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun ω => sq_nonneg _) (hTsq_int.const_mul _)
        refine Filter.Eventually.of_forall fun ω => ?_
        show ((X a ω / σv) * (∑ b ∈ nearSet F mrad a, X b ω / σv)) ^ 2 ≤ _
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [← sq_abs (X a ω / σv)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_div_le_of_bound hσ hXb a ω) 2
    _ = (C / σv) ^ 2 * ∫ ω, (∑ b ∈ nearSet F mrad a, X b ω / σv) ^ 2 ∂μ :=
        integral_const_mul _ _
    _ ≤ (C / σv) ^ 2 * ((2 * mrad + 1) ^ 2 * rowK γ C / σv ^ 2) :=
        mul_le_mul_of_nonneg_left
          (integral_nearSum_sq_le hC0 hXm hXb hγ0 hγsum hcov1 F mrad hσ a) (sq_nonneg _)
    _ = C ^ 2 * rowK γ C * (2 * mrad + 1) ^ 2 / σv ^ 4 := by field_simp

/-- **Lemma 3.4, core.** The variance bound of Lemma 3.4 from an abstract far-pair covariance
bound: if `|Cov(W_a,W_b)| ≤ 4D²ψ(d(a,b) − 2m)` whenever `d(a,b) ≥ 3m+2`, then
`Var(Σ_a W_a) ≤ |F|·((6m+3)²·B + 96·D²·tailT ψ m)`, `W_a = Y_a T_a`. -/
lemma abs_var_V_le_loc_of_far (hC0 : 0 ≤ C) (hXm : ∀ a, Measurable (X a))
    (hXb : ∀ a ω, |X a ω| ≤ C)
    {γ : ℕ → ℝ} (hγ0 : ∀ k, 0 ≤ γ k)
    (hγsum : Summable (fun k : ℕ => (k : ℝ) * γ k))
    (hcov1 : ∀ a b, a ≠ b → |∫ ω, X a ω * X b ω ∂μ| ≤ γ (distInf a b))
    {ψ : ℕ → ℝ} (hψ0 : ∀ k, 0 ≤ ψ k)
    (hψsum : Summable (fun k : ℕ => (k : ℝ) * ψ k))
    (F : Finset (ℤ × ℤ)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv)
    (hfarcov : ∀ a ∈ F, ∀ b ∈ F, 3 * mrad + 1 + 1 ≤ distInf a b →
      |(∫ ω, ((X a ω / σv) * (∑ c ∈ nearSet F mrad a, X c ω / σv))
            * ((X b ω / σv) * (∑ c ∈ nearSet F mrad b, X c ω / σv)) ∂μ)
        - (∫ ω, (X a ω / σv) * (∑ c ∈ nearSet F mrad a, X c ω / σv) ∂μ)
          * (∫ ω, (X b ω / σv) * (∑ c ∈ nearSet F mrad b, X c ω / σv) ∂μ)|
        ≤ 4 * ((2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2) ^ 2 * ψ (distInf a b - 2 * mrad)) :
    |(∫ ω, (∑ a ∈ F, (X a ω / σv)
          * (∑ b ∈ nearSet F mrad a, X b ω / σv)) ^ 2 ∂μ)
      - (∫ ω, ∑ a ∈ F, (X a ω / σv)
          * (∑ b ∈ nearSet F mrad a, X b ω / σv) ∂μ) ^ 2|
      ≤ F.card * ((6 * mrad + 3) ^ 2 * (C ^ 2 * rowK γ C * (2 * mrad + 1) ^ 2 / σv ^ 4)
          + 96 * ((2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2) ^ 2 * tailT ψ mrad) := by
  set D : ℝ := (2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2 with hD_def
  have hD0 : 0 ≤ D := by rw [hD_def]; positivity
  set B : ℝ := C ^ 2 * rowK γ C * (2 * mrad + 1) ^ 2 / σv ^ 4 with hB_def
  have hB0 : 0 ≤ B := by
    rw [hB_def]
    have := rowK_nonneg (C := C) hγ0
    positivity
  set W : (ℤ × ℤ) → Ω → ℝ := fun a ω => (X a ω / σv)
    * (∑ b ∈ nearSet F mrad a, X b ω / σv) with hW_def
  have hWm : ∀ a, Measurable (W a) := fun a =>
    ((hXm a).div_const _).mul
      (Finset.measurable_sum _ fun b _ => (hXm b).div_const _)
  have hWb : ∀ a ω, |W a ω| ≤ D := by
    intro a ω
    have h1 := abs_div_le_of_bound hσ hXb a ω
    have h2 := abs_nearSum_le hXb F mrad hσ a ω
    calc |W a ω|
        = |X a ω / σv| * |∑ b ∈ nearSet F mrad a, X b ω / σv| := by
          rw [hW_def, abs_mul]
      _ ≤ (C / σv) * ((2 * mrad + 1) ^ 2 * C / σv) := by
          apply mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = D := by
          rw [hD_def]
          field_simp
  have habsint : ∀ (f : Ω → ℝ) (K : ℝ), (∀ ω, |f ω| ≤ K) →
      |∫ ω, f ω ∂μ| ≤ K := by
    intro f K hK
    calc |∫ ω, f ω ∂μ| ≤ ∫ ω, |f ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, K ∂μ := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun ω => abs_nonneg _)
          (integrable_const _)
          (Filter.Eventually.of_forall hK)
      _ = K := by simp
  set β : (ℤ × ℤ) → (ℤ × ℤ) → ℝ := fun a b =>
    if distInf a b ≤ 3 * mrad + 1 then B
    else 4 * D ^ 2 * ψ (distInf a b - 2 * mrad) with hβ_def
  have hcov : ∀ a ∈ F, ∀ b ∈ F,
      |(∫ ω, W a ω * W b ω ∂μ)
        - (∫ ω, W a ω ∂μ) * (∫ ω, W b ω ∂μ)| ≤ β a b := by
    intro a ha b hb
    rw [hβ_def]
    dsimp only
    split_ifs with hd
    · -- near pairs: second-moment bound
      have h1 := abs_cov_le_half_sq (μ := μ) (hWm a) (hWm b) (hWb a) (hWb b)
      have h2 := integral_W_sq_le hC0 hXm hXb hγ0 hγsum hcov1 F mrad hσ a
      have h3 := integral_W_sq_le hC0 hXm hXb hγ0 hγsum hcov1 F mrad hσ b
      calc _ ≤ _ := h1
        _ ≤ B := by
          have e1 : ∫ ω, W a ω ^ 2 ∂μ ≤ B := h2
          have e2 : ∫ ω, W b ω ^ 2 ∂μ ≤ B := h3
          linarith
    · -- far pairs: abstract far covariance bound
      push Not at hd
      exact hfarcov a ha b hb (by omega)
  have hengine := abs_var_sum_le_sum_covBound F W hWm (C := fun _ => D)
    (fun a ω => hWb a ω) hcov
  have hβsum : ∑ a ∈ F, ∑ b ∈ F, β a b
      ≤ F.card * ((6 * mrad + 3) ^ 2 * B + 96 * D ^ 2 * tailT ψ mrad) := by
    have hper : ∀ a ∈ F, ∑ b ∈ F, β a b
        ≤ (6 * mrad + 3) ^ 2 * B + 96 * D ^ 2 * tailT ψ mrad := by
      intro a _
      have hsplit := Finset.sum_filter_add_sum_filter_not F
        (fun b => distInf a b ≤ 3 * mrad + 1) (β a)
      have hclose : ∑ b ∈ F.filter (fun b => distInf a b ≤ 3 * mrad + 1),
          β a b ≤ (6 * mrad + 3) ^ 2 * B := by
        calc ∑ b ∈ F.filter (fun b => distInf a b ≤ 3 * mrad + 1), β a b
            = ∑ b ∈ F.filter (fun b => distInf a b ≤ 3 * mrad + 1), B := by
              apply Finset.sum_congr rfl
              intro b hb
              rw [Finset.mem_filter] at hb
              rw [hβ_def]
              dsimp only
              simp only [hb.2, ↓reduceIte]
          _ = (F.filter (fun b => distInf a b ≤ 3 * mrad + 1)).card * B := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 * (3 * mrad + 1) + 1) ^ 2 : ℕ) * B := by
              apply mul_le_mul_of_nonneg_right _ hB0
              exact_mod_cast card_ball_le F a (3 * mrad + 1)
          _ = (6 * mrad + 3) ^ 2 * B := by
              push_cast
              ring
      have hfar : ∑ b ∈ F.filter (fun b => ¬ (distInf a b ≤ 3 * mrad + 1)),
          β a b ≤ 4 * D ^ 2 * (8 * (3 * tailT ψ mrad)) := by
        have hpred : F.filter (fun b => ¬ (distInf a b ≤ 3 * mrad + 1))
            = F.filter (fun b => (3 * mrad + 1) + 1 ≤ distInf a b) := by
          apply Finset.filter_congr
          intro b _
          constructor <;> intro h <;> omega
        rw [hpred]
        have hval : ∀ b ∈ F.filter
            (fun b => (3 * mrad + 1) + 1 ≤ distInf a b),
            β a b = 4 * D ^ 2 * ψ (distInf a b - 2 * mrad) := by
          intro b hb
          rw [Finset.mem_filter] at hb
          rw [hβ_def]
          dsimp only
          have hnle : ¬ (distInf a b ≤ 3 * mrad + 1) := by omega
          simp only [hnle, ↓reduceIte]
        rw [Finset.sum_congr rfl hval]
        have hfar2 := sum_dist_far_le F a (3 * mrad + 1)
          (fun k => ψ (k - 2 * mrad)) (fun k => hψ0 _)
          (summable_shift_mul hψ0 hψsum mrad)
        have htail := tsum_shift_tail_le hψ0 hψsum mrad
        calc ∑ b ∈ F.filter (fun b => (3 * mrad + 1) + 1 ≤ distInf a b),
              4 * D ^ 2 * ψ (distInf a b - 2 * mrad)
            = 4 * D ^ 2 * ∑ b ∈ F.filter
                (fun b => (3 * mrad + 1) + 1 ≤ distInf a b),
                ψ (distInf a b - 2 * mrad) := by
              rw [Finset.mul_sum]
          _ ≤ 4 * D ^ 2 * (8 * ∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
                then (k : ℝ) * ψ (k - 2 * mrad) else 0)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact hfar2
          _ ≤ 4 * D ^ 2 * (8 * (3 * tailT ψ mrad)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply mul_le_mul_of_nonneg_left htail (by norm_num)
      calc ∑ b ∈ F, β a b
          = (∑ b ∈ F.filter (fun b => distInf a b ≤ 3 * mrad + 1), β a b)
            + ∑ b ∈ F.filter (fun b => ¬ (distInf a b ≤ 3 * mrad + 1)),
                β a b := hsplit.symm
        _ ≤ (6 * mrad + 3) ^ 2 * B + 4 * D ^ 2 * (8 * (3 * tailT ψ mrad)) :=
            add_le_add hclose hfar
        _ = (6 * mrad + 3) ^ 2 * B + 96 * D ^ 2 * tailT ψ mrad := by ring
    calc ∑ a ∈ F, ∑ b ∈ F, β a b
        ≤ ∑ _a ∈ F, ((6 * mrad + 3) ^ 2 * B + 96 * D ^ 2 * tailT ψ mrad) :=
          Finset.sum_le_sum hper
      _ = F.card * ((6 * mrad + 3) ^ 2 * B + 96 * D ^ 2 * tailT ψ mrad) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc |(∫ ω, (∑ a ∈ F, W a ω) ^ 2 ∂μ) - (∫ ω, ∑ a ∈ F, W a ω ∂μ) ^ 2|
      ≤ ∑ a ∈ F, ∑ b ∈ F, β a b := hengine
    _ ≤ F.card * ((6 * mrad + 3) ^ 2 * B + 96 * D ^ 2 * tailT ψ mrad) := hβsum

/-- **Lemma 3.4 (variance of the proxy, localised; block coefficients).**
`Var(Σ_a Y_aT_a) ≤ |F|·((6m+3)²·B + 96·D²·tailT ψ m)` with `B = C²K(2m+1)²/σ⁴`,
`D = (2m+1)²C²/σ²`; the far pairs are controlled by the block-versus-block coefficient. -/
lemma abs_var_V_le_loc (hC0 : 0 ≤ C) (hXm : ∀ a, Measurable (X a))
    (hXb : ∀ a ω, |X a ω| ≤ C)
    {γ : ℕ → ℝ} (hγ0 : ∀ k, 0 ≤ γ k)
    (hγsum : Summable (fun k : ℕ => (k : ℝ) * γ k))
    (hcov1 : ∀ a b, a ≠ b → |∫ ω, X a ω * X b ω ∂μ| ≤ γ (distInf a b))
    {ψ : ℕ → ℝ} (hψ0 : ∀ k, 0 ≤ ψ k)
    (hψsum : Summable (fun k : ℕ => (k : ℝ) * ψ k))
    (F : Finset (ℤ × ℤ)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv)
    (hblock : ∀ a ∈ F, ∀ b ∈ F, 3 * mrad + 1 + 1 ≤ distInf a b →
      @alphaMixCoef Ω m0 μ (fieldSigma X ↑(nearSet F mrad a))
        (fieldSigma X ↑(nearSet F mrad b)) ≤ ψ (distInf a b - 2 * mrad)) :
    |(∫ ω, (∑ a ∈ F, (X a ω / σv)
          * (∑ b ∈ nearSet F mrad a, X b ω / σv)) ^ 2 ∂μ)
      - (∫ ω, ∑ a ∈ F, (X a ω / σv)
          * (∑ b ∈ nearSet F mrad a, X b ω / σv) ∂μ) ^ 2|
      ≤ F.card * ((6 * mrad + 3) ^ 2 * (C ^ 2 * rowK γ C * (2 * mrad + 1) ^ 2 / σv ^ 4)
          + 96 * ((2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2) ^ 2 * tailT ψ mrad) := by
  refine abs_var_V_le_loc_of_far hC0 hXm hXb hγ0 hγsum hcov1 hψ0 hψsum F mrad hσ ?_
  intro a ha b hb hd
  set D : ℝ := (2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2 with hD_def
  have hD0 : 0 ≤ D := by rw [hD_def]; positivity
  have hWb : ∀ c ω, |(X c ω / σv) * (∑ d ∈ nearSet F mrad c, X d ω / σv)| ≤ D := by
    intro c ω
    have h1 := abs_div_le_of_bound hσ hXb c ω
    have h2 := abs_nearSum_le hXb F mrad hσ c ω
    calc |(X c ω / σv) * (∑ d ∈ nearSet F mrad c, X d ω / σv)|
        = |X c ω / σv| * |∑ d ∈ nearSet F mrad c, X d ω / σv| := abs_mul _ _
      _ ≤ (C / σv) * ((2 * mrad + 1) ^ 2 * C / σv) :=
          mul_le_mul h1 h2 (abs_nonneg _) (div_nonneg hC0 hσ.le)
      _ = D := by rw [hD_def]; field_simp
  have hWloc : ∀ c ∈ F, @Measurable Ω ℝ (fieldSigma X ↑(nearSet F mrad c)) _
      (fun ω => (X c ω / σv) * (∑ d ∈ nearSet F mrad c, X d ω / σv)) := by
    intro c hc
    have hmemc : c ∈ (↑(nearSet F mrad c) : Set (ℤ × ℤ)) := by
      rw [Finset.mem_coe, nearSet, Finset.mem_filter]
      have hzero : distInf c c = 0 := distInf_self c
      refine ⟨hc, by omega⟩
    have h1 : @Measurable Ω ℝ (fieldSigma X ↑(nearSet F mrad c)) _
        (fun ω => X c ω / σv) :=
      (measurable_fieldSigma_apply X hmemc).div_const _
    have h2 : @Measurable Ω ℝ (fieldSigma X ↑(nearSet F mrad c)) _
        (fun ω => ∑ d ∈ nearSet F mrad c, X d ω / σv) := by
      have hsum := measurable_fieldSigma_sum X (nearSet F mrad c)
        (le_refl (↑(nearSet F mrad c) : Set (ℤ × ℤ)))
      have heq : (fun ω => ∑ d ∈ nearSet F mrad c, X d ω / σv)
          = fun ω => (∑ d ∈ nearSet F mrad c, X d ω) / σv :=
        funext fun ω => (Finset.sum_div _ _ _).symm
      rw [heq]
      exact hsum.div_const _
    exact h1.mul h2
  have hα := hblock a ha b hb hd
  have hcov4 := @abs_cov_le_four_mul_alphaMixCoef Ω m0 μ inferInstance
    (fieldSigma X ↑(nearSet F mrad a)) (fieldSigma X ↑(nearSet F mrad b))
    (fieldSigma_le X hXm _) (fieldSigma_le X hXm _)
    _ _ (hWloc a ha) (hWloc b hb) D D (hWb a) (hWb b) hD0 hD0
  have h0 := @alphaMixCoef_nonneg Ω m0 μ inferInstance
    (fieldSigma X ↑(nearSet F mrad a)) (fieldSigma X ↑(nearSet F mrad b))
  calc _ ≤ 4 * D * D * @alphaMixCoef Ω m0 μ
          (fieldSigma X ↑(nearSet F mrad a)) (fieldSigma X ↑(nearSet F mrad b)) := hcov4
    _ ≤ 4 * D ^ 2 * ψ (distInf a b - 2 * mrad) := by nlinarith [hα]

omit [IsProbabilityMeasure μ] in
/-- Covariance of a sum of products with another: bilinear expansion. -/
lemma cov_sum_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ) (f : ι → Ω → ℝ) (g : κ → Ω → ℝ)
    (hf : ∀ i, Integrable (f i) μ) (hg : ∀ j, Integrable (g j) μ)
    (hfg : ∀ i j, Integrable (fun ω => f i ω * g j ω) μ) :
    (∫ ω, (∑ i ∈ s, f i ω) * (∑ j ∈ t, g j ω) ∂μ)
      - (∫ ω, ∑ i ∈ s, f i ω ∂μ) * (∫ ω, ∑ j ∈ t, g j ω ∂μ)
    = ∑ i ∈ s, ∑ j ∈ t, ((∫ ω, f i ω * g j ω ∂μ)
        - (∫ ω, f i ω ∂μ) * (∫ ω, g j ω ∂μ)) := by
  have e1 : ∀ ω, (∑ i ∈ s, f i ω) * (∑ j ∈ t, g j ω)
      = ∑ i ∈ s, ∑ j ∈ t, f i ω * g j ω := fun ω => Finset.sum_mul_sum _ _ _ _
  simp_rw [e1]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hfg i j))]
  have e2 : ∀ i ∈ s, ∫ ω, ∑ j ∈ t, f i ω * g j ω ∂μ = ∑ j ∈ t, ∫ ω, f i ω * g j ω ∂μ :=
    fun i _ => integral_finsetSum _ (fun j _ => hfg i j)
  rw [Finset.sum_congr rfl e2, integral_finsetSum _ (fun i _ => hf i),
    integral_finsetSum _ (fun j _ => hg j), Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]

/-- **Pair version of the far-pair covariance bound (Lemma 3.5 of the note).** If the σ-algebras
generated by two-site sets `{a,b}`, `{a',b'}` (`b` near `a`, `b'` near `a'`) are `ψ`-mixing at
distance `d(a,a') − 2m`, then `|Cov(W_a, W_{a'})| ≤ 4 D² ψ(d(a,a') − 2m)`, with the same `D`
as in the block version. -/
lemma abs_cov_W_le_pair (hC0 : 0 ≤ C) (hXm : ∀ a, Measurable (X a))
    (hXb : ∀ a ω, |X a ω| ≤ C)
    {ψ : ℕ → ℝ} (hψ0 : ∀ k, 0 ≤ ψ k)
    (F : Finset (ℤ × ℤ)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv)
    (hpair : ∀ a ∈ F, ∀ b ∈ nearSet F mrad a, ∀ a' ∈ F, ∀ b' ∈ nearSet F mrad a',
      3 * mrad + 1 + 1 ≤ distInf a a' →
      @alphaMixCoef Ω m0 μ (fieldSigma X {a, b}) (fieldSigma X {a', b'})
        ≤ ψ (distInf a a' - 2 * mrad)) :
    ∀ a ∈ F, ∀ a' ∈ F, 3 * mrad + 1 + 1 ≤ distInf a a' →
      |(∫ ω, ((X a ω / σv) * (∑ c ∈ nearSet F mrad a, X c ω / σv))
            * ((X a' ω / σv) * (∑ c ∈ nearSet F mrad a', X c ω / σv)) ∂μ)
        - (∫ ω, (X a ω / σv) * (∑ c ∈ nearSet F mrad a, X c ω / σv) ∂μ)
          * (∫ ω, (X a' ω / σv) * (∑ c ∈ nearSet F mrad a', X c ω / σv) ∂μ)|
        ≤ 4 * ((2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2) ^ 2 * ψ (distInf a a' - 2 * mrad) := by
  intro a ha a' ha' hd
  obtain ⟨P, hP⟩ : ∃ P : (ℤ × ℤ) → (ℤ × ℤ) → Ω → ℝ,
      ∀ a b ω, P a b ω = (X a ω / σv) * (X b ω / σv) := ⟨fun a b ω => _, fun _ _ _ => rfl⟩
  set E : ℝ := C ^ 2 / σv ^ 2 with hE_def
  have hE0 : 0 ≤ E := by rw [hE_def]; positivity
  have hPb : ∀ a b ω, |P a b ω| ≤ E := by
    intro a b ω
    rw [hP, abs_mul]
    calc |X a ω / σv| * |X b ω / σv| ≤ (C / σv) * (C / σv) :=
          mul_le_mul (abs_div_le_of_bound hσ hXb a ω) (abs_div_le_of_bound hσ hXb b ω)
            (abs_nonneg _) (div_nonneg hC0 hσ.le)
      _ = E := by rw [hE_def]; ring
  have hPm : ∀ a b, Measurable (P a b) := by
    intro a b
    have : P a b = fun ω => (X a ω / σv) * (X b ω / σv) := funext (hP a b)
    rw [this]
    exact ((hXm a).div_const _).mul ((hXm b).div_const _)
  have hPloc : ∀ a b, @Measurable Ω ℝ (fieldSigma X {a, b}) _ (P a b) := by
    intro a b
    have : P a b = fun ω => (X a ω / σv) * (X b ω / σv) := funext (hP a b)
    rw [this]
    exact ((measurable_fieldSigma_apply X (Set.mem_insert a {b})).div_const _).mul
      ((measurable_fieldSigma_apply X (Set.mem_insert_of_mem a (Set.mem_singleton b))).div_const _)
  have hPi : ∀ a b, Integrable (P a b) μ := fun a b => integrable_of_abs_le (hPm a b) (hPb a b)
  have hPPi : ∀ a b a' b', Integrable (fun ω => P a b ω * P a' b' ω) μ := by
    intro a b a' b'
    refine integrable_of_abs_le ((hPm a b).mul (hPm a' b')) (K := E * E) (fun ω => ?_)
    rw [abs_mul]
    exact mul_le_mul (hPb a b ω) (hPb a' b' ω) (abs_nonneg _) hE0
  have hW : ∀ c ω, (X c ω / σv) * (∑ d ∈ nearSet F mrad c, X d ω / σv)
      = ∑ d ∈ nearSet F mrad c, P c d ω := by
    intro c ω
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => (hP c d ω).symm
  simp_rw [hW]
  rw [cov_sum_sum (nearSet F mrad a) (nearSet F mrad a') (P a) (P a')
    (fun b => hPi a b) (fun b' => hPi a' b') (fun b b' => hPPi a b a' b')]
  have hterm : ∀ b ∈ nearSet F mrad a, ∀ b' ∈ nearSet F mrad a',
      |(∫ ω, P a b ω * P a' b' ω ∂μ) - (∫ ω, P a b ω ∂μ) * (∫ ω, P a' b' ω ∂μ)|
        ≤ 4 * E * E * ψ (distInf a a' - 2 * mrad) := by
    intro b hb b' hb'
    have hα := hpair a ha b hb a' ha' b' hb' hd
    have hc4 := @abs_cov_le_four_mul_alphaMixCoef Ω m0 μ inferInstance
      (fieldSigma X {a, b}) (fieldSigma X {a', b'})
      (fieldSigma_le X hXm _) (fieldSigma_le X hXm _)
      _ _ (hPloc a b) (hPloc a' b') E E (hPb a b) (hPb a' b') hE0 hE0
    exact hc4.trans (mul_le_mul_of_nonneg_left hα (by positivity))
  have hψnn : 0 ≤ ψ (distInf a a' - 2 * mrad) := hψ0 _
  calc |∑ b ∈ nearSet F mrad a, ∑ b' ∈ nearSet F mrad a',
          ((∫ ω, P a b ω * P a' b' ω ∂μ) - (∫ ω, P a b ω ∂μ) * (∫ ω, P a' b' ω ∂μ))|
      ≤ ∑ b ∈ nearSet F mrad a, |∑ b' ∈ nearSet F mrad a',
          ((∫ ω, P a b ω * P a' b' ω ∂μ) - (∫ ω, P a b ω ∂μ) * (∫ ω, P a' b' ω ∂μ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ nearSet F mrad a, ∑ b' ∈ nearSet F mrad a',
          |(∫ ω, P a b ω * P a' b' ω ∂μ) - (∫ ω, P a b ω ∂μ) * (∫ ω, P a' b' ω ∂μ)| :=
        Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ nearSet F mrad a, ∑ b' ∈ nearSet F mrad a',
          4 * E * E * ψ (distInf a a' - 2 * mrad) :=
        Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun b' hb' => hterm b hb b' hb'
    _ = ((nearSet F mrad a).card : ℝ) * ((nearSet F mrad a').card : ℝ)
          * (4 * E * E * ψ (distInf a a' - 2 * mrad)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (((2 * mrad + 1) ^ 2 : ℕ) : ℝ) * (((2 * mrad + 1) ^ 2 : ℕ) : ℝ)
          * (4 * E * E * ψ (distInf a a' - 2 * mrad)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (by exact_mod_cast card_nearSet_le F mrad a)
          (by exact_mod_cast card_nearSet_le F mrad a') (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = 4 * ((2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2) ^ 2 * ψ (distInf a a' - 2 * mrad) := by
        rw [hE_def]; push_cast; ring

/-- **Lemma 3.5 (variance of the proxy, pair coefficients).** Same bound as Lemma 3.4, with
`ψ` bounding the mixing of two-site sets. -/
lemma abs_var_V_le_pair (hC0 : 0 ≤ C) (hXm : ∀ a, Measurable (X a))
    (hXb : ∀ a ω, |X a ω| ≤ C)
    {γ : ℕ → ℝ} (hγ0 : ∀ k, 0 ≤ γ k)
    (hγsum : Summable (fun k : ℕ => (k : ℝ) * γ k))
    (hcov1 : ∀ a b, a ≠ b → |∫ ω, X a ω * X b ω ∂μ| ≤ γ (distInf a b))
    {ψ : ℕ → ℝ} (hψ0 : ∀ k, 0 ≤ ψ k)
    (hψsum : Summable (fun k : ℕ => (k : ℝ) * ψ k))
    (F : Finset (ℤ × ℤ)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv)
    (hpair : ∀ a ∈ F, ∀ b ∈ nearSet F mrad a, ∀ a' ∈ F, ∀ b' ∈ nearSet F mrad a',
      3 * mrad + 1 + 1 ≤ distInf a a' →
      @alphaMixCoef Ω m0 μ (fieldSigma X {a, b}) (fieldSigma X {a', b'})
        ≤ ψ (distInf a a' - 2 * mrad)) :
    |(∫ ω, (∑ a ∈ F, (X a ω / σv)
          * (∑ b ∈ nearSet F mrad a, X b ω / σv)) ^ 2 ∂μ)
      - (∫ ω, ∑ a ∈ F, (X a ω / σv)
          * (∑ b ∈ nearSet F mrad a, X b ω / σv) ∂μ) ^ 2|
      ≤ F.card * ((6 * mrad + 3) ^ 2 * (C ^ 2 * rowK γ C * (2 * mrad + 1) ^ 2 / σv ^ 4)
          + 96 * ((2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2) ^ 2 * tailT ψ mrad) :=
  abs_var_V_le_loc_of_far hC0 hXm hXb hγ0 hγsum hcov1 hψ0 hψsum F mrad hσ
    (abs_cov_W_le_pair hC0 hXm hXb hψ0 F mrad hσ hpair)

/-- **Lemma 3.2 (bias, with a pairwise covariance bound).**
`|1 − E V| ≤ 8·|F|·tailT γ m / σ²`. -/
lemma abs_one_sub_integral_V_le_loc (hC0 : 0 ≤ C) (hXm : ∀ a, Measurable (X a))
    (hXb : ∀ a ω, |X a ω| ≤ C)
    {γ : ℕ → ℝ} (hγ0 : ∀ k, 0 ≤ γ k)
    (hγsum : Summable (fun k : ℕ => (k : ℝ) * γ k))
    (hcov1 : ∀ a b, a ≠ b → |∫ ω, X a ω * X b ω ∂μ| ≤ γ (distInf a b))
    (F : Finset (ℤ × ℤ)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv)
    (hvar : ∫ ω, (∑ a ∈ F, X a ω) ^ 2 ∂μ = σv ^ 2) :
    |1 - ∫ ω, ∑ a ∈ F, (X a ω / σv)
        * (∑ b ∈ nearSet F mrad a, X b ω / σv) ∂μ|
      ≤ 8 * F.card * tailT γ mrad / σv ^ 2 := by
  have hXXi : ∀ a b, Integrable (fun ω => (X a ω / σv) * (X b ω / σv)) μ :=
    fun a b => integrable_of_abs_le (((hXm a).div_const _).mul ((hXm b).div_const _))
      (K := (C / σv) * (C / σv)) (fun ω => by
        rw [abs_mul]
        exact mul_le_mul (abs_div_le_of_bound hσ hXb a ω) (abs_div_le_of_bound hσ hXb b ω)
          (abs_nonneg _) (by positivity))
  have hVint : ∫ ω, ∑ a ∈ F, (X a ω / σv)
      * (∑ b ∈ nearSet F mrad a, X b ω / σv) ∂μ
        = ∑ a ∈ F, ∑ b ∈ nearSet F mrad a,
            ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ := by
    have hpt : ∀ ω, ∑ a ∈ F, (X a ω / σv)
        * (∑ b ∈ nearSet F mrad a, X b ω / σv)
          = ∑ a ∈ F, ∑ b ∈ nearSet F mrad a,
              (X a ω / σv) * (X b ω / σv) := by
      intro ω
      exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    simp_rw [hpt]
    rw [integral_finsetSum F fun a _ => integrable_finsetSum _
      fun b _ => hXXi a b]
    exact Finset.sum_congr rfl fun a _ =>
      integral_finsetSum _ fun b _ => hXXi a b
  have hone : (1 : ℝ) = ∑ a ∈ F, ∑ b ∈ F,
      ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ := by
    have hsq : ∫ ω, (∑ a ∈ F, X a ω / σv) ^ 2 ∂μ = 1 := by
      have hdiv : ∀ ω, (∑ a ∈ F, X a ω / σv) ^ 2
          = (∑ a ∈ F, X a ω) ^ 2 / σv ^ 2 := by
        intro ω
        rw [← Finset.sum_div]
        rw [div_pow]
      simp_rw [hdiv]
      rw [integral_div, hvar]
      field_simp
    rw [← hsq]
    exact integral_sq_sum_eq F (fun a ω => X a ω / σv)
      (fun a => (hXm a).div_const _) (Cb := fun _ => C / σv)
      (fun a ω => abs_div_le_of_bound hσ hXb a ω)
  rw [hVint, hone]
  have hsplit : ∀ a ∈ F,
      (∑ b ∈ F, ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ)
        - ∑ b ∈ nearSet F mrad a, ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ
      = ∑ b ∈ farSet F mrad a, ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ := by
    intro a _
    have h := Finset.sum_filter_add_sum_filter_not F
      (fun b => mrad + 1 ≤ distInf a b)
      (fun b => ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ)
    rw [farSet, nearSet]
    linarith
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl hsplit]
  have hpair : ∀ (a b : ℤ × ℤ), a ≠ b →
      |∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ|
        ≤ γ (distInf a b) / σv ^ 2 := by
    intro a b hab
    have hXX : (fun ω => (X a ω / σv) * (X b ω / σv))
        = fun ω => (X a ω * X b ω) / σv ^ 2 := by
      funext ω
      field_simp
    rw [hXX, integral_div, abs_div, abs_of_pos (a := σv ^ 2) (by positivity)]
    exact (div_le_div_iff_of_pos_right (by positivity)).mpr (hcov1 a b hab)
  calc |∑ a ∈ F, ∑ b ∈ farSet F mrad a,
          ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ|
      ≤ ∑ a ∈ F, |∑ b ∈ farSet F mrad a,
          ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ F, ∑ b ∈ farSet F mrad a, γ (distInf a b) / σv ^ 2 := by
        apply Finset.sum_le_sum
        intro a _
        refine le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun b hb => hpair a b ?_)
        intro hab
        rw [farSet, Finset.mem_filter] at hb
        subst hab
        have := hb.2
        rw [distInf_self] at this
        omega
    _ ≤ ∑ _a ∈ F, 1 / σv ^ 2 * (8 * tailT γ mrad) := by
        apply Finset.sum_le_sum
        intro a _
        have hfar := sum_dist_far_le F a mrad γ hγ0 hγsum
        calc ∑ b ∈ farSet F mrad a, γ (distInf a b) / σv ^ 2
            = 1 / σv ^ 2 * ∑ b ∈ farSet F mrad a, γ (distInf a b) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ => by ring
          _ ≤ 1 / σv ^ 2 * (8 * tailT γ mrad) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact hfar
    _ = 8 * F.card * tailT γ mrad / σv ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- `E|Z| ≤ √(E Z²)` for a bounded measurable `Z` on a probability space. -/
lemma integral_abs_le_sqrt {Z : Ω → ℝ} (hZ : Measurable Z) {K : ℝ} (hK : ∀ ω, |Z ω| ≤ K) :
    ∫ ω, |Z ω| ∂μ ≤ Real.sqrt (∫ ω, Z ω ^ 2 ∂μ) := by
  have hm : MemLp (fun ω => |Z ω|) 2 μ := MemLp.of_bound hZ.abs.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_abs]; exact hK ω)
  have hvar := variance_eq_sub hm
  have hnn := variance_nonneg (fun ω => |Z ω|) μ
  have hsq : ∫ x, ((fun ω => |Z ω|) ^ 2) x ∂μ = ∫ ω, Z ω ^ 2 ∂μ := by
    congr 1
    funext ω
    simp [sq_abs]
  have h2 : (∫ ω, |Z ω| ∂μ) ^ 2 ≤ ∫ ω, Z ω ^ 2 ∂μ := by
    rw [hvar, hsq] at hnn
    linarith
  exact (le_abs_self _).trans (Real.abs_le_sqrt h2)

/-- The three explicit quantities of Theorem 3.1 (`n` stands for `|F|`). -/
noncomputable def locM (C ε₁ σv : ℝ) (n : ℕ) : ℝ := 16 * C * n * ε₁ / σv

noncomputable def locB1 (γ ψ : ℕ → ℝ) (C σv : ℝ) (n m : ℕ) : ℝ :=
  Real.sqrt ((8 * n * tailT γ m / σv ^ 2) ^ 2
    + n * ((6 * m + 3) ^ 2 * (C ^ 2 * rowK γ C * (2 * m + 1) ^ 2 / σv ^ 4)
      + 96 * ((2 * m + 1) ^ 2 * C ^ 2 / σv ^ 2) ^ 2 * tailT ψ m))

noncomputable def locB2 (γ : ℕ → ℝ) (C σv : ℝ) (n m : ℕ) : ℝ :=
  n * (C * rowK γ C * (2 * m + 1) ^ 2) / σv ^ 3

/-- **Theorem 3.1, core.** The localised blocking bound from an abstract variance estimate `hvarV`
for the proxy `V = Σ_a Y_aT_a`: `‖ε_{S̄}(s)‖ ≤ M + b₁|s| + (b₂/2)s²`. -/
theorem steinDefect_localised_le_of_var (hC0 : 0 ≤ C) (hXm : ∀ a, Measurable (X a))
    (hXb : ∀ a ω, |X a ω| ≤ C) (hXc : ∀ a, ∫ ω, X a ω ∂μ = 0)
    {γ : ℕ → ℝ} (hγ0 : ∀ k, 0 ≤ γ k)
    (hγsum : Summable (fun k : ℕ => (k : ℝ) * γ k))
    (hcov1 : ∀ a b, a ≠ b → |∫ ω, X a ω * X b ω ∂μ| ≤ γ (distInf a b))
    {ψ : ℕ → ℝ}
    (F : Finset (ℤ × ℤ)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv)
    (hvar : ∫ ω, (∑ a ∈ F, X a ω) ^ 2 ∂μ = σv ^ 2)
    {ε₁ : ℝ}
    (hfar : ∀ a ∈ F, @alphaMixCoef Ω m0 μ (fieldSigma X {a})
      (fieldSigma X ↑(farSet F mrad a)) ≤ ε₁)
    (hvarV : |(∫ ω, (∑ a ∈ F, (X a ω / σv)
          * (∑ b ∈ nearSet F mrad a, X b ω / σv)) ^ 2 ∂μ)
      - (∫ ω, ∑ a ∈ F, (X a ω / σv)
          * (∑ b ∈ nearSet F mrad a, X b ω / σv) ∂μ) ^ 2|
      ≤ F.card * ((6 * mrad + 3) ^ 2 * (C ^ 2 * rowK γ C * (2 * mrad + 1) ^ 2 / σv ^ 4)
          + 96 * ((2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2) ^ 2 * tailT ψ mrad))
    (s : ℝ) :
    ‖steinDefect (μ.map (fun ω => ∑ a ∈ F, X a ω / σv)) s‖
      ≤ locM C ε₁ σv F.card + |s| * locB1 γ ψ C σv F.card mrad
        + s ^ 2 / 2 * locB2 γ C σv F.card mrad := by
  have hRloc : ∀ a, @Measurable Ω ℝ (fieldSigma X ↑(farSet F mrad a)) _
      (fun ω => (∑ b ∈ F, X b ω / σv) - ∑ b ∈ nearSet F mrad a, X b ω / σv) := by
    intro a
    have heq : (fun ω => (∑ b ∈ F, X b ω / σv)
        - ∑ b ∈ nearSet F mrad a, X b ω / σv)
        = fun ω => (∑ b ∈ farSet F mrad a, X b ω) / σv := by
      funext ω
      have hsplit := Finset.sum_filter_add_sum_filter_not F
        (fun b => mrad + 1 ≤ distInf a b) (fun b => X b ω / σv)
      rw [Finset.sum_div]
      rw [farSet] at *
      rw [nearSet]
      linarith
    rw [heq]
    exact (measurable_fieldSigma_sum X (farSet F mrad a) (le_refl _)).div_const _
  have hmaster := norm_steinDefect_map_le (μ := μ) F (fun a ω => X a ω / σv)
    (fun a ω => ∑ b ∈ nearSet F mrad a, X b ω / σv)
    (fun a => fieldSigma X {a}) (fun a => fieldSigma X ↑(farSet F mrad a))
    (fun a => fieldSigma_le X hXm _) (fun a => fieldSigma_le X hXm _)
    (fun a => (measurable_fieldSigma_apply X (Set.mem_singleton a)).div_const _)
    hRloc (fun a => Finset.measurable_sum _ fun b _ => (hXm b).div_const _)
    (CY := fun _ => C / σv) (CT := fun _ => (2 * mrad + 1) ^ 2 * C / σv)
    (fun a ω => abs_div_le_of_bound hσ hXb a ω)
    (fun a ω => abs_nearSum_le hXb F mrad hσ a ω)
    (fun a => div_nonneg hC0 hσ.le)
    (fun a => by rw [integral_div, hXc a, zero_div]) s
  -- the three terms
  set V : Ω → ℝ := fun ω => ∑ a ∈ F, (X a ω / σv)
    * (∑ b ∈ nearSet F mrad a, X b ω / σv) with hV_def
  have hVm : Measurable V := by
    rw [hV_def]
    exact Finset.measurable_sum _ fun a _ => ((hXm a).div_const _).mul
      (Finset.measurable_sum _ fun b _ => (hXm b).div_const _)
  have hWb : ∀ a ω, |(X a ω / σv) * (∑ b ∈ nearSet F mrad a, X b ω / σv)|
      ≤ (2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2 := by
    intro a ω
    have h1 := abs_div_le_of_bound hσ hXb a ω
    have h2 := abs_nearSum_le hXb F mrad hσ a ω
    calc |(X a ω / σv) * (∑ b ∈ nearSet F mrad a, X b ω / σv)|
        = |X a ω / σv| * |∑ b ∈ nearSet F mrad a, X b ω / σv| := abs_mul _ _
      _ ≤ (C / σv) * ((2 * mrad + 1) ^ 2 * C / σv) :=
          mul_le_mul h1 h2 (abs_nonneg _) (div_nonneg hC0 hσ.le)
      _ = (2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2 := by field_simp
  have hVb : ∀ ω, |V ω| ≤ F.card * ((2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2) := by
    intro ω
    rw [hV_def]
    calc |∑ a ∈ F, (X a ω / σv) * (∑ b ∈ nearSet F mrad a, X b ω / σv)|
        ≤ ∑ a ∈ F, |(X a ω / σv) * (∑ b ∈ nearSet F mrad a, X b ω / σv)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ F, (2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2 :=
          Finset.sum_le_sum fun a _ => hWb a ω
      _ = F.card * ((2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hVi : Integrable V μ := integrable_of_abs_le hVm hVb
  have hV2i : Integrable (fun ω => V ω ^ 2) μ :=
    integrable_of_abs_le (hVm.pow_const 2) (K := (F.card * ((2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2)) ^ 2)
      (fun ω => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hVb ω) 2)
  have hbias := abs_one_sub_integral_V_le_loc hC0 hXm hXb hγ0 hγsum hcov1 F mrad hσ hvar
  have hZb : ∀ ω, |1 - V ω| ≤ 1 + F.card * ((2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2) := by
    intro ω
    calc |1 - V ω| ≤ |(1 : ℝ)| + |V ω| := abs_sub _ _
      _ ≤ _ := by rw [abs_one]; linarith [hVb ω]
  have hE : ∫ ω, (1 - V ω) ^ 2 ∂μ
      = (1 - ∫ ω, V ω ∂μ) ^ 2 + ((∫ ω, V ω ^ 2 ∂μ) - (∫ ω, V ω ∂μ) ^ 2) := by
    have hexp : ∀ ω, (1 - V ω) ^ 2 = 1 - 2 * V ω + V ω ^ 2 := fun ω => by ring
    have hi12 : Integrable (fun ω => 1 - 2 * V ω) μ :=
      (integrable_const (1 : ℝ)).sub (hVi.const_mul 2)
    have h12 : ∫ ω, (1 - 2 * V ω) ∂μ = 1 - 2 * ∫ ω, V ω ∂μ := by
      rw [integral_sub (integrable_const (1 : ℝ)) (hVi.const_mul 2), integral_const_mul]
      simp
    have h3 : ∫ ω, (1 - 2 * V ω + V ω ^ 2) ∂μ
        = ∫ ω, (1 - 2 * V ω) ∂μ + ∫ ω, V ω ^ 2 ∂μ := integral_add hi12 hV2i
    simp_rw [hexp]
    rw [h3, h12]
    ring
  have h1 : ∫ ω, |1 - V ω| ∂μ ≤ locB1 γ ψ C σv F.card mrad := by
    refine le_trans (integral_abs_le_sqrt (hVm.const_sub 1) hZb) ?_
    unfold locB1
    apply Real.sqrt_le_sqrt
    rw [hE]
    have hb2 : (1 - ∫ ω, V ω ∂μ) ^ 2 ≤ (8 * F.card * tailT γ mrad / σv ^ 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hbias 2
    have hv2 := (le_abs_self _).trans hvarV
    linarith
  have h2 := sum_integral_YT_sq_le_loc hC0 hXm hXb hγ0 hγsum hcov1 F mrad hσ
  have h3 : ∑ a ∈ F, 16 * (C / σv) * @alphaMixCoef Ω m0 μ (fieldSigma X {a})
      (fieldSigma X ↑(farSet F mrad a)) ≤ locM C ε₁ σv F.card := by
    unfold locM
    calc ∑ a ∈ F, 16 * (C / σv) * @alphaMixCoef Ω m0 μ (fieldSigma X {a})
          (fieldSigma X ↑(farSet F mrad a))
        ≤ ∑ _a ∈ F, 16 * (C / σv) * ε₁ :=
          Finset.sum_le_sum fun a ha =>
            mul_le_mul_of_nonneg_left (hfar a ha) (by positivity)
      _ = 16 * C * F.card * ε₁ / σv := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc ‖steinDefect (μ.map (fun ω => ∑ a ∈ F, X a ω / σv)) s‖
      ≤ |s| * (∫ ω, |1 - ∑ a ∈ F, (X a ω / σv) * ∑ b ∈ nearSet F mrad a, X b ω / σv| ∂μ)
        + s ^ 2 / 2 * ∑ a ∈ F, (∫ ω, |X a ω / σv| *
            (∑ b ∈ nearSet F mrad a, X b ω / σv) ^ 2 ∂μ)
        + ∑ a ∈ F, 16 * (C / σv) * @alphaMixCoef Ω m0 μ (fieldSigma X {a})
            (fieldSigma X ↑(farSet F mrad a)) := hmaster
    _ ≤ |s| * locB1 γ ψ C σv F.card mrad + s ^ 2 / 2 * locB2 γ C σv F.card mrad
        + locM C ε₁ σv F.card := by
        refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg s))
          (mul_le_mul_of_nonneg_left h2 (by positivity))) h3
    _ = locM C ε₁ σv F.card + |s| * locB1 γ ψ C σv F.card mrad
        + s ^ 2 / 2 * locB2 γ C σv F.card mrad := by ring

/-- **Theorem 3.1 (localised blocking bound, fixed `F`, `m`; block coefficients).**
`‖ε_{S̄}(s)‖ ≤ M + b₁|s| + (b₂/2)s²`. -/
theorem steinDefect_localised_le (hC0 : 0 ≤ C) (hXm : ∀ a, Measurable (X a))
    (hXb : ∀ a ω, |X a ω| ≤ C) (hXc : ∀ a, ∫ ω, X a ω ∂μ = 0)
    {γ : ℕ → ℝ} (hγ0 : ∀ k, 0 ≤ γ k)
    (hγsum : Summable (fun k : ℕ => (k : ℝ) * γ k))
    (hcov1 : ∀ a b, a ≠ b → |∫ ω, X a ω * X b ω ∂μ| ≤ γ (distInf a b))
    {ψ : ℕ → ℝ} (hψ0 : ∀ k, 0 ≤ ψ k)
    (hψsum : Summable (fun k : ℕ => (k : ℝ) * ψ k))
    (F : Finset (ℤ × ℤ)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv)
    (hvar : ∫ ω, (∑ a ∈ F, X a ω) ^ 2 ∂μ = σv ^ 2)
    {ε₁ : ℝ}
    (hfar : ∀ a ∈ F, @alphaMixCoef Ω m0 μ (fieldSigma X {a})
      (fieldSigma X ↑(farSet F mrad a)) ≤ ε₁)
    (hblock : ∀ a ∈ F, ∀ b ∈ F, 3 * mrad + 1 + 1 ≤ distInf a b →
      @alphaMixCoef Ω m0 μ (fieldSigma X ↑(nearSet F mrad a))
        (fieldSigma X ↑(nearSet F mrad b)) ≤ ψ (distInf a b - 2 * mrad))
    (s : ℝ) :
    ‖steinDefect (μ.map (fun ω => ∑ a ∈ F, X a ω / σv)) s‖
      ≤ locM C ε₁ σv F.card + |s| * locB1 γ ψ C σv F.card mrad
        + s ^ 2 / 2 * locB2 γ C σv F.card mrad :=
  steinDefect_localised_le_of_var hC0 hXm hXb hXc hγ0 hγsum hcov1 F mrad hσ hvar hfar
    (abs_var_V_le_loc hC0 hXm hXb hγ0 hγsum hcov1 hψ0 hψsum F mrad hσ hblock) s

/-- **Theorem 3.1 with pair coefficients** (Lemma 3.5): the same bound when the far-pair
covariances are controlled by the mixing of two-site sets. -/
theorem steinDefect_localised_le_pair (hC0 : 0 ≤ C) (hXm : ∀ a, Measurable (X a))
    (hXb : ∀ a ω, |X a ω| ≤ C) (hXc : ∀ a, ∫ ω, X a ω ∂μ = 0)
    {γ : ℕ → ℝ} (hγ0 : ∀ k, 0 ≤ γ k)
    (hγsum : Summable (fun k : ℕ => (k : ℝ) * γ k))
    (hcov1 : ∀ a b, a ≠ b → |∫ ω, X a ω * X b ω ∂μ| ≤ γ (distInf a b))
    {ψ : ℕ → ℝ} (hψ0 : ∀ k, 0 ≤ ψ k)
    (hψsum : Summable (fun k : ℕ => (k : ℝ) * ψ k))
    (F : Finset (ℤ × ℤ)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv)
    (hvar : ∫ ω, (∑ a ∈ F, X a ω) ^ 2 ∂μ = σv ^ 2)
    {ε₁ : ℝ}
    (hfar : ∀ a ∈ F, @alphaMixCoef Ω m0 μ (fieldSigma X {a})
      (fieldSigma X ↑(farSet F mrad a)) ≤ ε₁)
    (hpair : ∀ a ∈ F, ∀ b ∈ nearSet F mrad a, ∀ a' ∈ F, ∀ b' ∈ nearSet F mrad a',
      3 * mrad + 1 + 1 ≤ distInf a a' →
      @alphaMixCoef Ω m0 μ (fieldSigma X {a, b}) (fieldSigma X {a', b'})
        ≤ ψ (distInf a a' - 2 * mrad))
    (s : ℝ) :
    ‖steinDefect (μ.map (fun ω => ∑ a ∈ F, X a ω / σv)) s‖
      ≤ locM C ε₁ σv F.card + |s| * locB1 γ ψ C σv F.card mrad
        + s ^ 2 / 2 * locB2 γ C σv F.card mrad :=
  steinDefect_localised_le_of_var hC0 hXm hXb hXc hγ0 hγsum hcov1 F mrad hσ hvar hfar
    (abs_var_V_le_pair hC0 hXm hXb hγ0 hγsum hcov1 hψ0 hψsum F mrad hσ hpair) s

/-- `E|S̄| ≤ 1` when `E S² = σ²` (first-moment bound for the normalised sum). -/
lemma integral_abs_sum_le_one (hXm : ∀ a, Measurable (X a)) (hXb : ∀ a ω, |X a ω| ≤ C)
    (F : Finset (ℤ × ℤ)) {σv : ℝ} (hσ : 0 < σv)
    (hvar : ∫ ω, (∑ a ∈ F, X a ω) ^ 2 ∂μ = σv ^ 2) :
    ∫ ω, |∑ a ∈ F, X a ω / σv| ∂μ ≤ 1 := by
  have hSb : ∀ ω, |∑ a ∈ F, X a ω / σv| ≤ F.card * (C / σv) := by
    intro ω
    calc |∑ a ∈ F, X a ω / σv|
        ≤ ∑ a ∈ F, |X a ω / σv| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ F, C / σv :=
          Finset.sum_le_sum fun a _ => abs_div_le_of_bound hσ hXb a ω
      _ = F.card * (C / σv) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hSm : Measurable (fun ω => ∑ a ∈ F, X a ω / σv) :=
    Finset.measurable_sum _ fun a _ => (hXm a).div_const _
  have hSi : Integrable (fun ω => ∑ a ∈ F, X a ω / σv) μ := integrable_of_abs_le hSm hSb
  have hSsqi : Integrable (fun ω => (∑ a ∈ F, X a ω / σv) ^ 2) μ :=
    integrable_of_abs_le (hSm.pow_const 2) (K := (F.card * (C / σv)) ^ 2) (fun ω => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hSb ω) 2)
  have hSsq : ∫ ω, (∑ a ∈ F, X a ω / σv) ^ 2 ∂μ = 1 := by
    have hdiv : ∀ ω, (∑ a ∈ F, X a ω / σv) ^ 2 = (∑ a ∈ F, X a ω) ^ 2 / σv ^ 2 := by
      intro ω
      rw [← Finset.sum_div, div_pow]
    simp_rw [hdiv]
    rw [integral_div, hvar]
    exact div_self (pow_ne_zero 2 hσ.ne')
  calc ∫ ω, |∑ a ∈ F, X a ω / σv| ∂μ
      ≤ ∫ ω, (1 + (∑ a ∈ F, X a ω / σv) ^ 2) / 2 ∂μ := by
        apply integral_mono hSi.abs (((integrable_const (1:ℝ)).add hSsqi).div_const 2)
        intro ω
        have h2 : |∑ a ∈ F, X a ω / σv| ^ 2 = (∑ a ∈ F, X a ω / σv) ^ 2 := sq_abs _
        dsimp only [Pi.add_apply]
        nlinarith [abs_nonneg (∑ a ∈ F, X a ω / σv), sq_nonneg (|∑ a ∈ F, X a ω / σv| - 1)]
    _ = 1 := by
        rw [integral_div, integral_add (integrable_const _) hSsqi, integral_const, hSsq]
        simp

/-- **Corollary 3.6, core.** CLT for arrays from the localised blocking bound, with an abstract
variance estimate `hvarV` for the proxies `V_n`. -/
theorem tendsto_gaussian_of_lattice_localised_of_var
    (hC0 : 0 ≤ C) (hXm : ∀ a, Measurable (X a))
    (hXb : ∀ a ω, |X a ω| ≤ C) (hXc : ∀ a, ∫ ω, X a ω ∂μ = 0)
    {γ : ℕ → ℝ} (hγ0 : ∀ k, 0 ≤ γ k)
    (hγsum : Summable (fun k : ℕ => (k : ℝ) * γ k))
    (hcov1 : ∀ a b, a ≠ b → |∫ ω, X a ω * X b ω ∂μ| ≤ γ (distInf a b))
    (F : ℕ → Finset (ℤ × ℤ)) (σ : ℕ → ℝ) (hσ : ∀ n, 0 < σ n)
    (hvar : ∀ n, ∫ ω, (∑ a ∈ F n, X a ω) ^ 2 ∂μ = σ n ^ 2)
    (m : ℕ → ℕ) {ψ : ℕ → ℕ → ℝ}
    {ε₁ : ℕ → ℝ}
    (hfar : ∀ n, ∀ a ∈ F n, @alphaMixCoef Ω m0 μ (fieldSigma X {a})
      (fieldSigma X ↑(farSet (F n) (m n) a)) ≤ ε₁ n)
    (hvarV : ∀ n, |(∫ ω, (∑ a ∈ F n, (X a ω / σ n)
          * (∑ b ∈ nearSet (F n) (m n) a, X b ω / σ n)) ^ 2 ∂μ)
      - (∫ ω, ∑ a ∈ F n, (X a ω / σ n)
          * (∑ b ∈ nearSet (F n) (m n) a, X b ω / σ n) ∂μ) ^ 2|
      ≤ (F n).card * ((6 * m n + 3) ^ 2 * (C ^ 2 * rowK γ C * (2 * m n + 1) ^ 2 / σ n ^ 4)
          + 96 * ((2 * m n + 1) ^ 2 * C ^ 2 / σ n ^ 2) ^ 2 * tailT (ψ n) (m n)))
    (hr1 : Tendsto (fun n => ((F n).card : ℝ) * ε₁ n / σ n) atTop (𝓝 0))
    (hr2 : Tendsto (fun n => ((F n).card : ℝ) * (2 * m n + 1) ^ 2 / σ n ^ 3) atTop (𝓝 0))
    (hr3 : Tendsto (fun n => ((F n).card : ℝ) * (2 * m n + 1) ^ 4 / σ n ^ 4) atTop (𝓝 0))
    (hr4 : Tendsto (fun n => ((F n).card : ℝ) * tailT γ (m n) / σ n ^ 2) atTop (𝓝 0))
    (hr5 : Tendsto (fun n => ((F n).card : ℝ) * (2 * m n + 1) ^ 4 * tailT (ψ n) (m n)
      / σ n ^ 4) atTop (𝓝 0))
    (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ) = μ.map (fun ω => ∑ a ∈ F n, X a ω / σ n)) :
    Tendsto ν atTop
      (𝓝 (⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  have hK0 := rowK_nonneg (C := C) hγ0
  -- the three explicit quantities tend to zero
  have hM : Tendsto (fun n => locM C (ε₁ n) (σ n) (F n).card) atTop (𝓝 0) := by
    have := hr1.const_mul (16 * C)
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    unfold locM
    ring
  have hB2 : Tendsto (fun n => locB2 γ C (σ n) (F n).card (m n)) atTop (𝓝 0) := by
    have := hr2.const_mul (C * rowK γ C)
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    unfold locB2
    ring
  have hB1 : Tendsto (fun n => locB1 γ (ψ n) C (σ n) (F n).card (m n)) atTop (𝓝 0) := by
    have hβ : Tendsto (fun n => (8 * ((F n).card * tailT γ (m n) / σ n ^ 2)) ^ 2) atTop (𝓝 0) := by
      have := (hr4.const_mul 8).pow 2
      simpa using this
    have hv : Tendsto (fun n => C ^ 2 * (9 * rowK γ C * (((F n).card : ℝ) * (2 * m n + 1) ^ 4 / σ n ^ 4)
        + 96 * C ^ 2 * (((F n).card : ℝ) * (2 * m n + 1) ^ 4 * tailT (ψ n) (m n) / σ n ^ 4)))
        atTop (𝓝 0) := by
      have := ((hr3.const_mul (9 * rowK γ C)).add (hr5.const_mul (96 * C ^ 2))).const_mul (C ^ 2)
      simpa using this
    have hsum := hβ.add hv
    simp only [add_zero] at hsum
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hsum
    simp only [Real.sqrt_zero] at hsq
    refine hsq.congr fun n => ?_
    unfold locB1 Function.comp
    congr 1
    have h6 : ((6 * (m n : ℝ) + 3) ^ 2) = 9 * (2 * (m n : ℝ) + 1) ^ 2 := by ring
    rw [h6]
    field_simp
  apply tendsto_gaussian_of_steinDefect ν (C := 1)
  · intro n
    rw [memLp_one_iff_integrable, hν n]
    have hSm : Measurable (fun ω => ∑ a ∈ F n, X a ω / σ n) :=
      Finset.measurable_sum _ fun a _ => (hXm a).div_const _
    rw [integrable_map_measure aestronglyMeasurable_id hSm.aemeasurable]
    exact integrable_of_abs_le hSm (K := (F n).card * (C / σ n)) (fun ω => by
      calc |∑ a ∈ F n, X a ω / σ n|
          ≤ ∑ a ∈ F n, |X a ω / σ n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ F n, C / σ n :=
            Finset.sum_le_sum fun a _ => abs_div_le_of_bound (hσ n) hXb a ω
        _ = (F n).card * (C / σ n) := by rw [Finset.sum_const, nsmul_eq_mul])
  · intro n
    have hSm : Measurable (fun ω => ∑ a ∈ F n, X a ω / σ n) :=
      Finset.measurable_sum _ fun a _ => (hXm a).div_const _
    rw [hν n, integral_map hSm.aemeasurable (Continuous.aestronglyMeasurable (by continuity))]
    exact integral_abs_sum_le_one hXm hXb (F n) (hσ n) (hvar n)
  · intro s
    simp_rw [hν]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _)
      (g := fun n => locM C (ε₁ n) (σ n) (F n).card
        + |s| * locB1 γ (ψ n) C (σ n) (F n).card (m n)
        + s ^ 2 / 2 * locB2 γ C (σ n) (F n).card (m n)) (fun n => ?_) ?_
    · exact steinDefect_localised_le_of_var hC0 hXm hXb hXc hγ0 hγsum hcov1
        (F n) (m n) (hσ n) (hvar n) (hfar n) (hvarV n) s
    · have h := (hM.add (hB1.const_mul |s|)).add (hB2.const_mul (s ^ 2 / 2))
      simpa using h

/-- **Corollary 3.6 (CLT for arrays, localised blocking; block coefficients).** -/
theorem tendsto_gaussian_of_lattice_localised
    (hC0 : 0 ≤ C) (hXm : ∀ a, Measurable (X a))
    (hXb : ∀ a ω, |X a ω| ≤ C) (hXc : ∀ a, ∫ ω, X a ω ∂μ = 0)
    {γ : ℕ → ℝ} (hγ0 : ∀ k, 0 ≤ γ k)
    (hγsum : Summable (fun k : ℕ => (k : ℝ) * γ k))
    (hcov1 : ∀ a b, a ≠ b → |∫ ω, X a ω * X b ω ∂μ| ≤ γ (distInf a b))
    (F : ℕ → Finset (ℤ × ℤ)) (σ : ℕ → ℝ) (hσ : ∀ n, 0 < σ n)
    (hvar : ∀ n, ∫ ω, (∑ a ∈ F n, X a ω) ^ 2 ∂μ = σ n ^ 2)
    (m : ℕ → ℕ) {ψ : ℕ → ℕ → ℝ} (hψ0 : ∀ n k, 0 ≤ ψ n k)
    (hψsum : ∀ n, Summable (fun k : ℕ => (k : ℝ) * ψ n k))
    {ε₁ : ℕ → ℝ}
    (hfar : ∀ n, ∀ a ∈ F n, @alphaMixCoef Ω m0 μ (fieldSigma X {a})
      (fieldSigma X ↑(farSet (F n) (m n) a)) ≤ ε₁ n)
    (hblock : ∀ n, ∀ a ∈ F n, ∀ b ∈ F n, 3 * m n + 1 + 1 ≤ distInf a b →
      @alphaMixCoef Ω m0 μ (fieldSigma X ↑(nearSet (F n) (m n) a))
        (fieldSigma X ↑(nearSet (F n) (m n) b)) ≤ ψ n (distInf a b - 2 * m n))
    (hr1 : Tendsto (fun n => ((F n).card : ℝ) * ε₁ n / σ n) atTop (𝓝 0))
    (hr2 : Tendsto (fun n => ((F n).card : ℝ) * (2 * m n + 1) ^ 2 / σ n ^ 3) atTop (𝓝 0))
    (hr3 : Tendsto (fun n => ((F n).card : ℝ) * (2 * m n + 1) ^ 4 / σ n ^ 4) atTop (𝓝 0))
    (hr4 : Tendsto (fun n => ((F n).card : ℝ) * tailT γ (m n) / σ n ^ 2) atTop (𝓝 0))
    (hr5 : Tendsto (fun n => ((F n).card : ℝ) * (2 * m n + 1) ^ 4 * tailT (ψ n) (m n)
      / σ n ^ 4) atTop (𝓝 0))
    (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ) = μ.map (fun ω => ∑ a ∈ F n, X a ω / σ n)) :
    Tendsto ν atTop
      (𝓝 (⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) :=
  tendsto_gaussian_of_lattice_localised_of_var hC0 hXm hXb hXc hγ0 hγsum hcov1 F σ hσ hvar m
    hfar (fun n => abs_var_V_le_loc hC0 hXm hXb hγ0 hγsum hcov1 (hψ0 n) (hψsum n) (F n) (m n)
      (hσ n) (hblock n)) hr1 hr2 hr3 hr4 hr5 ν hν

/-- **Corollary 3.6 with pair coefficients** (Lemma 3.5): the same central limit theorem when
the far-pair covariances are controlled by the mixing of two-site sets. -/
theorem tendsto_gaussian_of_lattice_localised_pair
    (hC0 : 0 ≤ C) (hXm : ∀ a, Measurable (X a))
    (hXb : ∀ a ω, |X a ω| ≤ C) (hXc : ∀ a, ∫ ω, X a ω ∂μ = 0)
    {γ : ℕ → ℝ} (hγ0 : ∀ k, 0 ≤ γ k)
    (hγsum : Summable (fun k : ℕ => (k : ℝ) * γ k))
    (hcov1 : ∀ a b, a ≠ b → |∫ ω, X a ω * X b ω ∂μ| ≤ γ (distInf a b))
    (F : ℕ → Finset (ℤ × ℤ)) (σ : ℕ → ℝ) (hσ : ∀ n, 0 < σ n)
    (hvar : ∀ n, ∫ ω, (∑ a ∈ F n, X a ω) ^ 2 ∂μ = σ n ^ 2)
    (m : ℕ → ℕ) {ψ : ℕ → ℕ → ℝ} (hψ0 : ∀ n k, 0 ≤ ψ n k)
    (hψsum : ∀ n, Summable (fun k : ℕ => (k : ℝ) * ψ n k))
    {ε₁ : ℕ → ℝ}
    (hfar : ∀ n, ∀ a ∈ F n, @alphaMixCoef Ω m0 μ (fieldSigma X {a})
      (fieldSigma X ↑(farSet (F n) (m n) a)) ≤ ε₁ n)
    (hpair : ∀ n, ∀ a ∈ F n, ∀ b ∈ nearSet (F n) (m n) a, ∀ a' ∈ F n,
      ∀ b' ∈ nearSet (F n) (m n) a', 3 * m n + 1 + 1 ≤ distInf a a' →
      @alphaMixCoef Ω m0 μ (fieldSigma X {a, b}) (fieldSigma X {a', b'})
        ≤ ψ n (distInf a a' - 2 * m n))
    (hr1 : Tendsto (fun n => ((F n).card : ℝ) * ε₁ n / σ n) atTop (𝓝 0))
    (hr2 : Tendsto (fun n => ((F n).card : ℝ) * (2 * m n + 1) ^ 2 / σ n ^ 3) atTop (𝓝 0))
    (hr3 : Tendsto (fun n => ((F n).card : ℝ) * (2 * m n + 1) ^ 4 / σ n ^ 4) atTop (𝓝 0))
    (hr4 : Tendsto (fun n => ((F n).card : ℝ) * tailT γ (m n) / σ n ^ 2) atTop (𝓝 0))
    (hr5 : Tendsto (fun n => ((F n).card : ℝ) * (2 * m n + 1) ^ 4 * tailT (ψ n) (m n)
      / σ n ^ 4) atTop (𝓝 0))
    (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ) = μ.map (fun ω => ∑ a ∈ F n, X a ω / σ n)) :
    Tendsto ν atTop
      (𝓝 (⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) :=
  tendsto_gaussian_of_lattice_localised_of_var hC0 hXm hXb hXc hγ0 hγsum hcov1 F σ hσ hvar m
    hfar (fun n => abs_var_V_le_pair hC0 hXm hXb hγ0 hγsum hcov1 (hψ0 n) (hψsum n) (F n) (m n)
      (hσ n) (hpair n)) hr1 hr2 hr3 hr4 hr5 ν hν

end Localised
end SteinGate
