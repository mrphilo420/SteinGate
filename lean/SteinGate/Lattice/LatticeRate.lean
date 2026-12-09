/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Explicit lattice local-CLT rate from blocking data

This file bridges the **master blocking bound** `norm_steinDefect_map_le`
(lean/SteinGate/BlockingCLT.lean) with the **explicit cubic lattice endpoint**
`Stein.latticeMass_sub_gaussianDensity_le_explicit_cubic`
(lean/SteinGate/BerryEsseen.lean), substituting the three generic blocking constants

* `M  = ∑_{a∈A} 16 · CY a · α_mix(mM a, mN a)`   (the mixing/defect constant, `A₃`)
* `b₁ = ∫ |1 − ∑_{a∈A} Y a · T a| dμ`            (the variance-defect, `A₁`)
* `b₂ = ∑_{a∈A} ∫ |Y a| · (T a)² dμ`              (the cubic Taylor weight, `A₂`)

into the closed-form local-CLT deviation bound.  The blocking bound's RHS
`|s|·b₁ + (s²/2)·b₂ + M` is *exactly* the symmetric polynomial defect envelope
`M + b₁·|s| + (b₂/2)·s²` consumed by the cubic endpoint, so the substitution is
purely a rearrangement plus the three nonnegativity facts.

The output `latticeMass_sub_gaussianDensity_le_blocking` is the first
specialization step toward an explicit finite-sample lattice rate: it remains
generic in the index type `ι` and the probability space `Ω`; the `Z2`-specific
closed forms for `(M, b₁, b₂)` (in terms of `|F|`, the block radius `m`, the
normalizer `σ`, and the mixing profile `φ`) are bounded separately in
`lean/SteinGate/LatticeCLT.lean` (`abs_one_sub_integral_V_le`, `sum_integral_YT_sq_le`,
`sum_mix_le`).

The closing section "Honest asymptotic rate" formalizes the truncation-
optimization core (`cubic_tail_opt`) and records the exponent the *formalized*
constants actually support — `b₂ ≍ |F|^{-1/18}` (dominant), optimized rate
`≍ |F|^{-1/72}` (route-matching `b₂^{1/3}` choice: `|F|^{-1/54}`) — which is
weaker than, and supersedes, the research-plan target `|F|^{-5/27}` (the latter
assumed a `b₂ ≍ |F|^{-5/9}` scaling these constants do not exhibit). See that
section's banner for the full accounting.
-/
import Mathlib
import SteinGate.Compatibility
import SteinGate.Lattice.BlockingCLT
import SteinGate.Lattice.BerryEsseen
import SteinGate.Lattice.LatticeCLT

namespace SteinGate

open MeasureTheory Complex Finset

/-- **L¹ defect controlled by mean defect plus root-variance.**
For a bounded random variable `V` on a probability space, the L¹ deviation of `V`
from `1` is bounded by the absolute *mean* defect `|1 − E[V]|` plus the standard
deviation `√(E[V²] − E[V]²)`:

    ∫ |1 − V| dμ ≤ |1 − E[V]| + √(E[V²] − E[V]²).

This is the keystone connecting the master blocking bound's L¹ defect constant
`b₁ = ∫|1 − ∑ Y·T|` to the `Z2` lattice estimates, which control the *mean* defect
(`abs_one_sub_integral_V_le`) and the *variance* (`abs_var_V_le`) separately.
The proof is the triangle inequality `|1−V| ≤ |1−E[V]| + |E[V]−V|` followed by
Jensen (`x ↦ x²` convex) giving `E|E[V]−V| ≤ √E[(E[V]−V)²] = √Var[V]`. -/
lemma integral_abs_one_sub_le_sqrt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Ω → ℝ} {D : ℝ} (hVm : Measurable V) (hVb : ∀ ω, |V ω| ≤ D) :
    ∫ ω, |1 - V ω| ∂μ
      ≤ |1 - ∫ ω, V ω ∂μ|
        + Real.sqrt ((∫ ω, V ω ^ 2 ∂μ) - (∫ ω, V ω ∂μ) ^ 2) := by
  set c : ℝ := ∫ ω, V ω ∂μ with hc
  -- Integrability facts from boundedness.
  have hVi : Integrable V μ :=
    Integrable.mono' (integrable_const D) hVm.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hVb ω)
  have hV2i : Integrable (fun ω => V ω ^ 2) μ :=
    Integrable.mono' (integrable_const (D ^ 2)) (hVm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hVb ω) 2)
  have hgi : Integrable (fun ω => |c - V ω|) μ := ((integrable_const c).sub hVi).abs
  have hgsqi : Integrable (fun ω => |c - V ω| ^ 2) μ := by
    refine Integrable.mono' (integrable_const ((|c| + D) ^ 2))
      ((measurable_const.sub hVm).abs.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    exact (abs_sub _ _).trans (by linarith [hVb ω])
  -- Triangle inequality, integrated.
  have hstep1 : ∫ ω, |1 - V ω| ∂μ ≤ |1 - c| + ∫ ω, |c - V ω| ∂μ := by
    have hpt : ∀ ω, |1 - V ω| ≤ |1 - c| + |c - V ω| := fun ω => by
      have h : 1 - V ω = (1 - c) + (c - V ω) := by ring
      rw [h]; exact abs_add_le _ _
    calc ∫ ω, |1 - V ω| ∂μ
        ≤ ∫ ω, (|1 - c| + |c - V ω|) ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun ω => abs_nonneg _)
            ((integrable_const _).add hgi) (ae_of_all _ hpt)
      _ = |1 - c| + ∫ ω, |c - V ω| ∂μ := by
          rw [integral_add (integrable_const _) hgi]; simp
  -- Jensen: `(∫|c−V|)² ≤ ∫(c−V)²`.
  have hJensen : (∫ ω, |c - V ω| ∂μ) ^ 2 ≤ ∫ ω, (c - V ω) ^ 2 ∂μ := by
    have h := (Even.convexOn_pow even_two).map_integral_le
      (g := fun x : ℝ => x ^ 2) (f := fun ω => |c - V ω|)
      ((continuous_pow 2).continuousOn) isClosed_univ
      (ae_of_all _ fun ω => Set.mem_univ _) hgi hgsqi
    simpa only [sq_abs] using h
  -- Variance identity `∫(c−V)² = ∫V² − c²` (term-mode to dodge `rw`/η issues).
  have hvar : ∫ ω, (c - V ω) ^ 2 ∂μ = (∫ ω, V ω ^ 2 ∂μ) - c ^ 2 := by
    have hg2 : Integrable (fun ω => -(2 * c) * V ω + c ^ 2) μ :=
      (hVi.const_mul (-(2 * c))).add (integrable_const (c ^ 2))
    calc ∫ ω, (c - V ω) ^ 2 ∂μ
        = ∫ ω, (V ω ^ 2 + (-(2 * c) * V ω + c ^ 2)) ∂μ := by
          refine integral_congr_ae ?_; filter_upwards with ω; ring
      _ = (∫ ω, V ω ^ 2 ∂μ) + ∫ ω, (-(2 * c) * V ω + c ^ 2) ∂μ := integral_add hV2i hg2
      _ = (∫ ω, V ω ^ 2 ∂μ) + ((-(2 * c)) * (∫ ω, V ω ∂μ) + c ^ 2) := by
          rw [integral_add (hVi.const_mul (-(2 * c))) (integrable_const (c ^ 2)),
            integral_const_mul, integral_const]
          simp
      _ = (∫ ω, V ω ^ 2 ∂μ) - c ^ 2 := by rw [← hc]; ring
  -- Assemble: `∫|c−V| ≤ √(∫(c−V)²) = √(∫V² − c²)`.
  have hroot : ∫ ω, |c - V ω| ∂μ ≤ Real.sqrt ((∫ ω, V ω ^ 2 ∂μ) - c ^ 2) := by
    rw [← hvar]
    exact (Real.le_sqrt (integral_nonneg fun ω => abs_nonneg _)
      (integral_nonneg fun ω => sq_nonneg _)).mpr hJensen
  calc ∫ ω, |1 - V ω| ∂μ
      ≤ |1 - c| + ∫ ω, |c - V ω| ∂μ := hstep1
    _ ≤ |1 - c| + Real.sqrt ((∫ ω, V ω ^ 2 ∂μ) - c ^ 2) := by linarith [hroot]

/-- **Explicit lattice local-CLT rate from blocking data.**
For a blocking decomposition `S = ∑_{a∈A} Y a` of an integer-supported, bounded,
centered family with mixing control, the pushforward law `μ.map S` satisfies the
explicit cubic local-CLT bound

    |（μ∘S⁻¹){m} − φ(m)|
      ≤ (1/2π)·( M·π² + (b₁/3)·π³ + (b₂/12)·π⁴ ) + (1/π²)·e^{−π²/2},

with the three blocking constants `M, b₁, b₂` as above.  The hypotheses are those
of `norm_steinDefect_map_le` plus the two facts that make `μ.map S` an integer
lattice law of finite first moment (`hlat`, `hL1`). -/
theorem latticeMass_sub_gaussianDensity_le_blocking
    {Ω ι : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Finset ι) (Y T : ι → Ω → ℝ)
    (mM mN : ι → MeasurableSpace Ω)
    (hmM : ∀ a, mM a ≤ m0) (hmN : ∀ a, mN a ≤ m0)
    (hYloc : ∀ a, @Measurable Ω ℝ (mM a) _ (Y a))
    (hRloc : ∀ a, @Measurable Ω ℝ (mN a) _ (fun ω => (∑ b ∈ A, Y b ω) - T a ω))
    (hTm : ∀ a, Measurable (T a))
    {CY CT : ι → ℝ}
    (hYb : ∀ a ω, |Y a ω| ≤ CY a) (hTb : ∀ a ω, |T a ω| ≤ CT a)
    (hCY0 : ∀ a, 0 ≤ CY a)
    (hcent : ∀ a, ∫ ω, Y a ω ∂μ = 0)
    (hlat : IsLatticeMeasure (μ.map (fun ω => ∑ a ∈ A, Y a ω)))
    (hL1 : MemLp id 1 (μ.map (fun ω => ∑ a ∈ A, Y a ω)))
    (m : ℤ) :
    |(μ.map (fun ω => ∑ a ∈ A, Y a ω)).real {(m : ℝ)}
        - (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(m : ℝ) ^ 2 / 2)|
      ≤ (1 / (2 * Real.pi))
          * ((∑ a ∈ A, 16 * CY a * alphaMixCoef μ (mM a) (mN a)) * Real.pi ^ 2
            + (∫ ω, |1 - ∑ a ∈ A, Y a ω * T a ω| ∂μ) / 3 * Real.pi ^ 3
            + (∑ a ∈ A, ∫ ω, |Y a ω| * T a ω ^ 2 ∂μ) / 12 * Real.pi ^ 4)
        + (1 / Real.pi ^ 2) * Real.exp (-Real.pi ^ 2 / 2) := by
  have hYm : ∀ a, Measurable (Y a) := fun a =>
    @Measurable.mono Ω ℝ (mM a) m0 _ _ (Y a) (hYloc a) (hmM a) le_rfl
  have hSm : Measurable (fun ω => ∑ a ∈ A, Y a ω) :=
    Finset.measurable_sum A fun a _ => hYm a
  haveI : IsProbabilityMeasure (μ.map (fun ω => ∑ a ∈ A, Y a ω)) :=
    Measure.isProbabilityMeasure_map hSm.aemeasurable
  -- The three blocking constants are nonnegative.
  have hMnn : 0 ≤ ∑ a ∈ A, 16 * CY a * alphaMixCoef μ (mM a) (mN a) := by
    refine Finset.sum_nonneg fun a _ => ?_
    exact mul_nonneg (mul_nonneg (by norm_num) (hCY0 a))
      (@alphaMixCoef_nonneg Ω m0 μ inferInstance (mM a) (mN a))
  have hb1nn : 0 ≤ ∫ ω, |1 - ∑ a ∈ A, Y a ω * T a ω| ∂μ :=
    integral_nonneg fun ω => abs_nonneg _
  have hb2nn : 0 ≤ ∑ a ∈ A, ∫ ω, |Y a ω| * T a ω ^ 2 ∂μ :=
    Finset.sum_nonneg fun a _ =>
      integral_nonneg fun ω => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  -- The blocking bound supplies the symmetric cubic defect envelope (after a
  -- commutative rearrangement of its RHS).
  have hpoly : ∀ s : ℝ,
      ‖steinDefect (μ.map (fun ω => ∑ a ∈ A, Y a ω)) s‖
        ≤ (∑ a ∈ A, 16 * CY a * alphaMixCoef μ (mM a) (mN a))
          + (∫ ω, |1 - ∑ a ∈ A, Y a ω * T a ω| ∂μ) * |s|
          + (∑ a ∈ A, ∫ ω, |Y a ω| * T a ω ^ 2 ∂μ) / 2 * s ^ 2 := fun s =>
    le_of_le_of_eq
      (norm_steinDefect_map_le A Y T mM mN hmM hmN hYloc hRloc hTm hYb hTb hCY0 hcent s)
      (by ring)
  exact latticeMass_sub_gaussianDensity_le_explicit_cubic
    (μ.map (fun ω => ∑ a ∈ A, Y a ω)) hlat hL1 hMnn hb1nn hb2nn hpoly m

/-- **General-`σ²` explicit rate from a standardized Stein-defect bound.**
For an integer-supported probability law `ν` (the law of the integer field sum `W`)
whose *standardized* law `ν.map(σ⁻¹·)` (the law of `W/σ`) has a symmetric cubic
Stein-defect envelope `‖steinDefect(ν∘(σ⁻¹·)⁻¹) s‖ ≤ M + b₁|s| + (b₂/2)s²`, the
point-mass/`N(0,σ²)`-density deviation is controlled in closed form:

    |ν{m} − σ⁻¹(√2π)⁻¹e^{−m²/2σ²}|
      ≤ (1/2π)·(Mσ·π² + (b₁σ²/3)·π³ + (b₂σ³/12)·π⁴) + (1/(σ²π²))·e^{−σ²π²/2}.

This is the general-`σ` companion of `latticeMass_sub_gaussianDensity_le_blocking`:
it feeds the standardized cubic CF-distance bound (`charFun_sub_gaussian_le_cubic_symm`
for `ν.map(σ⁻¹·)`) into the rescaled cubic endpoint
`latticeMass_sub_gaussianDensity_le_explicit_cubic_sigma`. The caller obtains the
hypothesis `hpoly` from `norm_steinDefect_map_le` after identifying
`ν.map(σ⁻¹·)` with the blocking pushforward `μ.map(∑ Y_a)`. -/
theorem latticeMass_sub_gaussianDensity_le_blocking_sigma
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hlat : IsLatticeMeasure ν)
    {σ : ℝ} (hσ : 0 < σ) (hL1 : MemLp id 1 (ν.map (fun x => σ⁻¹ * x)))
    {M b₁ b₂ : ℝ} (hM : 0 ≤ M) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hpoly : ∀ s : ℝ, ‖steinDefect (ν.map (fun x => σ⁻¹ * x)) s‖
        ≤ M + b₁ * |s| + b₂ / 2 * s ^ 2) (m : ℤ) :
    |ν.real {(m : ℝ)} - σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(m : ℝ) ^ 2 / (2 * σ ^ 2))|
      ≤ (1 / (2 * Real.pi))
          * (M * σ * Real.pi ^ 2 + b₁ * σ ^ 2 / 3 * Real.pi ^ 3 + b₂ * σ ^ 3 / 12 * Real.pi ^ 4)
        + (1 / (σ ^ 2 * Real.pi ^ 2)) * Real.exp (-(σ ^ 2 * Real.pi ^ 2) / 2) := by
  haveI : IsProbabilityMeasure (ν.map (fun x => σ⁻¹ * x)) :=
    Measure.isProbabilityMeasure_map (measurable_id.const_mul σ⁻¹).aemeasurable
  exact latticeMass_sub_gaussianDensity_le_explicit_cubic_sigma ν hlat hσ hM hb₁ hb₂
    (fun u => charFun_sub_gaussian_le_cubic_symm hL1 hM hb₁ hb₂ hpoly u) m


open MeasureTheory Filter Topology

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : (ℤ × ℤ) → Ω → ℝ} {C : ℝ} {φ : ℕ → ℝ}

/-- **Closed-form L¹ bias bound (`b₁`) for the `Z2` blocking decomposition.**
For the normalized neighborhood blocking variable
`V = ∑_{a∈F} (X_a/σ)·(∑_{b∈near(a)} X_b/σ)`, the master blocking bound's L¹ defect
`∫|1 − V|` is controlled by the mean-defect estimate `abs_one_sub_integral_V_le`
plus the root-variance estimate `√(abs_var_V_le)`:

    ∫ |1 − V| dμ ≤ 32·C²·|F|·tailT(m)/σ²
                  + √( |F|·((2m+1)²C²/σ²)²·(2(6m+3)² + 96·tailT(m)) ).

This realizes `b₁` (the `A₁` lattice constant) in closed form via the keystone
`integral_abs_one_sub_le_sqrt`; the first summand is `O(|F|·tailT(m)/σ²)` and the
second is `O(√|F|·(m²C²/σ²)·(m + √tailT(m)))`. -/
lemma integral_abs_one_sub_V_le
    (hC0 : 0 ≤ C) (hXm : ∀ a, Measurable (X a)) (hXb : ∀ a ω, |X a ω| ≤ C)
    (hXc : ∀ a, ∫ ω, X a ω ∂μ = 0)
    (hφ0 : ∀ k, 0 ≤ φ k) (hφsum : Summable (fun k : ℕ => (k : ℝ) * φ k))
    (hmix : ∀ (k : ℕ) (P Q : Set (ℤ × ℤ)),
      (∀ p ∈ P, ∀ q ∈ Q, k ≤ distInf p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma X P) (fieldSigma X Q) ≤ φ k)
    (F : Finset (ℤ × ℤ)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv)
    (hvar : ∫ ω, (∑ a ∈ F, X a ω) ^ 2 ∂μ = σv ^ 2) :
    ∫ ω, |1 - ∑ a ∈ F, (X a ω / σv)
        * (∑ b ∈ nearSet F mrad a, X b ω / σv)| ∂μ
      ≤ 32 * C ^ 2 * F.card * tailT φ mrad / σv ^ 2
        + Real.sqrt (F.card * ((2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2) ^ 2
            * (2 * (6 * mrad + 3) ^ 2 + 96 * tailT φ mrad)) := by
  have hVm : Measurable (fun ω => ∑ a ∈ F, (X a ω / σv)
      * (∑ b ∈ nearSet F mrad a, X b ω / σv)) :=
    Finset.measurable_sum F fun a _ =>
      ((hXm a).div_const σv).mul
        (Finset.measurable_sum _ fun b _ => (hXm b).div_const σv)
  have hVb : ∀ ω, |∑ a ∈ F, (X a ω / σv)
      * (∑ b ∈ nearSet F mrad a, X b ω / σv)|
        ≤ F.card * ((2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2) := by
    intro ω
    calc |∑ a ∈ F, (X a ω / σv) * (∑ b ∈ nearSet F mrad a, X b ω / σv)|
        ≤ ∑ a ∈ F, |(X a ω / σv) * (∑ b ∈ nearSet F mrad a, X b ω / σv)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ F, (2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul]
          have h1 : |X a ω / σv| ≤ C / σv := by
            rw [abs_div, abs_of_pos hσ]; gcongr; exact hXb a ω
          calc |X a ω / σv| * |∑ b ∈ nearSet F mrad a, X b ω / σv|
              ≤ (C / σv) * ((2 * mrad + 1) ^ 2 * C / σv) :=
                mul_le_mul h1 (abs_nearSum_le hXb F mrad hσ a ω) (abs_nonneg _) (by positivity)
            _ = (2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2 := by field_simp
      _ = F.card * ((2 * mrad + 1) ^ 2 * C ^ 2 / σv ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  refine le_trans (integral_abs_one_sub_le_sqrt hVm hVb) ?_
  refine add_le_add ?_ (Real.sqrt_le_sqrt ?_)
  · exact abs_one_sub_integral_V_le hC0 hXm hXb hXc hφ0 hφsum hmix F mrad hσ hvar
  · exact le_trans (le_abs_self _)
      (abs_var_V_le hC0 hXm hXb hφ0 hφsum hmix F mrad hσ)


/-! ## Honest asymptotic rate — truncation optimization and the supported exponent

The lattice / `σ`-rescaled endpoints bound the local-CLT deviation by a
**band CF-distance integral + Gaussian period tail**.  To turn that into a
vanishing `|F|^{-γ}` rate one truncates the band at a point `T`, controls the
inner band by the cubic CF-distance bound and the outer band by a CF-*magnitude*
decay (the analogue of Lebowitz–Pittel–Ruelle–Speer 2016, Lemma 3.10), then
optimizes `T`.  The optimization core is a two-term tradeoff `A·T³ + B/T`,
recorded here as a self-contained, route-agnostic lemma.  (The CF-magnitude-decay
ingredient that realizes the truncated split is *not* part of the present
`α`-mixing + Stein framework; this section formalizes the optimization and the
exponent bookkeeping, which are correct independently of that ingredient.)

**On the exponent.**  With the project's scaling (`σ² = c₀·|F|`, `m ≍ |F|^{1/9}`,
exponential mixing) the *formalized* blocking constants are
`b₂ = A₂ ≍ |F|·m⁴/σ³ ≍ |F|^{-1/18}` (dominant; `Z2.sum_integral_YT_sq_le`),
`b₁ = A₁ ≍ |F|^{-1/6}`, and `M = A₃ ≍ |F|^{1/2}·e^{-cm}` (super-polynomially
small).  The optimized tradeoff with band-cubic coefficient `A ∝ b₂` and `O(1)`
tail gives rate `∝ b₂^{1/4} ≍ |F|^{-1/72}` (the route-matching `b₂^{1/3}` choice
gives `|F|^{-1/54}`).  This is the rate the formalized constants **actually**
support; it is weaker than the research-plan target `|F|^{-5/27}` (`research_04`),
whose derivation assumed `b₂ ≍ |F|^{-5/9}` — a scaling these constants do not
exhibit, and one already flagged internally (BE-S2-003).  The sharp LPRS rate
`O(1/Var) = |F|^{-1}` needs the Lee–Yang root structure (Lemma 3.10),
unavailable from `α`-mixing + Stein alone. -/

/-- **Truncation tradeoff, field-arithmetic core.**  If `T` balances the two terms
via `A·T⁴ = B`, the band-cubic-plus-tail bound collapses to a single doubled term
`A·T³ + B/T = 2·(A·T³)`.  Pure algebra (only `T ≠ 0`). -/
lemma cubic_tail_balanced {A B T : ℝ} (hT : T ≠ 0) (hbal : A * T ^ 4 = B) :
    A * T ^ 3 + B / T = 2 * (A * T ^ 3) := by
  rw [← hbal]
  field_simp
  ring

/-- **Truncation tradeoff, optimized value.**  For `A, B > 0`, the balance point
`T = (B/A)^{1/4}` makes `A·T⁴ = B`, giving the optimal-order value
`A·T³ + B/T = 2·A^{1/4}·B^{3/4}`.  (The exact minimizer `T = (B/3A)^{1/4}` gives
the slightly smaller `4·3^{-3/4}·A^{1/4}·B^{3/4}`; this clean balance is within a
constant factor and realizes the `b₂^{1/4}` rate.) -/
lemma cubic_tail_opt {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ T : ℝ, 0 < T ∧ A * T ^ 3 + B / T = 2 * A ^ ((1:ℝ)/4) * B ^ ((3:ℝ)/4) := by
  have hBA : (0:ℝ) < B / A := div_pos hB hA
  set T : ℝ := (B / A) ^ ((1:ℝ)/4) with hT_def
  have hTpos : 0 < T := Real.rpow_pos_of_pos hBA _
  refine ⟨T, hTpos, ?_⟩
  -- `T⁴ = B/A`, hence `A·T⁴ = B`.
  have hT4 : T ^ 4 = B / A := by
    rw [hT_def, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hBA.le]
    norm_num
  have hbal : A * T ^ 4 = B := by
    rw [hT4]; field_simp
  rw [cubic_tail_balanced hTpos.ne' hbal]
  -- `2·A·T³ = 2·A^{1/4}·B^{3/4}` via raising the inner factors to the 4th power.
  have hAT3 : A * T ^ 3 = A ^ ((1:ℝ)/4) * B ^ ((3:ℝ)/4) := by
    have hL : 0 ≤ A * T ^ 3 := by positivity
    have hR : 0 ≤ A ^ ((1:ℝ)/4) * B ^ ((3:ℝ)/4) := by positivity
    refine (pow_left_inj₀ hL hR (by norm_num : (4:ℕ) ≠ 0)).mp ?_
    -- `(A·T³)⁴ = A⁴·(T⁴)³ = A⁴·(B/A)³ = A·B³`.
    have he1 : (A * T ^ 3) ^ 4 = A * B ^ 3 := by
      have hrw : (A * T ^ 3) ^ 4 = A ^ 4 * (T ^ 4) ^ 3 := by ring
      rw [hrw, hT4]; field_simp
    -- `(A^{1/4}·B^{3/4})⁴ = ((A·B³)^{1/4})⁴ = A·B³`.
    have hcomb : A ^ ((1:ℝ)/4) * B ^ ((3:ℝ)/4) = (A * B ^ 3) ^ ((1:ℝ)/4) := by
      rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_natCast B 3,
        ← Real.rpow_mul hB.le]
      norm_num
    have he2 : (A ^ ((1:ℝ)/4) * B ^ ((3:ℝ)/4)) ^ 4 = A * B ^ 3 := by
      rw [hcomb, ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ A * B ^ 3)]
      norm_num
    rw [he1, he2]
  rw [hAT3]; ring

/-- **Honest rate vanishes.**  With band-cubic coefficient `A n` (proportional to
the dominant blocking constant `b₂ n`) tending to `0` — exactly the existing
qualitative condition `hr2` of `Z2.tendsto_gaussian_of_lattice_mixing`
(`|F|·(2m+1)⁴/σ³ → 0`) — the optimized truncation rate `2·(A n)^{1/4}·B^{3/4}`
tends to `0`.  This is the honest finite-sample rate the formalized constants
deliver (with `A ∝ b₂ ≍ |F|^{-1/18}`, rate `≍ |F|^{-1/72}`). -/
lemma honestRate_tendsto_zero {A : ℕ → ℝ} {B : ℝ}
    (hA : Filter.Tendsto A Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => 2 * A n ^ ((1:ℝ)/4) * B ^ ((3:ℝ)/4))
      Filter.atTop (nhds 0) := by
  have hcont : Filter.Tendsto (fun x : ℝ => x ^ ((1:ℝ)/4)) (nhds 0) (nhds 0) := by
    have h := (Real.continuousAt_rpow_const 0 ((1:ℝ)/4) (Or.inr (by norm_num))).tendsto
    simpa [Real.zero_rpow (by norm_num : (1:ℝ)/4 ≠ 0)] using h
  have h1 : Filter.Tendsto (fun n => A n ^ ((1:ℝ)/4)) Filter.atTop (nhds 0) :=
    hcont.comp hA
  simpa using (h1.const_mul (2:ℝ)).mul_const (B ^ ((3:ℝ)/4))

/-- **Exponent bookkeeping (honest rate).**  Under `σ² ≍ |F|` and `m ≍ |F|^{1/9}`,
the dominant blocking constant scales as `b₂ ≍ |F|^{e}` with the exponent
`e = 1 + 4/9 − 3/2 = −1/18`, so the optimized rate `b₂^{1/4}` has exponent
`−1/72` and the route-matching `b₂^{1/3}` choice gives `−1/54`.  These rationals
are locked here (contrast the research-plan `−5/27`, unsupported by these
constants). -/
lemma honest_rate_exponents :
    (1 + 4 / 9 - 3 / 2 : ℚ) = -1 / 18 ∧
      (-1 / 18 * (1 / 4) : ℚ) = -1 / 72 ∧ (-1 / 18 * (1 / 3) : ℚ) = -1 / 54 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

end SteinGate
