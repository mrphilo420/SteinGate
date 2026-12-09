/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Infill-increasing α-mixing CLT — Karácsony Theorem 1 via cube aggregation

This file closes the **general α-mixing case of obligation #1 (H-CLT)** to the same
mechanism-level standard as the other interface obligations: the blocking + aggregation
engine is kernel-proved; what remains user-side are the concrete rate/variance inputs.

## The route (Karácsony 2006 Thm 1 / Karácsony–Filzmoser 2010, JSPI 140, § 3)

The infill-increasing sampling scheme observes a random field at the `Λₙ`-lattice points
of a growing domain `Tₙ` — both the domain and the in-cube point count grow.  The proof
template of Karácsony–Filzmoser (2010, proof of Theorem 1) reduces this to a *non-infill*
CLT: *"Divide `Tₙ` into d-dimensional unit cubes … let `Vₙ(k)` be the arithmetical mean of
the variables having indices in the k-th unit cube … we shall apply Theorem B to `Vₙ(k)`,
i.e. we shall use a non-infill form of that theorem."*  Crucially the aggregated sum is
**pointwise equal** to the infill sum, so no distributional transfer is needed — only the
hypotheses (boundedness, centering, measurability, α-mixing) must be transported to the
aggregated field.

## Contents

* **Part 1 — `tendsto_gaussian_of_lattice_mixing_array`**: the triangular-array
  generalization of `tendsto_gaussian_of_lattice_mixing` (LatticeCLT.lean).  The per-site
  field `X n a` and its uniform bound `C n` may now depend on the stage `n` (Karácsony's
  `Mₙ`-growth setting, condition (17) of Fazekas–Chuprunov 2004 Theorem 2.1); the four
  rate conditions absorb `C n`.  The proof is the same instantiation of the abstract
  Stein blocking engine `tendsto_gaussian_of_blocking` (BlockingCLT.lean), which is
  already triangular-array-shaped.
* **Part 2 — cube aggregation**: `cubeIndex` (unit-cube index of a plane point),
  `cubeAgg` (per-cube block sum), the fiberwise sum identity, and the transfer lemmas —
  boundedness (`abs_cubeAgg_le`), centering (`integral_cubeAgg`), σ-algebra domination
  (`fieldSigma_cubeAgg_le`), the floor-geometry separation bound
  (`dist_ge_of_cubeIndex_far`: cube separation `k` ⟹ site distance `≥ k − 1`), and the
  α-mixing transfer (`cubeAgg_mixing_transfer`) with the shifted rate `ψ(k − 1)`.
* **Part 3 — `infillCLT_mixing`**: the capstone.  For a triangular array of bounded,
  centered, α-mixing per-site observables on the plane with at most `N n` sites per unit
  cube, the normalized infill sum `(∑_{t ∈ Dₙ} ξₙ(t))/√(varSqₙ)` converges in
  distribution to `N(0,1)`, **in exactly the `TendstoInDistribution` shape of the
  `InfillIncreasingDomain.clt` field** (Integrability.lean) — so it discharges the
  α-mixing case of the keystone obligation the way `infillCLT_iid` discharges the iid
  case.

## What stays user-side

The four rate conditions (block radii vs. cube count vs. variance growth — Karácsony's
(3.1)/(7)/(17)) and the variance identity `∫(∑ξ)² = varSq n` are explicit, checkable
hypotheses, exactly as in the fixed-field lattice CLT.  This mirrors the division of
labor in `tendsto_gaussian_of_lattice_mixing` and the other interface closures
(`MixingBootstrap`, `RomanoWolf`): mechanism in the kernel, instance arithmetic at the
application site.

## References

Z. Karácsony, *A central limit theorem for mixing random fields*, Miskolc Math. Notes 7
(2006); Z. Karácsony & P. Filzmoser, *Asymptotic normality of kernel type regression
estimators for random fields*, J. Statist. Plann. Inference 140 (2010) 872–886, § 3;
I. Fazekas & A. Chuprunov, *A central limit theorem for random fields*, Acta Math. Acad.
Paedagog. Nyházi. 20 (2004) 93–104, Theorem 2.1 (the non-infill engine, quoted as
Theorem B in the 2010 paper); E. Bolthausen (1982) (the Stein blocking route the engine
formalizes).
-/
import Mathlib
import SteinGate.Compatibility
import SteinGate.Lattice.LatticeCLT
import SteinGate.Lattice.Integrability
import SteinGate.Lattice.BoundedFunctoriality

namespace SteinGate

open MeasureTheory Filter Topology

variable {Ω : Type*}

/-! ## Part 1 — the triangular-array lattice mixing CLT -/

/-- **The triangular-array lattice CLT** (Fazekas–Chuprunov 2004 Theorem 2.1 /
Karácsony 2006 engine, on ℤ²): a per-stage centered field `X n` on the integer lattice,
uniformly bounded by a stage-dependent constant `C n` (Karácsony's `Mₙ`), α-mixing with
a stage-uniform summable weight `φ`, satisfies the CLT along any site sequence `F n`
with exact normalization `σₙ² = Var(∑_{F n} X n)` and block radii `m n` meeting the four
rate conditions — which now carry `C n` inside (the analogue of growth condition (17) of
Fazekas–Chuprunov 2004).  Generalizes `tendsto_gaussian_of_lattice_mixing` (the `C n`
constant case); the abstract Stein blocking engine `tendsto_gaussian_of_blocking` is
already triangular-array-shaped, so the proof is the same instantiation with the stage
threaded through. -/
theorem tendsto_gaussian_of_lattice_mixing_array
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → (ℤ × ℤ) → Ω → ℝ) {C : ℕ → ℝ} (hC0 : ∀ n, 0 ≤ C n)
    (hXm : ∀ n a, Measurable (X n a)) (hXb : ∀ n a ω, |X n a ω| ≤ C n)
    (hXc : ∀ n a, ∫ ω, X n a ω ∂μ = 0)
    {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k : ℝ) * φ k))
    (hmix : ∀ (n : ℕ) (k : ℕ) (P Q : Set (ℤ × ℤ)),
      (∀ p ∈ P, ∀ q ∈ Q, k ≤ distInf p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma (X n) P) (fieldSigma (X n) Q) ≤ φ k)
    (F : ℕ → Finset (ℤ × ℤ)) (σ : ℕ → ℝ) (hσ : ∀ n, 0 < σ n)
    (hvar : ∀ n, ∫ ω, (∑ a ∈ F n, X n a ω) ^ 2 ∂μ = σ n ^ 2)
    (m : ℕ → ℕ)
    (hr3 : Tendsto (fun n => 16 * C n * ((F n).card : ℝ) * φ (m n + 1) / σ n)
      atTop (𝓝 0))
    (hr2 : Tendsto (fun n => ((F n).card : ℝ)
        * (C n ^ 3 * (2 * m n + 1) ^ 4) / σ n ^ 3) atTop (𝓝 0))
    (hr1a : Tendsto (fun n => 32 * C n ^ 2 * ((F n).card : ℝ)
        * tailT φ (m n) / σ n ^ 2) atTop (𝓝 0))
    (hr1b : Tendsto (fun n => ((F n).card : ℝ)
        * ((2 * m n + 1) ^ 2 * C n ^ 2 / σ n ^ 2) ^ 2
        * (2 * (6 * m n + 3) ^ 2 + 96 * tailT φ (m n))) atTop (𝓝 0))
    (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ)
      = μ.map (fun ω => ∑ a ∈ F n, X n a ω / σ n)) :
    Tendsto ν atTop
      (𝓝 (⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ :
        ProbabilityMeasure ℝ)) := by
  -- instantiate the abstract blocking CLT, stage-threaded
  apply tendsto_gaussian_of_blocking F
    (fun n a ω => X n a ω / σ n)
    (fun n a ω => ∑ b ∈ nearSet (F n) (m n) a, X n b ω / σ n)
    (fun n a => fieldSigma (X n) {a})
    (fun n a => fieldSigma (X n) ↑(farSet (F n) (m n) a))
    (fun n a => fieldSigma_le (X n) (hXm n) _)
    (fun n a => fieldSigma_le (X n) (hXm n) _)
    (fun n a => (measurable_fieldSigma_apply (X n) (Set.mem_singleton a)).div_const _)
    ?hRloc ?hTm (CY := fun n a => C n / σ n)
    (CT := fun n a => (2 * m n + 1) ^ 2 * C n / σ n)
    ?hYb ?hTb ?hCY0 ?hcent (Cmom := 1) ?hmom ν hν ?h1 ?h2 ?h3
  case hRloc =>
    intro n a
    have heq : (fun ω => (∑ b ∈ F n, X n b ω / σ n)
        - ∑ b ∈ nearSet (F n) (m n) a, X n b ω / σ n)
        = fun ω => (∑ b ∈ farSet (F n) (m n) a, X n b ω) / σ n := by
      funext ω
      have hsplit := Finset.sum_filter_add_sum_filter_not (F n)
        (fun b => m n + 1 ≤ distInf a b) (fun b => X n b ω / σ n)
      rw [Finset.sum_div]
      rw [farSet] at *
      rw [nearSet]
      linarith
    rw [heq]
    exact (measurable_fieldSigma_sum (X n) (farSet (F n) (m n) a)
      (le_refl _)).div_const _
  case hTm =>
    intro n a
    exact Finset.measurable_sum _ fun b _ => (hXm n b).div_const _
  case hYb =>
    intro n a ω
    rw [abs_div, abs_of_pos (hσ n)]
    exact (div_le_div_iff_of_pos_right (hσ n)).mpr (hXb n a ω)
  case hTb =>
    intro n a ω
    exact abs_nearSum_le (hXb n) (F n) (m n) (hσ n) a ω
  case hCY0 =>
    intro n a
    exact div_nonneg (hC0 n) (hσ n).le
  case hcent =>
    intro n a
    rw [integral_div, hXc n a, zero_div]
  case hmom =>
    intro n
    -- E|S̄| ≤ (1 + E S̄²)/2 = 1
    have hSb : ∀ ω, |∑ a ∈ F n, X n a ω / σ n|
        ≤ (F n).card * (C n / σ n) := by
      intro ω
      calc |∑ a ∈ F n, X n a ω / σ n|
          ≤ ∑ a ∈ F n, |X n a ω / σ n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ F n, C n / σ n := by
            apply Finset.sum_le_sum
            intro a _
            rw [abs_div, abs_of_pos (hσ n)]
            exact (div_le_div_iff_of_pos_right (hσ n)).mpr (hXb n a ω)
        _ = (F n).card * (C n / σ n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hSm : Measurable (fun ω => ∑ a ∈ F n, X n a ω / σ n) :=
      Finset.measurable_sum _ fun a _ => (hXm n a).div_const _
    have hSi : Integrable (fun ω => ∑ a ∈ F n, X n a ω / σ n) μ :=
      Integrable.mono' (integrable_const _) hSm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]
          exact hSb ω)
    have hSsqi : Integrable (fun ω => (∑ a ∈ F n, X n a ω / σ n) ^ 2) μ :=
      Integrable.mono' (integrable_const (((F n).card * (C n / σ n)) ^ 2))
        (hSm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          apply pow_le_pow_left₀ (abs_nonneg _) (hSb ω))
    have hSsq : ∫ ω, (∑ a ∈ F n, X n a ω / σ n) ^ 2 ∂μ = 1 := by
      have hdiv : ∀ ω, (∑ a ∈ F n, X n a ω / σ n) ^ 2
          = (∑ a ∈ F n, X n a ω) ^ 2 / σ n ^ 2 := by
        intro ω
        rw [← Finset.sum_div, div_pow]
      simp_rw [hdiv]
      rw [integral_div, hvar n]
      exact div_self (pow_ne_zero 2 (hσ n).ne')
    calc ∫ ω, |∑ a ∈ F n, X n a ω / σ n| ∂μ
        ≤ ∫ ω, (1 + (∑ a ∈ F n, X n a ω / σ n) ^ 2) / 2 ∂μ := by
          apply integral_mono hSi.abs
            (((integrable_const (1:ℝ)).add hSsqi).div_const 2)
          intro ω
          have h := sq_nonneg (|∑ a ∈ F n, X n a ω / σ n| - 1)
          have h2 : |∑ a ∈ F n, X n a ω / σ n| ^ 2
              = (∑ a ∈ F n, X n a ω / σ n) ^ 2 := sq_abs _
          dsimp only [Pi.add_apply]
          nlinarith [abs_nonneg (∑ a ∈ F n, X n a ω / σ n)]
      _ = 1 := by
          rw [integral_div, integral_add (integrable_const _) hSsqi,
            integral_const, hSsq]
          simp
  case h2 =>
    apply squeeze_zero
      (g := fun n => ((F n).card : ℝ)
        * (C n ^ 3 * (2 * m n + 1) ^ 4) / σ n ^ 3)
    · intro n
      apply Finset.sum_nonneg
      intro a _
      apply integral_nonneg
      intro ω
      exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
    · intro n
      exact sum_integral_YT_sq_le (hC0 n) (hXm n) (hXb n) (F n) (m n) (hσ n)
    · exact hr2
  case h3 =>
    apply squeeze_zero
      (g := fun n => 16 * C n * ((F n).card : ℝ) * φ (m n + 1) / σ n)
    · intro n
      apply Finset.sum_nonneg
      intro a _
      apply mul_nonneg
        (mul_nonneg (by norm_num) (div_nonneg (hC0 n) (hσ n).le))
      exact @alphaMixCoef_nonneg Ω m0 μ inferInstance _ _
    · intro n
      exact sum_mix_le (hC0 n) (hmix n) (F n) (m n) (hσ n)
    · exact hr3
  case h1 =>
    -- E|1 − ΣY_aT_a| → 0 via the L²→L¹ bridge
    set Z : ℕ → Ω → ℝ := fun n ω =>
      1 - ∑ a ∈ F n, (X n a ω / σ n)
        * (∑ b ∈ nearSet (F n) (m n) a, X n b ω / σ n) with hZ_def
    set Dn : ℕ → ℝ := fun n => (2 * m n + 1) ^ 2 * C n ^ 2 / σ n ^ 2
      with hDn_def
    have hWb : ∀ n a ω, |(X n a ω / σ n)
        * (∑ b ∈ nearSet (F n) (m n) a, X n b ω / σ n)| ≤ Dn n := by
      intro n a ω
      have h1 : |X n a ω / σ n| ≤ C n / σ n := by
        rw [abs_div, abs_of_pos (hσ n)]
        exact (div_le_div_iff_of_pos_right (hσ n)).mpr (hXb n a ω)
      have h2 := abs_nearSum_le (hXb n) (F n) (m n) (hσ n) a ω
      calc |(X n a ω / σ n) * (∑ b ∈ nearSet (F n) (m n) a, X n b ω / σ n)|
          = |X n a ω / σ n| * |∑ b ∈ nearSet (F n) (m n) a, X n b ω / σ n| :=
            abs_mul _ _
        _ ≤ (C n / σ n) * ((2 * m n + 1) ^ 2 * C n / σ n) := by
            apply mul_le_mul h1 h2 (abs_nonneg _)
              (div_nonneg (hC0 n) (hσ n).le)
        _ = Dn n := by
            rw [hDn_def]
            field_simp
    have hZb : ∀ n ω, |Z n ω| ≤ 1 + (F n).card * Dn n := by
      intro n ω
      rw [hZ_def]
      calc |1 - ∑ a ∈ F n, (X n a ω / σ n)
              * (∑ b ∈ nearSet (F n) (m n) a, X n b ω / σ n)|
          ≤ |(1:ℝ)| + |∑ a ∈ F n, (X n a ω / σ n)
              * (∑ b ∈ nearSet (F n) (m n) a, X n b ω / σ n)| := abs_sub _ _
        _ ≤ 1 + (F n).card * Dn n := by
            rw [abs_one]
            gcongr
            calc |∑ a ∈ F n, (X n a ω / σ n)
                  * (∑ b ∈ nearSet (F n) (m n) a, X n b ω / σ n)|
                ≤ ∑ a ∈ F n, |(X n a ω / σ n)
                  * (∑ b ∈ nearSet (F n) (m n) a, X n b ω / σ n)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _a ∈ F n, Dn n :=
                  Finset.sum_le_sum fun a _ => hWb n a ω
              _ = (F n).card * Dn n := by
                  rw [Finset.sum_const, nsmul_eq_mul]
    have hZm : ∀ n, Measurable (Z n) := by
      intro n
      rw [hZ_def]
      apply Measurable.sub measurable_const
      apply Finset.measurable_sum
      intro a _
      exact ((hXm n a).div_const _).mul
        (Finset.measurable_sum _ fun b _ => (hXm n b).div_const _)
    have hZi : ∀ n, Integrable (Z n) μ := fun n =>
      Integrable.mono' (integrable_const _) (hZm n).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]
          exact hZb n ω)
    have hZsqi : ∀ n, Integrable (fun ω => Z n ω ^ 2) μ := fun n =>
      Integrable.mono' (integrable_const ((1 + (F n).card * Dn n) ^ 2))
        ((hZm n).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          apply pow_le_pow_left₀ (abs_nonneg _) (hZb n ω))
    apply tendsto_integral_abs_of_sq Z hZi hZsqi
    -- E[Z²] = bias² + Var V → 0
    apply squeeze_zero
      (g := fun n => (32 * C n ^ 2 * ((F n).card : ℝ)
          * tailT φ (m n) / σ n ^ 2) ^ 2
        + ((F n).card : ℝ) * ((2 * m n + 1) ^ 2 * C n ^ 2 / σ n ^ 2) ^ 2
            * (2 * (6 * m n + 3) ^ 2 + 96 * tailT φ (m n)))
    · intro n
      exact integral_nonneg fun ω => sq_nonneg _
    · intro n
      -- the decomposition E[Z²] = (1 − E V)² + Var V
      set V : Ω → ℝ := fun ω => ∑ a ∈ F n, (X n a ω / σ n)
        * (∑ b ∈ nearSet (F n) (m n) a, X n b ω / σ n) with hV_def
      have hVm : Measurable V := by
        rw [hV_def]
        apply Finset.measurable_sum
        intro a _
        exact ((hXm n a).div_const _).mul
          (Finset.measurable_sum _ fun b _ => (hXm n b).div_const _)
      have hVb : ∀ ω, |V ω| ≤ (F n).card * Dn n := by
        intro ω
        rw [hV_def]
        calc |∑ a ∈ F n, (X n a ω / σ n)
              * (∑ b ∈ nearSet (F n) (m n) a, X n b ω / σ n)|
            ≤ ∑ a ∈ F n, |(X n a ω / σ n)
              * (∑ b ∈ nearSet (F n) (m n) a, X n b ω / σ n)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a ∈ F n, Dn n := Finset.sum_le_sum fun a _ => hWb n a ω
          _ = (F n).card * Dn n := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hVi : Integrable V μ :=
        Integrable.mono' (integrable_const _) hVm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs]
            exact hVb ω)
      have hVsqi : Integrable (fun ω => V ω ^ 2) μ :=
        Integrable.mono' (integrable_const (((F n).card * Dn n) ^ 2))
          (hVm.pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_pow]
            apply pow_le_pow_left₀ (abs_nonneg _) (hVb ω))
      have hexp : ∫ ω, Z n ω ^ 2 ∂μ
          = (1 - ∫ ω, V ω ∂μ) ^ 2
            + ((∫ ω, V ω ^ 2 ∂μ) - (∫ ω, V ω ∂μ) ^ 2) := by
        have hpt : ∀ ω, Z n ω ^ 2 = 1 - 2 * V ω + V ω ^ 2 := by
          intro ω
          rw [hZ_def, hV_def]
          dsimp only
          ring
        simp_rw [hpt]
        have hI1 : Integrable (fun ω => 1 - 2 * V ω) μ :=
          Integrable.mono' (integrable_const (1 + 2 * ((F n).card * Dn n)))
            (measurable_const.sub (hVm.const_mul 2)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω => by
              rw [Real.norm_eq_abs]
              have := hVb ω
              have := abs_le.mp this
              rw [abs_le]
              constructor <;> nlinarith [this.1, this.2])
        rw [integral_add hI1 hVsqi]
        rw [integral_sub (integrable_const _) (hVi.const_mul 2),
          integral_const, integral_const_mul]
        simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
        ring
      rw [hexp]
      have hbias := abs_one_sub_integral_V_le (hC0 n) (hXm n) (hXb n)
        (hXc n) hφ0 hφsum (hmix n) (F n) (m n) (hσ n) (hvar n)
      have hvarV := abs_var_V_le (hC0 n) (hXm n) (hXb n) hφ0 hφsum
        (hmix n) (F n) (m n) (hσ n)
      apply add_le_add
      · -- (1 − E V)² ≤ bias²
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        exact hbias
      · -- Var V ≤ rate term (the `C n` factor stays inside)
        calc (∫ ω, V ω ^ 2 ∂μ) - (∫ ω, V ω ∂μ) ^ 2
            ≤ |(∫ ω, V ω ^ 2 ∂μ) - (∫ ω, V ω ∂μ) ^ 2| := le_abs_self _
          _ ≤ ((F n).card : ℝ)
              * ((2 * m n + 1) ^ 2 * C n ^ 2 / σ n ^ 2) ^ 2
              * (2 * (6 * m n + 3) ^ 2 + 96 * tailT φ (m n)) := hvarV
    · -- the rate sum vanishes
      have hb2 : Tendsto (fun n => (32 * C n ^ 2 * ((F n).card : ℝ)
          * tailT φ (m n) / σ n ^ 2) ^ 2) atTop (𝓝 0) := by
        have hsq := hr1a.mul hr1a
        rw [mul_zero] at hsq
        refine hsq.congr fun n => ?_
        ring
      simpa using hb2.add hr1b

/-! ## Part 2 — cube aggregation on the plane

The Karácsony–Filzmoser reduction: index each observation site `t ∈ Plane` by the unit
cube containing it (`cubeIndex`), and replace the per-site field by the per-cube block
sum (`cubeAgg`).  The aggregated field lives on `ℤ × ℤ` — the home of the lattice CLT —
and the aggregated sum is *pointwise equal* to the infill sum. -/

/-- The unit-cube index of a plane point: coordinatewise floor.  Sites in the same unit
cube `[k₁, k₁+1) × [k₂, k₂+1)` share the index `(k₁, k₂)`. -/
noncomputable def cubeIndex (p : Plane) : ℤ × ℤ := (⌊p 0⌋, ⌊p 1⌋)

/-- The per-cube block sum: the sum of the per-site observables over the sites of `D`
lying in cube `k` (Karácsony–Filzmoser's `Vₙ(k)`, up to the harmless `Λₙᵈ`
normalization, which we absorb into the observables). -/
noncomputable def cubeAgg (ξ : Plane → Ω → ℝ) (D : Finset Plane)
    (k : ℤ × ℤ) (ω : Ω) : ℝ :=
  ∑ t ∈ D.filter (fun t => cubeIndex t = k), ξ t ω

/-- **The aggregation identity**: the cube-indexed sum of block sums is pointwise the
infill sum.  This is why the reduction needs no distributional transfer. -/
lemma sum_cubeAgg (ξ : Plane → Ω → ℝ) (D : Finset Plane) (ω : Ω) :
    ∑ k ∈ D.image cubeIndex, cubeAgg ξ D k ω = ∑ t ∈ D, ξ t ω :=
  Finset.sum_fiberwise_of_maps_to (fun _t ht => Finset.mem_image_of_mem _ ht) _

/-- **Boundedness transfer**: a per-site bound `Cξ` and a per-cube site count give the
block-sum bound `(fiber card)·Cξ`. -/
lemma abs_cubeAgg_le (ξ : Plane → Ω → ℝ) (D : Finset Plane) {Cξ : ℝ}
    (hξb : ∀ t ω, |ξ t ω| ≤ Cξ) (k : ℤ × ℤ) (ω : Ω) :
    |cubeAgg ξ D k ω|
      ≤ ((D.filter (fun t => cubeIndex t = k)).card : ℝ) * Cξ := by
  calc |∑ t ∈ D.filter (fun t => cubeIndex t = k), ξ t ω|
      ≤ ∑ t ∈ D.filter (fun t => cubeIndex t = k), |ξ t ω| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ D.filter (fun t => cubeIndex t = k), Cξ :=
        Finset.sum_le_sum fun t _ => hξb t ω
    _ = ((D.filter (fun t => cubeIndex t = k)).card : ℝ) * Cξ := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Centering transfer**: block sums of centered bounded sites are centered. -/
lemma integral_cubeAgg [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ξ : Plane → Ω → ℝ) (D : Finset Plane) {Cξ : ℝ}
    (hξm : ∀ t, Measurable (ξ t)) (hξb : ∀ t ω, |ξ t ω| ≤ Cξ)
    (hξc : ∀ t, ∫ ω, ξ t ω ∂μ = 0) (k : ℤ × ℤ) :
    ∫ ω, cubeAgg ξ D k ω ∂μ = 0 := by
  unfold cubeAgg
  rw [integral_finsetSum _ (fun t _ =>
    Integrable.mono' (integrable_const Cξ) (hξm t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hξb t ω))]
  exact Finset.sum_eq_zero fun t _ => hξc t

/-- **σ-algebra domination**: the aggregated field over a cube-index set `P` generates
no more than the site field over the sites of `D` whose cube lies in `P`. -/
lemma fieldSigma_cubeAgg_le (ξ : Plane → Ω → ℝ) (D : Finset Plane)
    [m0 : MeasurableSpace Ω] (P : Set (ℤ × ℤ)) :
    fieldSigma (cubeAgg ξ D) P
      ≤ fieldSigma ξ {t : Plane | t ∈ D ∧ cubeIndex t ∈ P} := by
  refine iSup₂_le fun k hk => ?_
  rw [← measurable_iff_comap_le]
  exact measurable_fieldSigma_sum ξ (D.filter (fun t => cubeIndex t = k))
    (fun t ht => by
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      exact ⟨ht.1, ht.2 ▸ hk⟩)

/-- Each coordinate gap is at most the Euclidean distance on the plane. -/
lemma coord_dist_le (p q : Plane) (i : Fin 2) : |p i - q i| ≤ dist p q := by
  have h : dist (p i) (q i) ≤ dist p q := by
    rw [EuclideanSpace.dist_eq]
    have hle : dist (p i) (q i) ^ 2 ≤ ∑ j, dist (p j) (q j) ^ 2 :=
      Finset.single_le_sum (f := fun j => dist (p j) (q j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    calc dist (p i) (q i)
        = Real.sqrt (dist (p i) (q i) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (∑ j, dist (p j) (q j) ^ 2) := Real.sqrt_le_sqrt hle
  rw [← Real.dist_eq]
  exact h

/-- **The floor gap bound**: an integer floor gap of `k + 1` forces a real gap of at
least `k` (each point sits within distance `1` of its floor). -/
lemma abs_sub_ge_of_floor_gap {x y : ℝ} {k : ℕ}
    (h : k + 1 ≤ (⌊x⌋ - ⌊y⌋).natAbs) : (k : ℝ) ≤ |x - y| := by
  have hx : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hy : y < ⌊y⌋ + 1 := Int.lt_floor_add_one y
  have hx' : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
  have hy' : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  rcases le_total ⌊y⌋ ⌊x⌋ with hle | hle
  · have hk : (k : ℤ) + 1 ≤ ⌊x⌋ - ⌊y⌋ := by omega
    have hkr : (k : ℝ) + 1 ≤ (⌊x⌋ : ℝ) - (⌊y⌋ : ℝ) := by exact_mod_cast hk
    have hstep : (k : ℝ) < x - y := by linarith
    exact le_trans hstep.le (le_abs_self _)
  · have hk : (k : ℤ) + 1 ≤ ⌊y⌋ - ⌊x⌋ := by omega
    have hkr : (k : ℝ) + 1 ≤ (⌊y⌋ : ℝ) - (⌊x⌋ : ℝ) := by exact_mod_cast hk
    have hstep : (k : ℝ) < y - x := by linarith
    calc (k : ℝ) ≤ y - x := hstep.le
      _ ≤ |x - y| := by rw [abs_sub_comm]; exact le_abs_self _

/-- **The geometric separation transfer**: cube-index separation `k + 1` on the lattice
forces plane distance at least `k` between the sites (cubes have diameter `1` per
coordinate — the "one cube of slack" of the Karácsony–Filzmoser reduction). -/
lemma dist_ge_of_cubeIndex_far {p q : Plane} {k : ℕ}
    (h : k + 1 ≤ distInf (cubeIndex p) (cubeIndex q)) :
    (k : ℝ) ≤ dist p q := by
  unfold distInf cubeIndex at h
  simp only at h
  rcases le_max_iff.mp h with h0 | h1
  · exact le_trans (abs_sub_ge_of_floor_gap h0) (coord_dist_le p q 0)
  · exact le_trans (abs_sub_ge_of_floor_gap h1) (coord_dist_le p q 1)

/-- **The α-mixing transfer** (the heart of the reduction): if the site field is
α-mixing on the plane with rate `ψ` at real separation, the aggregated field is
α-mixing on the cube lattice with the shifted rate `ψ(k − 1)`.  Composition of
σ-algebra domination (`fieldSigma_cubeAgg_le` + `alphaMixCoef_mono_*`) with the
floor geometry (`dist_ge_of_cubeIndex_far`). -/
lemma cubeAgg_mixing_transfer [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ξ : Plane → Ω → ℝ) (D : Finset Plane) {ψ : ℕ → ℝ}
    (hmix : ∀ (r : ℕ) (P Q : Set Plane),
      (∀ p ∈ P, ∀ q ∈ Q, (r : ℝ) ≤ dist p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma ξ P) (fieldSigma ξ Q) ≤ ψ r)
    (k : ℕ) (P Q : Set (ℤ × ℤ))
    (hsep : ∀ p ∈ P, ∀ q ∈ Q, k ≤ distInf p q) :
    @alphaMixCoef Ω m0 μ (fieldSigma (cubeAgg ξ D) P)
      (fieldSigma (cubeAgg ξ D) Q) ≤ ψ (k - 1) := by
  have hsep' : ∀ p ∈ {t : Plane | t ∈ D ∧ cubeIndex t ∈ P},
      ∀ q ∈ {t : Plane | t ∈ D ∧ cubeIndex t ∈ Q},
      ((k - 1 : ℕ) : ℝ) ≤ dist p q := by
    intro p hp q hq
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using dist_nonneg
    · apply dist_ge_of_cubeIndex_far
      have hd := hsep _ hp.2 _ hq.2
      omega
  calc @alphaMixCoef Ω m0 μ (fieldSigma (cubeAgg ξ D) P)
        (fieldSigma (cubeAgg ξ D) Q)
      ≤ @alphaMixCoef Ω m0 μ
          (fieldSigma ξ {t : Plane | t ∈ D ∧ cubeIndex t ∈ P})
          (fieldSigma (cubeAgg ξ D) Q) :=
        alphaMixCoef_mono_left_general _ _ _
          (fieldSigma_cubeAgg_le ξ D P)
    _ ≤ @alphaMixCoef Ω m0 μ
          (fieldSigma ξ {t : Plane | t ∈ D ∧ cubeIndex t ∈ P})
          (fieldSigma ξ {t : Plane | t ∈ D ∧ cubeIndex t ∈ Q}) :=
        alphaMixCoef_mono_right_general _ _ _
          (fieldSigma_cubeAgg_le ξ D Q)
    _ ≤ ψ (k - 1) := hmix (k - 1) _ _ hsep'

/-! ## Part 3 — the infill-increasing capstone -/

open ProbabilityTheory in
/-- **The infill-increasing α-mixing CLT** (Karácsony 2006 Theorem 1, bounded case, via
the Karácsony–Filzmoser 2010 § 3 cube-aggregation reduction): for a triangular array of
per-site observables `ξ n t` on the plane — uniformly bounded, centered, measurable,
α-mixing with a stage-uniform rate `ψ` at real separation — observed on infill site sets
`D n` with at most `N n` sites per unit cube (Karácsony's `Λₙᵈ`), the normalized infill
sum converges in distribution to the standard normal:

`(∑_{t ∈ D n} ξ n t) / √(varSq n) ⇒ N(0,1)`,

**in exactly the `TendstoInDistribution` shape of the `InfillIncreasingDomain.clt`
field** — this discharges the general α-mixing case of the keystone obligation #1 the
way `infillCLT_iid` discharges the iid case.

Hypotheses that stay at the application site (all finite, checkable):
* the variance identity `∫(∑_{D n} ξ n)² = varSq n` and its positivity (Karácsony (3.1));
* the per-cube site count `N n` (the infill rate `Λₙᵈ`);
* the four rate conditions relating cube count `|Fₙ| = |(D n).image cubeIndex|`, block
  radii `m n`, the aggregated bound `Cₙ = N n · Cξ` (Karácsony's `Mₙ`, condition (17) of
  Fazekas–Chuprunov 2004), the shifted mixing weight `φ(k) = ψ(k − 1)`, and `√(varSq n)`.

Proof: aggregate per unit cube (`cubeAgg`); the aggregated sum equals the infill sum
pointwise (`sum_cubeAgg`), so the triangular-array lattice CLT
(`tendsto_gaussian_of_lattice_mixing_array`) applied to the aggregated field — whose
hypotheses are discharged by the Part-2 transfer lemmas — *is* the infill CLT. -/
theorem infillCLT_mixing
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : ℕ → Plane → Ω → ℝ) (D : ℕ → Finset Plane)
    {Cξ : ℝ} (hCξ0 : 0 ≤ Cξ)
    (hξm : ∀ n t, Measurable (ξ n t))
    (hξb : ∀ n t ω, |ξ n t ω| ≤ Cξ)
    (hξc : ∀ n t, ∫ ω, ξ n t ω ∂μ = 0)
    (N : ℕ → ℕ)
    (hN : ∀ n k, ((D n).filter (fun t => cubeIndex t = k)).card ≤ N n)
    {ψ : ℕ → ℝ} (hψ0 : ∀ k, 0 ≤ ψ k)
    (hψsum : Summable (fun k : ℕ => (k : ℝ) * ψ (k - 1)))
    (hmix : ∀ (n : ℕ) (r : ℕ) (P Q : Set Plane),
      (∀ p ∈ P, ∀ q ∈ Q, (r : ℝ) ≤ dist p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma (ξ n) P) (fieldSigma (ξ n) Q) ≤ ψ r)
    (varSq : ℕ → ℝ) (hv0 : ∀ n, 0 < varSq n)
    (hvar : ∀ n, ∫ ω, (∑ t ∈ D n, ξ n t ω) ^ 2 ∂μ = varSq n)
    (m : ℕ → ℕ)
    (hr3 : Tendsto (fun n => 16 * ((N n : ℝ) * Cξ)
        * ((((D n).image cubeIndex).card : ℝ)) * ψ (m n)
        / Real.sqrt (varSq n)) atTop (𝓝 0))
    (hr2 : Tendsto (fun n => ((((D n).image cubeIndex).card : ℝ))
        * (((N n : ℝ) * Cξ) ^ 3 * (2 * m n + 1) ^ 4)
        / Real.sqrt (varSq n) ^ 3) atTop (𝓝 0))
    (hr1a : Tendsto (fun n => 32 * ((N n : ℝ) * Cξ) ^ 2
        * ((((D n).image cubeIndex).card : ℝ))
        * tailT (fun j => ψ (j - 1)) (m n)
        / Real.sqrt (varSq n) ^ 2) atTop (𝓝 0))
    (hr1b : Tendsto (fun n => ((((D n).image cubeIndex).card : ℝ))
        * ((2 * m n + 1) ^ 2 * ((N n : ℝ) * Cξ) ^ 2
            / Real.sqrt (varSq n) ^ 2) ^ 2
        * (2 * (6 * m n + 3) ^ 2
            + 96 * tailT (fun j => ψ (j - 1)) (m n))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (∑ t ∈ D n, ξ n t ω) / Real.sqrt (varSq n))
      Filter.atTop (id : ℝ → ℝ) (fun _ => μ)
      (ProbabilityTheory.gaussianReal 0 1) := by
  -- normalization and aggregated data
  have hσ : ∀ n, 0 < Real.sqrt (varSq n) := fun n =>
    Real.sqrt_pos.mpr (hv0 n)
  -- integrability of the per-site observables
  have hξi : ∀ n t, Integrable (ξ n t) μ := fun n t =>
    Integrable.mono' (integrable_const Cξ) (hξm n t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hξb n t ω)
  -- the aggregation identity, per stage
  have hsum_eq : ∀ n ω, ∑ k ∈ (D n).image cubeIndex,
      cubeAgg (ξ n) (D n) k ω = ∑ t ∈ D n, ξ n t ω := fun n ω =>
    sum_cubeAgg (ξ n) (D n) ω
  -- measurability of the normalized infill sums
  have hXfm : ∀ n, Measurable
      (fun ω => (∑ t ∈ D n, ξ n t ω) / Real.sqrt (varSq n)) := fun n =>
    (Finset.measurable_sum _ fun t _ => hξm n t).div_const _
  -- the law sequence, instantiated as the pushforwards of the infill sums
  set ν : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨μ.map (fun ω => (∑ t ∈ D n, ξ n t ω) / Real.sqrt (varSq n)),
      Measure.isProbabilityMeasure_map (hXfm n).aemeasurable⟩ with hν_def
  have hν : ∀ n, (ν n : Measure ℝ) = μ.map
      (fun ω => ∑ a ∈ (D n).image cubeIndex,
        cubeAgg (ξ n) (D n) a ω / Real.sqrt (varSq n)) := by
    intro n
    change μ.map _ = μ.map _
    congr 1
    funext ω
    rw [← Finset.sum_div, hsum_eq n ω]
  -- the aggregated triangular-array lattice CLT
  have harr : Tendsto ν atTop
      (𝓝 (⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ :
        ProbabilityMeasure ℝ)) := by
    apply tendsto_gaussian_of_lattice_mixing_array
      (fun n => cubeAgg (ξ n) (D n)) (C := fun n => (N n : ℝ) * Cξ)
      (fun n => mul_nonneg (Nat.cast_nonneg _) hCξ0)
      (fun n a => Finset.measurable_sum _ fun t _ => hξm n t)
      (fun n a ω => le_trans (abs_cubeAgg_le (ξ n) (D n) (hξb n) a ω)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hN n a) hCξ0))
      (fun n a => integral_cubeAgg (ξ n) (D n) (hξm n) (hξb n) (hξc n) a)
      (φ := fun k => ψ (k - 1)) (fun k => hψ0 (k - 1)) hψsum
      (fun n k P Q hsep =>
        cubeAgg_mixing_transfer (ξ n) (D n) (hmix n) k P Q hsep)
      (fun n => (D n).image cubeIndex) (fun n => Real.sqrt (varSq n)) hσ
      ?hvar m ?hr3 hr2 hr1a hr1b ν hν
    case hvar =>
      intro n
      have hpt : ∀ ω, (∑ a ∈ (D n).image cubeIndex,
          cubeAgg (ξ n) (D n) a ω) ^ 2 = (∑ t ∈ D n, ξ n t ω) ^ 2 :=
        fun ω => by rw [hsum_eq n ω]
      simp_rw [hpt]
      rw [hvar n, Real.sq_sqrt (hv0 n).le]
    case hr3 =>
      -- `φ (m n + 1) = ψ ((m n + 1) − 1) = ψ (m n)` definitionally
      exact hr3
  -- assemble the `TendstoInDistribution` conclusion
  refine ⟨fun n => (hXfm n).aemeasurable, aemeasurable_id, ?_⟩
  have hgid : (⟨(ProbabilityTheory.gaussianReal 0 1).map id,
      Measure.isProbabilityMeasure_map aemeasurable_id⟩ :
        ProbabilityMeasure ℝ)
      = (⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ :
        ProbabilityMeasure ℝ) :=
    Subtype.ext (by simp)
  rw [hgid]
  exact harr

/-! ## Part 4 — the exponential-mixing convenience wrapper

`infillCLT_mixing` leaves the four rate conditions as explicit `Tendsto` hypotheses.
This wrapper discharges all four in the kernel from the natural schedule hypotheses of
the exponential-mixing regime (mirroring the fixed-field wrapper
`tendsto_gaussian_of_lattice_expDecay` in LatticeCLT.lean): block radii `m n → ∞` with
`m n⁸/|Fₙ| → 0` and `√|Fₙ|·e^{−c·m n} → 0` (any `m n ≍ |Fₙ|^{1/9}` works), the
variance-growth condition `c₀·|Fₙ| ≤ varSq n`, and a *bounded* per-cube site count
`N n ≤ Nb` (the pure increasing-domain instance of the scheme; the genuinely-infill
`N n → ∞` case additionally needs Fazekas–Chuprunov's growth condition (17) trading the
`Cₙ = Nₙ·Cξ` growth against the rates, and stays at the application site). -/

/-- **Exponential-mixing infill CLT** (rate conditions kernel-discharged): for a
triangular array of bounded, centered per-site observables on the plane with at most
`Nb` sites per unit cube and exponential α-mixing `α ≤ Cμ·e^{−c·r}` at plane distance
`r`, the four rate conditions of `infillCLT_mixing` follow from `m n → ∞`,
`m n⁸/|Fₙ| → 0`, `√|Fₙ|·e^{−c·m n} → 0`, and variance growth `c₀·|Fₙ| ≤ varSq n`
(`Fₙ` = the occupied-cube set `(D n).image cubeIndex`). -/
theorem infillCLT_expMixing
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : ℕ → Plane → Ω → ℝ) (D : ℕ → Finset Plane)
    {Cξ : ℝ} (hCξ0 : 0 ≤ Cξ)
    (hξm : ∀ n t, Measurable (ξ n t))
    (hξb : ∀ n t ω, |ξ n t ω| ≤ Cξ)
    (hξc : ∀ n t, ∫ ω, ξ n t ω ∂μ = 0)
    (N : ℕ → ℕ) (Nb : ℕ)
    (hN : ∀ n k, ((D n).filter (fun t => cubeIndex t = k)).card ≤ N n)
    (hNb : ∀ n, N n ≤ Nb)
    {Cμ c : ℝ} (hCμ : 0 ≤ Cμ) (hc : 0 < c)
    (hmix : ∀ (n : ℕ) (r : ℕ) (P Q : Set Plane),
      (∀ p ∈ P, ∀ q ∈ Q, (r : ℝ) ≤ dist p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma (ξ n) P) (fieldSigma (ξ n) Q)
        ≤ Cμ * Real.exp (-c * r))
    (varSq : ℕ → ℝ) (hv0 : ∀ n, 0 < varSq n)
    (hvar : ∀ n, ∫ ω, (∑ t ∈ D n, ξ n t ω) ^ 2 ∂μ = varSq n)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hgrow : ∀ n, c₀ * ((((D n).image cubeIndex).card : ℝ)) ≤ varSq n)
    (m : ℕ → ℕ)
    (hm : Tendsto m atTop atTop)
    (hpoly : Tendsto (fun n => ((m n : ℝ)) ^ 8
        / ((((D n).image cubeIndex).card : ℝ))) atTop (𝓝 0))
    (hexp : Tendsto (fun n => Real.sqrt ((((D n).image cubeIndex).card : ℝ))
        * Real.exp (-c * (m n))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (∑ t ∈ D n, ξ n t ω) / Real.sqrt (varSq n))
      Filter.atTop (id : ℝ → ℝ) (fun _ => μ)
      (ProbabilityTheory.gaussianReal 0 1) := by
  -- shorthand facts
  have hσ : ∀ n, 0 < Real.sqrt (varSq n) := fun n => Real.sqrt_pos.mpr (hv0 n)
  have hcard0 : ∀ n, (0:ℝ) ≤ ((((D n).image cubeIndex).card : ℝ)) :=
    fun n => Nat.cast_nonneg _
  have hc₀s : (0:ℝ) < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
  have hσsq : ∀ n, Real.sqrt c₀
      * Real.sqrt ((((D n).image cubeIndex).card : ℝ)) ≤ Real.sqrt (varSq n) := by
    intro n
    have h1 : Real.sqrt (c₀ * ((((D n).image cubeIndex).card : ℝ)))
        ≤ Real.sqrt (varSq n) := Real.sqrt_le_sqrt (hgrow n)
    rwa [Real.sqrt_mul hc₀.le] at h1
  have hgrow' : ∀ n, c₀ * ((((D n).image cubeIndex).card : ℝ))
      ≤ Real.sqrt (varSq n) ^ 2 := by
    intro n
    rw [Real.sq_sqrt (hv0 n).le]
    exact hgrow n
  set B : ℝ := (Nb : ℝ) * Cξ with hB_def
  have hB0 : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) hCξ0
  have hBn : ∀ n, (N n : ℝ) * Cξ ≤ B := fun n =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hNb n) hCξ0
  have hBn0 : ∀ n, (0:ℝ) ≤ (N n : ℝ) * Cξ := fun n =>
    mul_nonneg (Nat.cast_nonneg _) hCξ0
  -- the shifted exponential weight and its facts
  have hψ0 : ∀ k : ℕ, (0:ℝ) ≤ Cμ * Real.exp (-c * k) := fun k =>
    mul_nonneg hCμ (Real.exp_pos _).le
  have hφ0 : ∀ k : ℕ, (0:ℝ) ≤ Cμ * Real.exp (-c * ((k - 1 : ℕ) : ℝ)) := fun k =>
    mul_nonneg hCμ (Real.exp_pos _).le
  have hψsum : Summable (fun k : ℕ =>
      (k : ℝ) * (Cμ * Real.exp (-c * ((k - 1 : ℕ) : ℝ)))) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
      (summable_nat_mul_expDecay (Cμ := Cμ * Real.exp c) hc)
    · have := hφ0 k
      positivity
    · have h1 : (k : ℝ) - 1 ≤ ((k - 1 : ℕ) : ℝ) := by
        rcases Nat.eq_zero_or_pos k with h0 | h1
        · subst h0; norm_num
        · rw [Nat.cast_sub h1]; push_cast; linarith
      have h2 : Real.exp (-c * ((k - 1 : ℕ) : ℝ))
          ≤ Real.exp c * Real.exp (-c * k) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]
      calc (k : ℝ) * (Cμ * Real.exp (-c * ((k - 1 : ℕ) : ℝ)))
          ≤ (k : ℝ) * (Cμ * (Real.exp c * Real.exp (-c * k))) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
            exact mul_le_mul_of_nonneg_left h2 hCμ
        _ = (k : ℝ) * (Cμ * Real.exp c * Real.exp (-c * ↑k)) := by ring
  -- eventual m ≥ 1
  have hm1 : ∀ᶠ n in atTop, 1 ≤ m n := hm.eventually_ge_atTop 1
  apply infillCLT_mixing ξ D hCξ0 hξm hξb hξc N hN
    (ψ := fun r => Cμ * Real.exp (-c * r)) (fun k => hψ0 k) hψsum hmix
    varSq hv0 hvar m ?hr3 ?hr2 ?hr1a ?hr1b
  case hr3 =>
    apply squeeze_zero' (g := fun n => 16 * B * Cμ / Real.sqrt c₀
      * (Real.sqrt ((((D n).image cubeIndex).card : ℝ))
        * Real.exp (-c * (m n))))
    · filter_upwards with n
      have h1 := hψ0 (m n)
      have h2 := hBn0 n
      have h3 := hcard0 n
      have h4 := (hσ n).le
      positivity
    · filter_upwards with n
      set Fcn : ℝ := ((((D n).image cubeIndex).card : ℝ)) with hFcn_def
      set En : ℝ := Real.exp (-c * ((m n : ℕ) : ℝ)) with hEn_def
      have hs : Real.sqrt Fcn * Real.sqrt Fcn = Fcn :=
        Real.mul_self_sqrt (hcard0 n)
      have hE0 : (0:ℝ) < En := Real.exp_pos _
      rw [div_le_iff₀ (hσ n)]
      have key : Fcn * Real.sqrt c₀ ≤ Real.sqrt Fcn * Real.sqrt (varSq n) := by
        nlinarith [Real.sqrt_nonneg Fcn, hσsq n, hs]
      have hcardle : Fcn
          ≤ Real.sqrt Fcn * Real.sqrt (varSq n) / Real.sqrt c₀ := by
        rw [le_div_iff₀ hc₀s]
        exact key
      have hFc0' : (0:ℝ) ≤ Fcn := hcard0 n
      calc 16 * ((N n : ℝ) * Cξ) * Fcn * (Cμ * En)
          ≤ 16 * B * (Cμ * En) * Fcn := by
            have h1 : (0:ℝ) ≤ Cμ * En := mul_nonneg hCμ hE0.le
            nlinarith only [mul_nonneg (mul_nonneg
              (sub_nonneg.mpr (hBn n)) hFc0') h1]
        _ ≤ 16 * B * (Cμ * En)
            * (Real.sqrt Fcn * Real.sqrt (varSq n) / Real.sqrt c₀) := by
            apply mul_le_mul_of_nonneg_left hcardle
            have := mul_nonneg hCμ hE0.le
            positivity
        _ = 16 * B * Cμ / Real.sqrt c₀
            * (Real.sqrt Fcn * En) * Real.sqrt (varSq n) := by
            field_simp
    · have h := hexp.const_mul (16 * B * Cμ / Real.sqrt c₀)
      rw [mul_zero] at h
      exact h
  case hr2 =>
    have hm4 : Tendsto (fun n => ((m n : ℝ)) ^ 4
        / Real.sqrt ((((D n).image cubeIndex).card : ℝ))) atTop (𝓝 0) := by
      have hsq := hpoly.sqrt
      rw [Real.sqrt_zero] at hsq
      refine hsq.congr fun n => ?_
      rw [show ((m n : ℝ)) ^ 8 = (((m n : ℝ)) ^ 4) ^ 2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    apply squeeze_zero' (g := fun n => 81 * B ^ 3 / (c₀ * Real.sqrt c₀)
      * (((m n : ℝ)) ^ 4
        / Real.sqrt ((((D n).image cubeIndex).card : ℝ))))
    · filter_upwards with n
      have h2 := hBn0 n
      have h3 := hcard0 n
      have h4 := (hσ n).le
      positivity
    · filter_upwards [hm1] with n hn
      rcases Nat.eq_zero_or_pos ((D n).image cubeIndex).card with h0 | hpos
      · rw [h0]
        simp only [Nat.cast_zero, zero_mul, zero_div, Real.sqrt_zero,
          div_zero, mul_zero]
        exact le_rfl
      · have hcardpos : (0:ℝ) < ((((D n).image cubeIndex).card : ℝ)) := by
          exact_mod_cast hpos
        have hs := hσsq n
        have hsqc : Real.sqrt ((((D n).image cubeIndex).card : ℝ))
            * Real.sqrt ((((D n).image cubeIndex).card : ℝ))
            = ((((D n).image cubeIndex).card : ℝ)) :=
          Real.mul_self_sqrt (hcard0 n)
        have hsc₀ : Real.sqrt c₀ * Real.sqrt c₀ = c₀ :=
          Real.mul_self_sqrt hc₀.le
        have hscpos : (0:ℝ)
            < Real.sqrt ((((D n).image cubeIndex).card : ℝ)) :=
          Real.sqrt_pos.mpr hcardpos
        have hmr : (1:ℝ) ≤ (m n : ℝ) := by exact_mod_cast hn
        have hmono : (2 * (m n : ℝ) + 1) ^ 4 ≤ 81 * ((m n : ℝ)) ^ 4 := by
          have h3 : (2 * (m n : ℝ) + 1) ≤ 3 * (m n : ℝ) := by linarith
          calc (2 * (m n : ℝ) + 1) ^ 4 ≤ (3 * (m n : ℝ)) ^ 4 := by
                apply pow_le_pow_left₀ (by linarith) h3
            _ = 81 * ((m n : ℝ)) ^ 4 := by ring
        have hBcube : ((N n : ℝ) * Cξ) ^ 3 ≤ B ^ 3 :=
          pow_le_pow_left₀ (hBn0 n) (hBn n) 3
        have ht0 : (0:ℝ) ≤ Real.sqrt c₀
            * Real.sqrt ((((D n).image cubeIndex).card : ℝ)) :=
          mul_nonneg hc₀s.le hscpos.le
        have hcube : (Real.sqrt c₀
            * Real.sqrt ((((D n).image cubeIndex).card : ℝ))) ^ 3
            ≤ Real.sqrt (varSq n) ^ 3 := pow_le_pow_left₀ ht0 hs 3
        have hcube_val : (Real.sqrt c₀
            * Real.sqrt ((((D n).image cubeIndex).card : ℝ))) ^ 3
            = c₀ * Real.sqrt c₀ * (((((D n).image cubeIndex).card : ℝ))
              * Real.sqrt ((((D n).image cubeIndex).card : ℝ))) := by
          have e1 : (Real.sqrt c₀
              * Real.sqrt ((((D n).image cubeIndex).card : ℝ))) ^ 3
              = (Real.sqrt c₀ * Real.sqrt c₀) * Real.sqrt c₀
                * ((Real.sqrt ((((D n).image cubeIndex).card : ℝ))
                  * Real.sqrt ((((D n).image cubeIndex).card : ℝ)))
                  * Real.sqrt ((((D n).image cubeIndex).card : ℝ))) := by
            ring
          rw [e1, hsc₀, hsqc]
        rw [div_le_iff₀ (pow_pos (hσ n) 3)]
        have hrhs : 81 * B ^ 3 / (c₀ * Real.sqrt c₀)
            * (((m n : ℝ)) ^ 4
              / Real.sqrt ((((D n).image cubeIndex).card : ℝ)))
            * Real.sqrt (varSq n) ^ 3
            = 81 * B ^ 3 * ((m n : ℝ)) ^ 4 * Real.sqrt (varSq n) ^ 3
              / (c₀ * Real.sqrt c₀
                * Real.sqrt ((((D n).image cubeIndex).card : ℝ))) := by
          field_simp
        rw [hrhs, le_div_iff₀ (by positivity)]
        have key : ((((D n).image cubeIndex).card : ℝ))
            * (c₀ * Real.sqrt c₀
              * Real.sqrt ((((D n).image cubeIndex).card : ℝ)))
            ≤ Real.sqrt (varSq n) ^ 3 := by
          calc ((((D n).image cubeIndex).card : ℝ))
              * (c₀ * Real.sqrt c₀
                * Real.sqrt ((((D n).image cubeIndex).card : ℝ)))
              = c₀ * Real.sqrt c₀ * (((((D n).image cubeIndex).card : ℝ))
                * Real.sqrt ((((D n).image cubeIndex).card : ℝ))) := by
                ring
            _ = (Real.sqrt c₀
                * Real.sqrt ((((D n).image cubeIndex).card : ℝ))) ^ 3 :=
                hcube_val.symm
            _ ≤ Real.sqrt (varSq n) ^ 3 := hcube
        calc ((((D n).image cubeIndex).card : ℝ))
              * (((N n : ℝ) * Cξ) ^ 3 * (2 * (m n : ℝ) + 1) ^ 4)
              * (c₀ * Real.sqrt c₀
                * Real.sqrt ((((D n).image cubeIndex).card : ℝ)))
            = (((N n : ℝ) * Cξ) ^ 3 * (2 * (m n : ℝ) + 1) ^ 4)
              * (((((D n).image cubeIndex).card : ℝ))
                * (c₀ * Real.sqrt c₀
                  * Real.sqrt ((((D n).image cubeIndex).card : ℝ)))) := by
              ring
          _ ≤ (B ^ 3 * (81 * ((m n : ℝ)) ^ 4)) * Real.sqrt (varSq n) ^ 3 := by
              apply mul_le_mul _ key (mul_nonneg (hcard0 n) (by positivity))
                (by positivity)
              apply mul_le_mul hBcube hmono (by positivity) (by positivity)
          _ = 81 * B ^ 3 * ((m n : ℝ)) ^ 4 * Real.sqrt (varSq n) ^ 3 := by
              ring
    · simpa using hm4.const_mul (81 * B ^ 3 / (c₀ * Real.sqrt c₀))
  case hr1a =>
    apply squeeze_zero' (g := fun n => 32 * B ^ 2 / c₀
      * tailT (fun j => Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n))
    · filter_upwards with n
      have h1 := tailT_nonneg hφ0 (m n)
      have h2 := hBn0 n
      have h3 := hcard0 n
      have h4 := (hσ n).le
      positivity
    · filter_upwards with n
      have htail0 := tailT_nonneg hφ0 (m n)
      have hBsq : ((N n : ℝ) * Cξ) ^ 2 ≤ B ^ 2 :=
        pow_le_pow_left₀ (hBn0 n) (hBn n) 2
      rw [div_le_iff₀ (pow_pos (hσ n) 2)]
      have hcardle : ((((D n).image cubeIndex).card : ℝ))
          ≤ Real.sqrt (varSq n) ^ 2 / c₀ := by
        rw [le_div_iff₀ hc₀]
        linarith [hgrow' n]
      calc 32 * ((N n : ℝ) * Cξ) ^ 2 * ((((D n).image cubeIndex).card : ℝ))
            * tailT (fun j => Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n)
          ≤ 32 * B ^ 2 * (Real.sqrt (varSq n) ^ 2 / c₀)
            * tailT (fun j => Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n) := by
            apply mul_le_mul_of_nonneg_right _ htail0
            have h1 := hBn0 n
            nlinarith [hBsq, hcardle, hcard0 n, sq_nonneg (Real.sqrt (varSq n)),
              div_nonneg (sq_nonneg (Real.sqrt (varSq n))) hc₀.le]
        _ = 32 * B ^ 2 / c₀
            * tailT (fun j => Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n)
            * Real.sqrt (varSq n) ^ 2 := by
            field_simp
    · have htail : Tendsto (fun n =>
          tailT (fun j => Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n))
          atTop (𝓝 0) := (tendsto_tailT hψsum).comp hm
      have h := htail.const_mul (32 * B ^ 2 / c₀)
      rw [mul_zero] at h
      exact h
  case hr1b =>
    set T0 : ℝ := tailT (fun j => Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) 0
      with hT0_def
    have hT00 : (0:ℝ) ≤ T0 := tailT_nonneg hφ0 0
    clear_value T0
    set K : ℝ := 81 * B ^ 4 * (162 + 96 * T0) / c₀ ^ 2 with hK_def
    clear_value K
    apply squeeze_zero' (g := fun n => K * (((m n : ℝ)) ^ 8
      / ((((D n).image cubeIndex).card : ℝ))))
    · filter_upwards with n
      have h1 : (0:ℝ) ≤ ((2 * (m n : ℝ) + 1) ^ 2 * ((N n : ℝ) * Cξ) ^ 2
          / Real.sqrt (varSq n) ^ 2) ^ 2 := sq_nonneg _
      have h2 : (0:ℝ) ≤ 2 * (6 * (m n : ℝ) + 3) ^ 2
          + 96 * tailT (fun j => Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n) := by
        have := tailT_nonneg hφ0 (m n)
        positivity
      exact mul_nonneg (mul_nonneg (hcard0 n) h1) h2
    · filter_upwards [hm1] with n hn
      rcases Nat.eq_zero_or_pos ((D n).image cubeIndex).card with h0 | hpos
      · rw [h0]
        simp only [Nat.cast_zero, zero_mul, div_zero, mul_zero]
        exact le_rfl
      · have hcardpos : (0:ℝ) < ((((D n).image cubeIndex).card : ℝ)) := by
          exact_mod_cast hpos
        have hFc0 := hcard0 n
        have hmr : (1:ℝ) ≤ (m n : ℝ) := by exact_mod_cast hn
        have htail_le : tailT (fun j =>
            Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n) ≤ T0 := by
          rw [hT0_def]
          exact tailT_anti hφ0 hψsum (Nat.zero_le _)
        have htail0 : (0:ℝ) ≤ tailT (fun j =>
            Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n) :=
          tailT_nonneg hφ0 _
        have hgrown := hgrow' n
        have hBq : ((N n : ℝ) * Cξ) ^ 4 ≤ B ^ 4 :=
          pow_le_pow_left₀ (hBn0 n) (hBn n) 4
        have hBnn := hBn0 n
        have hB40 : (0:ℝ) ≤ B ^ 4 := by positivity
        set Fcn : ℝ := ((((D n).image cubeIndex).card : ℝ)) with hFcn_def
        set Tm : ℝ := tailT (fun j =>
          Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n) with hTm_def
        set Mn : ℝ := ((m n : ℕ) : ℝ) with hMn_def
        set Bn : ℝ := (N n : ℝ) * Cξ with hBn_def2
        set sn : ℝ := Real.sqrt (varSq n) with hsn_def
        have hsn0 : (0:ℝ) < sn := hσ n
        have hFcn0 : (0:ℝ) < Fcn := hcardpos
        clear_value Fcn Tm Mn Bn sn
        clear hTm_def hT0_def
        have hσ4 : c₀ ^ 2 * Fcn ^ 2 ≤ sn ^ 4 := by
          nlinarith only [mul_le_mul hgrown hgrown
            (mul_nonneg hc₀.le hFc0) (sq_nonneg sn)]
        have h1 : (2 * Mn + 1) ^ 4 ≤ 81 * Mn ^ 4 := by
          have h3 : (2 * Mn + 1) ≤ 3 * Mn := by linarith
          calc (2 * Mn + 1) ^ 4 ≤ (3 * Mn) ^ 4 := by
                apply pow_le_pow_left₀ (by linarith) h3
            _ = 81 * Mn ^ 4 := by ring
        have h2 : (6 * Mn + 3) ^ 2 ≤ 81 * Mn ^ 2 := by
          have h9 : (6 * Mn + 3) ≤ 9 * Mn := by linarith
          calc (6 * Mn + 3) ^ 2 ≤ (9 * Mn) ^ 2 := by
                apply pow_le_pow_left₀ (by linarith) h9
            _ = 81 * Mn ^ 2 := by ring
        have hMn2 : (1:ℝ) ≤ Mn ^ 2 := one_le_pow₀ hmr
        have hbr : 2 * (6 * Mn + 3) ^ 2 + 96 * Tm
            ≤ (162 + 96 * T0) * Mn ^ 2 := by
          have hT0m : Tm * 1 ≤ T0 * Mn ^ 2 :=
            mul_le_mul htail_le hMn2 zero_le_one hT00
          nlinarith only [h2, hT0m]
        have hbrnn : (0:ℝ) ≤ 2 * (6 * Mn + 3) ^ 2 + 96 * Tm := by
          have := sq_nonneg (6 * Mn + 3)
          linarith only [htail0, this]
        have hnum : (2 * Mn + 1) ^ 4 * (2 * (6 * Mn + 3) ^ 2 + 96 * Tm)
            ≤ 81 * (162 + 96 * T0) * Mn ^ 8 := by
          calc (2 * Mn + 1) ^ 4 * (2 * (6 * Mn + 3) ^ 2 + 96 * Tm)
              ≤ (81 * Mn ^ 4) * ((162 + 96 * T0) * Mn ^ 2) := by
                apply mul_le_mul h1 hbr hbrnn (by positivity)

            _ = 81 * (162 + 96 * T0) * Mn ^ 6 := by ring
            _ ≤ 81 * (162 + 96 * T0) * Mn ^ 8 := by
                have hm68 : Mn ^ 6 ≤ Mn ^ 8 :=
                  pow_le_pow_right₀ hmr (by norm_num)
                have hco : (0:ℝ) ≤ 81 * (162 + 96 * T0) := by
                  linarith only [hT00]
                have := mul_le_mul_of_nonneg_left hm68 hco
                linarith only [this]
        have hlhs : Fcn * ((2 * Mn + 1) ^ 2 * Bn ^ 2 / sn ^ 2) ^ 2
            * (2 * (6 * Mn + 3) ^ 2 + 96 * Tm)
            = Fcn * ((2 * Mn + 1) ^ 4 * Bn ^ 4)
              * (2 * (6 * Mn + 3) ^ 2 + 96 * Tm) / sn ^ 4 := by
          field_simp
        rw [hlhs, hK_def, div_le_iff₀ (pow_pos hsn0 4)]
        have hrhs2 : 81 * B ^ 4 * (162 + 96 * T0) / c₀ ^ 2
            * (Mn ^ 8 / Fcn) * sn ^ 4
            = 81 * B ^ 4 * (162 + 96 * T0) * Mn ^ 8 * sn ^ 4
              / (c₀ ^ 2 * Fcn) := by
          have hc₀n := hc₀.ne'
          have hcn := hcardpos.ne'
          field_simp
        rw [hrhs2, le_div_iff₀ (mul_pos (pow_pos hc₀ 2) hcardpos)]
        have hnumnn : (0:ℝ) ≤ (2 * Mn + 1) ^ 4
            * (2 * (6 * Mn + 3) ^ 2 + 96 * Tm) * (c₀ ^ 2 * Fcn ^ 2) := by
          apply mul_nonneg (mul_nonneg (by positivity) hbrnn)
          positivity
        have hco : (0:ℝ) ≤ 81 * (162 + 96 * T0) * Mn ^ 8 := by
          have h162 : (0:ℝ) ≤ 162 + 96 * T0 := by linarith only [hT00]
          have hMn8 : (0:ℝ) ≤ Mn ^ 8 := by positivity
          nlinarith only [h162, hMn8]
        calc Fcn * ((2 * Mn + 1) ^ 4 * Bn ^ 4)
              * (2 * (6 * Mn + 3) ^ 2 + 96 * Tm) * (c₀ ^ 2 * Fcn)
            = Bn ^ 4 * (((2 * Mn + 1) ^ 4
              * (2 * (6 * Mn + 3) ^ 2 + 96 * Tm)) * (c₀ ^ 2 * Fcn ^ 2)) := by
              ring
          _ ≤ B ^ 4 * ((81 * (162 + 96 * T0) * Mn ^ 8) * sn ^ 4) := by
              apply mul_le_mul hBq _ _ hB40
              · apply mul_le_mul hnum hσ4 (by positivity) hco
              · exact hnumnn
          _ = 81 * B ^ 4 * (162 + 96 * T0) * Mn ^ 8 * sn ^ 4 := by ring
    · have h := hpoly.const_mul K
      rw [mul_zero] at h
      exact h


/-! ## Part 5 — the genuinely-infill exponential-mixing wrapper (`N n → ∞`)

`infillCLT_expMixing` requires a *bounded* per-cube site count `N n ≤ Nb`. The genuinely
infill-increasing case lets `N n → ∞`, trading its growth against the block radius `m n` and
cube count `F n := |(D n).image cubeIndex|` — the Fazekas–Chuprunov (2004) condition-(17)
style growth balance the earlier scope note flagged as staying at the application site. -/

set_option maxHeartbeats 1000000 in
/-- **Exponential-mixing infill CLT, genuinely-infill case** (rate conditions kernel-discharged
for unbounded `N n`): given the variance-growth condition `c₀·Fₙ·Nₙ ≤ varSq n` (aggregate
variance scales with both cube count *and* per-cube site count) and four combined growth-rate
conditions trading `N n`, `m n`, `F n` against each other, `infillCLT_mixing`'s four `Tendsto`
rate conditions all hold, hence the infill CLT. -/
theorem infillCLT_expMixing_infill
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ξ : ℕ → Plane → Ω → ℝ) (D : ℕ → Finset Plane)
    {Cξ : ℝ} (hCξ0 : 0 ≤ Cξ)
    (hξm : ∀ n t, Measurable (ξ n t))
    (hξb : ∀ n t ω, |ξ n t ω| ≤ Cξ)
    (hξc : ∀ n t, ∫ ω, ξ n t ω ∂μ = 0)
    (N : ℕ → ℕ)
    (hN : ∀ n k, ((D n).filter (fun t => cubeIndex t = k)).card ≤ N n)
    {Cμ c : ℝ} (hCμ : 0 ≤ Cμ) (hc : 0 < c)
    (hmix : ∀ (n : ℕ) (r : ℕ) (P Q : Set Plane),
      (∀ p ∈ P, ∀ q ∈ Q, (r : ℝ) ≤ dist p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma (ξ n) P) (fieldSigma (ξ n) Q)
        ≤ Cμ * Real.exp (-c * r))
    (varSq : ℕ → ℝ) (hv0 : ∀ n, 0 < varSq n)
    (hvar : ∀ n, ∫ ω, (∑ t ∈ D n, ξ n t ω) ^ 2 ∂μ = varSq n)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hgrow : ∀ n, c₀ * ((((D n).image cubeIndex).card : ℝ)) * (N n : ℝ) ≤ varSq n)
    (m : ℕ → ℕ)
    (hm : Tendsto m atTop atTop)
    (hR1 : Tendsto (fun n => Real.sqrt (N n : ℝ)
        * Real.sqrt ((((D n).image cubeIndex).card : ℝ))
        * Real.exp (-c * (m n))) atTop (𝓝 0))
    (hR2 : Tendsto (fun n => (N n : ℝ) ^ 3 * (m n : ℝ) ^ 8
        / ((((D n).image cubeIndex).card : ℝ))) atTop (𝓝 0))
    (hR3 : Tendsto (fun n => (N n : ℝ)
        * tailT (fun j => Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n)) atTop (𝓝 0))
    (hR4 : Tendsto (fun n => (N n : ℝ) ^ 2 * (m n : ℝ) ^ 6
        / ((((D n).image cubeIndex).card : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (∑ t ∈ D n, ξ n t ω) / Real.sqrt (varSq n))
      Filter.atTop (id : ℝ → ℝ) (fun _ => μ)
      (ProbabilityTheory.gaussianReal 0 1) := by
  have hσ : ∀ n, 0 < Real.sqrt (varSq n) := fun n => Real.sqrt_pos.mpr (hv0 n)
  have hcard0 : ∀ n, (0:ℝ) ≤ ((((D n).image cubeIndex).card : ℝ)) :=
    fun n => Nat.cast_nonneg _
  have hN0 : ∀ n, (0:ℝ) ≤ (N n : ℝ) := fun n => Nat.cast_nonneg _
  have hc₀s : (0:ℝ) < Real.sqrt c₀ := Real.sqrt_pos.mpr hc₀
  -- ψ = Cμ·exp(-c·r), the shifted weight, and its summability facts (shared with expMixing)
  have hψ0 : ∀ k : ℕ, (0:ℝ) ≤ Cμ * Real.exp (-c * k) := fun k =>
    mul_nonneg hCμ (Real.exp_pos _).le
  have hφ0 : ∀ k : ℕ, (0:ℝ) ≤ Cμ * Real.exp (-c * ((k - 1 : ℕ) : ℝ)) := fun k =>
    mul_nonneg hCμ (Real.exp_pos _).le
  have hψsum : Summable (fun k : ℕ =>
      (k : ℝ) * (Cμ * Real.exp (-c * ((k - 1 : ℕ) : ℝ)))) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
      (summable_nat_mul_expDecay (Cμ := Cμ * Real.exp c) hc)
    · have := hφ0 k
      positivity
    · have h1 : (k : ℝ) - 1 ≤ ((k - 1 : ℕ) : ℝ) := by
        rcases Nat.eq_zero_or_pos k with h0 | h1
        · subst h0; norm_num
        · rw [Nat.cast_sub h1]; push_cast; linarith
      have h2 : Real.exp (-c * ((k - 1 : ℕ) : ℝ))
          ≤ Real.exp c * Real.exp (-c * k) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]
      calc (k : ℝ) * (Cμ * Real.exp (-c * ((k - 1 : ℕ) : ℝ)))
          ≤ (k : ℝ) * (Cμ * (Real.exp c * Real.exp (-c * k))) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
            exact mul_le_mul_of_nonneg_left h2 hCμ
        _ = (k : ℝ) * (Cμ * Real.exp c * Real.exp (-c * ↑k)) := by ring
  have hm1 : ∀ᶠ n in atTop, 1 ≤ m n := hm.eventually_ge_atTop 1
  apply infillCLT_mixing ξ D hCξ0 hξm hξb hξc N hN
    (ψ := fun r => Cμ * Real.exp (-c * r)) (fun k => hψ0 k) hψsum hmix
    varSq hv0 hvar m ?hr3 ?hr2 ?hr1a ?hr1b
  case hr3 =>
    apply squeeze_zero' (g := fun n => 16 * Cξ * Cμ / Real.sqrt c₀
      * (Real.sqrt (N n : ℝ) * Real.sqrt ((((D n).image cubeIndex).card : ℝ))
        * Real.exp (-c * (m n))))
    · filter_upwards with n
      have h1 := hψ0 (m n)
      have h2 := hN0 n
      have h3 := hcard0 n
      have h4 := (hσ n).le
      positivity
    · filter_upwards with n
      set Fcn : ℝ := ((((D n).image cubeIndex).card : ℝ)) with hFcn_def
      set Nn : ℝ := (N n : ℝ) with hNn_def
      have hσsq : Real.sqrt c₀ * Real.sqrt Fcn * Real.sqrt Nn ≤ Real.sqrt (varSq n) := by
        have h1 : Real.sqrt (c₀ * Fcn * Nn) ≤ Real.sqrt (varSq n) :=
          Real.sqrt_le_sqrt (hgrow n)
        rwa [Real.sqrt_mul (by positivity), Real.sqrt_mul hc₀.le] at h1
      rw [div_le_iff₀ (hσ n)]
      have hFN : Fcn * Nn = (Real.sqrt Fcn * Real.sqrt Nn) * (Real.sqrt Fcn * Real.sqrt Nn) := by
        rw [show Real.sqrt Fcn * Real.sqrt Nn * (Real.sqrt Fcn * Real.sqrt Nn)
          = (Real.sqrt Fcn * Real.sqrt Fcn) * (Real.sqrt Nn * Real.sqrt Nn) by ring,
          Real.mul_self_sqrt (hcard0 n), Real.mul_self_sqrt (hN0 n)]
      have hE0 : (0:ℝ) < Real.exp (-c * (m n : ℝ)) := Real.exp_pos _
      have key : Fcn * Nn * Real.sqrt c₀
          ≤ (Real.sqrt Fcn * Real.sqrt Nn) * Real.sqrt (varSq n) := by
        rw [hFN]
        have h1 := mul_le_mul_of_nonneg_left hσsq
          (mul_nonneg (Real.sqrt_nonneg Fcn) (Real.sqrt_nonneg Nn))
        nlinarith [h1]
      calc 16 * (Nn * Cξ) * Fcn * (Cμ * Real.exp (-c * (m n : ℝ)))
          = 16 * Cξ * Cμ * (Fcn * Nn) * Real.exp (-c * (m n : ℝ)) := by ring
        _ ≤ 16 * Cξ * Cμ * ((Real.sqrt Fcn * Real.sqrt Nn)
              * Real.sqrt (varSq n) / Real.sqrt c₀) * Real.exp (-c * (m n : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ hE0.le
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [le_div_iff₀ hc₀s]
            exact key
        _ = 16 * Cξ * Cμ / Real.sqrt c₀
            * (Real.sqrt Nn * Real.sqrt Fcn * Real.exp (-c * (m n : ℝ)))
            * Real.sqrt (varSq n) := by ring
    · have h := hR1.const_mul (16 * Cξ * Cμ / Real.sqrt c₀)
      rw [mul_zero] at h
      exact h
  case hr1a =>
    apply squeeze_zero' (g := fun n => 32 * Cξ ^ 2 / c₀
      * ((N n : ℝ) * tailT (fun j => Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n)))
    · filter_upwards with n
      have h1 := hN0 n
      have h2 := tailT_nonneg hφ0 (m n)
      positivity
    · filter_upwards with n
      set Fcn : ℝ := ((((D n).image cubeIndex).card : ℝ)) with hFcn_def
      set Nn : ℝ := (N n : ℝ) with hNn_def
      rw [div_le_iff₀ (pow_pos (hσ n) 2)]
      have hσ2 : Fcn * Nn * c₀ ≤ Real.sqrt (varSq n) ^ 2 := by
        rw [Real.sq_sqrt (hv0 n).le]; nlinarith [hgrow n]
      have htail0 := tailT_nonneg hφ0 (m n)
      calc 32 * (Nn * Cξ) ^ 2 * Fcn
            * tailT (fun j => Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n)
          = 32 * Cξ ^ 2 * (Fcn * Nn * c₀)
            * (Nn * tailT (fun j => Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n)) / c₀ := by
            field_simp
        _ ≤ 32 * Cξ ^ 2 * Real.sqrt (varSq n) ^ 2
            * (Nn * tailT (fun j => Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n)) / c₀ := by
            apply (div_le_div_iff_of_pos_right hc₀).mpr
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left hσ2 (by positivity)
        _ = 32 * Cξ ^ 2 / c₀
            * (Nn * tailT (fun j => Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n))
            * Real.sqrt (varSq n) ^ 2 := by ring
    · have h := hR3.const_mul (32 * Cξ ^ 2 / c₀)
      rw [mul_zero] at h
      exact h
  case hr2 =>
    apply squeeze_zero' (g := fun n => 81 * Cξ ^ 3 / (c₀ * Real.sqrt c₀)
      * Real.sqrt ((N n : ℝ) ^ 3 * (m n : ℝ) ^ 8 / ((((D n).image cubeIndex).card : ℝ))))
    · filter_upwards with n
      positivity
    · filter_upwards [hm1] with n hn
      set Fcn : ℝ := ((((D n).image cubeIndex).card : ℝ)) with hFcn_def
      set Nn : ℝ := (N n : ℝ) with hNn_def
      set Mn : ℝ := ((m n : ℕ) : ℝ) with hMn_def
      rw [div_le_iff₀ (pow_pos (hσ n) 3)]
      rcases Nat.eq_zero_or_pos ((D n).image cubeIndex).card with h0 | hpos
      · have hF0 : Fcn = 0 := by rw [hFcn_def]; exact_mod_cast h0
        rw [hF0]; simp
      · have hFpos : (0:ℝ) < Fcn := by rw [hFcn_def]; exact_mod_cast hpos
        have hmr : (1:ℝ) ≤ Mn := by rw [hMn_def]; exact_mod_cast hn
        have h1 : (2 * Mn + 1) ^ 4 ≤ 81 * Mn ^ 4 := by
          have h3 : (2 * Mn + 1) ≤ 3 * Mn := by linarith
          calc (2 * Mn + 1) ^ 4 ≤ (3 * Mn) ^ 4 := pow_le_pow_left₀ (by linarith) h3 4
            _ = 81 * Mn ^ 4 := by ring
        have h1sq : (2 * Mn + 1) ^ 8 ≤ (81 * Mn ^ 4) ^ 2 := by
          have hnn : (0:ℝ) ≤ (2 * Mn + 1) ^ 4 := by positivity
          calc (2 * Mn + 1) ^ 8 = ((2 * Mn + 1) ^ 4) ^ 2 := by ring
            _ ≤ (81 * Mn ^ 4) ^ 2 := pow_le_pow_left₀ hnn h1 2
        have hgrow3 : (c₀ * Fcn * Nn) ^ 3 ≤ (varSq n) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (hgrow n) 3
        have step1 : Nn ^ 3 * (c₀ * Fcn * Nn) ^ 3 ≤ Nn ^ 3 * (varSq n) ^ 3 :=
          mul_le_mul_of_nonneg_left hgrow3 (by positivity)
        have hmain : Fcn * c₀ ^ 3 * (Fcn * (Nn * Cξ) ^ 3 * (2 * Mn + 1) ^ 4) ^ 2
            ≤ (81 * Cξ ^ 3) ^ 2 * Nn ^ 3 * Mn ^ 8 * (varSq n) ^ 3 := by
          have e1 : Fcn * c₀ ^ 3 * (Fcn * (Nn * Cξ) ^ 3 * (2 * Mn + 1) ^ 4) ^ 2
              = c₀ ^ 3 * Fcn ^ 3 * Nn ^ 6 * Cξ ^ 6 * (2 * Mn + 1) ^ 8 := by ring
          rw [e1]
          calc c₀ ^ 3 * Fcn ^ 3 * Nn ^ 6 * Cξ ^ 6 * (2 * Mn + 1) ^ 8
              ≤ c₀ ^ 3 * Fcn ^ 3 * Nn ^ 6 * Cξ ^ 6 * (81 * Mn ^ 4) ^ 2 :=
                mul_le_mul_of_nonneg_left h1sq (by positivity)
            _ = 81 ^ 2 * Cξ ^ 6 * Mn ^ 8 * (Nn ^ 3 * (c₀ * Fcn * Nn) ^ 3) := by ring
            _ ≤ 81 ^ 2 * Cξ ^ 6 * Mn ^ 8 * (Nn ^ 3 * (varSq n) ^ 3) := by
                apply mul_le_mul_of_nonneg_left step1 (by positivity)
            _ = (81 * Cξ ^ 3) ^ 2 * Nn ^ 3 * Mn ^ 8 * (varSq n) ^ 3 := by ring
        have hc0cube : (c₀ * Real.sqrt c₀) ^ 2 = c₀ ^ 3 := by
          rw [mul_pow, Real.sq_sqrt hc₀.le]; ring
        have htarget_sq : (Fcn * (Nn * Cξ) ^ 3 * (2 * Mn + 1) ^ 4) ^ 2
            ≤ (81 * Cξ ^ 3 / (c₀ * Real.sqrt c₀)
              * Real.sqrt (Nn ^ 3 * Mn ^ 8 / Fcn) * Real.sqrt (varSq n) ^ 3) ^ 2 := by
          have e2 : (81 * Cξ ^ 3 / (c₀ * Real.sqrt c₀)
              * Real.sqrt (Nn ^ 3 * Mn ^ 8 / Fcn) * Real.sqrt (varSq n) ^ 3) ^ 2
              = (81 * Cξ ^ 3) ^ 2 / c₀ ^ 3 * (Nn ^ 3 * Mn ^ 8 / Fcn) * (varSq n) ^ 3 := by
            rw [mul_pow, mul_pow, div_pow, hc0cube,
              Real.sq_sqrt (by positivity : (0:ℝ) ≤ Nn ^ 3 * Mn ^ 8 / Fcn),
              show (Real.sqrt (varSq n) ^ 3) ^ 2 = (varSq n) ^ 3 from by
                rw [← pow_mul, show (3*2:ℕ) = 2*3 from by ring, pow_mul,
                  Real.sq_sqrt (hv0 n).le]]
          rw [e2]
          rw [show (81 * Cξ ^ 3) ^ 2 / c₀ ^ 3 * (Nn ^ 3 * Mn ^ 8 / Fcn) * (varSq n) ^ 3
              = (81 * Cξ ^ 3) ^ 2 * Nn ^ 3 * Mn ^ 8 * (varSq n) ^ 3 / (c₀ ^ 3 * Fcn) from by
            field_simp]
          rw [le_div_iff₀ (by positivity : (0:ℝ) < c₀ ^ 3 * Fcn)]
          nlinarith [hmain]
        have h1nn : (0:ℝ) ≤ Fcn * (Nn * Cξ) ^ 3 * (2 * Mn + 1) ^ 4 := by positivity
        have h2nn : (0:ℝ) ≤ 81 * Cξ ^ 3 / (c₀ * Real.sqrt c₀)
            * Real.sqrt (Nn ^ 3 * Mn ^ 8 / Fcn) * Real.sqrt (varSq n) ^ 3 := by positivity
        have hfinal := Real.sqrt_le_sqrt htarget_sq
        rwa [Real.sqrt_sq h1nn, Real.sqrt_sq h2nn, mul_assoc] at hfinal
    · have hsqrt2 := hR2.sqrt
      rw [Real.sqrt_zero] at hsqrt2
      have h := hsqrt2.const_mul (81 * Cξ ^ 3 / (c₀ * Real.sqrt c₀))
      rw [mul_zero] at h
      exact h
  case hr1b =>
    set T0 : ℝ := tailT (fun j => Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) 0 with hT0_def
    have hT00 : (0:ℝ) ≤ T0 := tailT_nonneg hφ0 0
    clear_value T0
    set K : ℝ := 81 * Cξ ^ 4 * (162 + 96 * T0) / c₀ ^ 2 with hK_def
    clear_value K
    apply squeeze_zero' (g := fun n => K * ((N n : ℝ) ^ 2 * (m n : ℝ) ^ 6
        / ((((D n).image cubeIndex).card : ℝ))))
    · filter_upwards with n
      have h1 := tailT_nonneg hφ0 (m n)
      positivity
    · filter_upwards [hm1] with n hn
      set Fcn : ℝ := ((((D n).image cubeIndex).card : ℝ)) with hFcn_def
      set Nn : ℝ := (N n : ℝ) with hNn_def
      set Mn : ℝ := ((m n : ℕ) : ℝ) with hMn_def
      rcases Nat.eq_zero_or_pos ((D n).image cubeIndex).card with h0 | hpos
      · have hF0 : Fcn = 0 := by rw [hFcn_def]; exact_mod_cast h0
        rw [hF0]
        simp
      · have hFpos : (0:ℝ) < Fcn := by rw [hFcn_def]; exact_mod_cast hpos
        have hmr : (1:ℝ) ≤ Mn := by rw [hMn_def]; exact_mod_cast hn
        have htail_le : tailT (fun j =>
            Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n) ≤ T0 := by
          rw [hT0_def]; exact tailT_anti hφ0 hψsum (Nat.zero_le _)
        have htail0 : (0:ℝ) ≤ tailT (fun j =>
            Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n) := tailT_nonneg hφ0 _
        have hσ2 : c₀ * Fcn * Nn ≤ Real.sqrt (varSq n) ^ 2 := by
          rw [Real.sq_sqrt (hv0 n).le]; exact hgrow n
        have hAbound : (2 * Mn + 1) ^ 2 * (Nn * Cξ) ^ 2 / Real.sqrt (varSq n) ^ 2
            ≤ 9 * Cξ ^ 2 / c₀ * (Mn ^ 2 * Nn / Fcn) := by
          rw [div_le_iff₀ (pow_pos (hσ n) 2)]
          have h9 : (2 * Mn + 1) ^ 2 ≤ 9 * Mn ^ 2 := by
            have h3 : (2 * Mn + 1) ≤ 3 * Mn := by linarith
            calc (2 * Mn + 1) ^ 2 ≤ (3 * Mn) ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
              _ = 9 * Mn ^ 2 := by ring
          calc (2 * Mn + 1) ^ 2 * (Nn * Cξ) ^ 2
              ≤ 9 * Mn ^ 2 * (Nn * Cξ) ^ 2 := by
                apply mul_le_mul_of_nonneg_right h9 (by positivity)
            _ = 9 * Cξ ^ 2 / c₀ * (Mn ^ 2 * Nn / Fcn) * (c₀ * Fcn * Nn) := by
                field_simp
            _ ≤ 9 * Cξ ^ 2 / c₀ * (Mn ^ 2 * Nn / Fcn) * Real.sqrt (varSq n) ^ 2 := by
                apply mul_le_mul_of_nonneg_left hσ2 (by positivity)
        have hAnn : (0:ℝ) ≤ (2 * Mn + 1) ^ 2 * (Nn * Cξ) ^ 2 / Real.sqrt (varSq n) ^ 2 := by
          positivity
        have hgbound : (0:ℝ) ≤ 9 * Cξ ^ 2 / c₀ * (Mn ^ 2 * Nn / Fcn) := by positivity
        have hAsq : ((2 * Mn + 1) ^ 2 * (Nn * Cξ) ^ 2 / Real.sqrt (varSq n) ^ 2) ^ 2
            ≤ (9 * Cξ ^ 2 / c₀ * (Mn ^ 2 * Nn / Fcn)) ^ 2 :=
          pow_le_pow_left₀ hAnn hAbound 2
        have hbr : 2 * (6 * Mn + 3) ^ 2 + 96 * tailT (fun j =>
            Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n) ≤ (162 + 96 * T0) * Mn ^ 2 := by
          have h2 : (6 * Mn + 3) ^ 2 ≤ 81 * Mn ^ 2 := by
            have h9 : (6 * Mn + 3) ≤ 9 * Mn := by linarith
            calc (6 * Mn + 3) ^ 2 ≤ (9 * Mn) ^ 2 := pow_le_pow_left₀ (by linarith) h9 2
              _ = 81 * Mn ^ 2 := by ring
          have hMn2 : (1:ℝ) ≤ Mn ^ 2 := one_le_pow₀ hmr
          have hT0m : tailT (fun j => Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n) * 1
              ≤ T0 * Mn ^ 2 := mul_le_mul htail_le hMn2 zero_le_one hT00
          nlinarith only [h2, hT0m]
        have hbrnn : (0:ℝ) ≤ 2 * (6 * Mn + 3) ^ 2 + 96 * tailT (fun j =>
            Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n) := by
          have := sq_nonneg (6 * Mn + 3); linarith only [htail0, this]
        calc Fcn * ((2 * Mn + 1) ^ 2 * (Nn * Cξ) ^ 2 / Real.sqrt (varSq n) ^ 2) ^ 2
              * (2 * (6 * Mn + 3) ^ 2 + 96 * tailT (fun j =>
                Cμ * Real.exp (-c * ((j - 1 : ℕ) : ℝ))) (m n))
            ≤ Fcn * (9 * Cξ ^ 2 / c₀ * (Mn ^ 2 * Nn / Fcn)) ^ 2 * ((162 + 96 * T0) * Mn ^ 2) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hAsq (hcard0 n)) hbr hbrnn
              positivity
          _ = K * (Nn ^ 2 * Mn ^ 6 / Fcn) := by
              rw [hK_def]
              field_simp
              ring
    · have h := hR4.const_mul K
      rw [mul_zero] at h
      exact h

end SteinGate
