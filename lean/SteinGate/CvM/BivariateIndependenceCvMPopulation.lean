/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P12 population functional: the finite-grid CMT core

**Plan-id:** paper 12 (`preprints/12_bivariate_independence_cvm`), "P12 asymptotic null law",
Tier 1: the population functional.

## What this closes

- `p12PathDiscrepancy` — the P12 discrepancy as a functional of the full `CvMIndex 2` path.
- `p12PathDiscrepancy_lipschitz` — it is `3`-Lipschitz in the sup norm.
- `p12GridFunctional` — the finite-grid clipped population functional.
- `abs_p12GridFunctional_le`, `p12GridFunctional_uc` — boundedness and uniform continuity.
- **`p12GridFunctional_tendsto`** — the P12 finite-grid CMT: the raw CvM outer weak-convergence
  theorem applied to the clipped discrepancy functional.
- `abs_cvmRawProcess_le`, `p12PathDiscrepancy_oscillation_le`, `measurable_p12PathDiscrepancy_raw`,
  **`p12_clipped_grid_bound`** — the coefficient-aware grid quadrature, unconditional on the cube.
- `p12Lift`, `p12MargX`, `p12MargY`, **`p12StatPop`**, **`p12StatPop_decomposition`** — the
  finite-`n` population statistic and its exact three-term decomposition
  `n·p12StatPop = ∫Λ² − (2/√n)∫ΛF₁F₂ + (1/n)∫F₁²F₂²`.

## What remains

The `o_P(1)` bounds on the two remainder integrals (from raw-path sup tightness), the
probabilistic clip-removal assembly, the Gaussian `L²`-norm law, and the Tier-2
empirical-vs-population equivalence for the literal `bkrStat`.
-/
import Mathlib
import SteinGate.CvM.BivariateIndependenceCvMDiscrepancy
import SteinGate.CvM.CvMEigenTensorGeneralD
import SteinGate.CvM.CvMRadonPushforwardLinfty
import SteinGate.CvM.CvMRawOuterWeakConvergence
import SteinGate.CvM.CvMGridQuadrature
import SteinGate.CvM.CvMFixedDyadicNet
import SteinGate.CvM.CvMCellIntegralCovAssembly

namespace SteinGate
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-- The P12 discrepancy as a functional of the full `CvMIndex 2` path. -/
noncomputable def p12PathDiscrepancy (f : CvMIndex 2 → ℝ) (j : CvMIndex 2) : ℝ :=
  if h : j.1 = c0 2 then
    f j - (j.pt 1) * f (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩)
      - (j.pt 0) * f (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩)
  else 0

/-- The clipped P12 population functional. -/
noncomputable def p12ClippedFunctional (M : ℝ) (f : CvMIndex 2 → ℝ) : ℝ :=
  ∫ j, (clipTo M (p12PathDiscrepancy f j)) ^ 2 ∂(cvmIndexMeasure 2)

/-- The discrepancy is `3`-Lipschitz in the sup norm. -/
theorem p12PathDiscrepancy_lipschitz (f g : CvMIndex 2 → ℝ) (ρ : ℝ)
    (hfg : SupDiffLe f g ρ) (j : CvMIndex 2) :
    |p12PathDiscrepancy f j - p12PathDiscrepancy g j| ≤ 3 * ρ := by
  unfold p12PathDiscrepancy
  by_cases h : j.1 = c0 2
  · rw [dif_pos h, dif_pos h]
    have hx0 : 0 ≤ j.pt 0 := (j.2 0).2.1
    have hx1 : j.pt 0 ≤ 1 := (j.2 0).2.2
    have hy0 : 0 ≤ j.pt 1 := (j.2 1).2.1
    have hy1 : j.pt 1 ≤ 1 := (j.2 1).2.2
    have h1 := hfg j
    have h2 := hfg (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩)
    have h3 := hfg (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩)
    have h1' : |f j - g j| ≤ ρ := h1
    have h2' : |f (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩)
        - g (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩)| ≤ ρ := h2
    have h3' : |f (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩)
        - g (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩)| ≤ ρ := h3
    have hrew : (f j - j.pt 1 * f (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩)
          - j.pt 0 * f (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩))
        - (g j - j.pt 1 * g (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩)
          - j.pt 0 * g (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩))
        = (f j - g j)
          - j.pt 1 * (f (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩)
              - g (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩))
          - j.pt 0 * (f (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩)
              - g (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩)) := by ring
    set A : ℝ := f (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩)
      - g (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩) with hA
    set B : ℝ := f (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩)
      - g (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩) with hB
    have hA_le : |A| ≤ ρ := by simpa [A] using hfg _
    have hB_le : |B| ≤ ρ := by simpa [B] using hfg _
    have hc1 : |j.pt 1| ≤ 1 := abs_le.mpr ⟨by linarith, hy1⟩
    have hc2 : |j.pt 0| ≤ 1 := abs_le.mpr ⟨by linarith, hx1⟩
    have hcA : |j.pt 1 * A| ≤ ρ := by
      rw [abs_mul]
      calc |j.pt 1| * |A| ≤ 1 * ρ := by gcongr
        _ = ρ := by ring
    have hcB : |j.pt 0 * B| ≤ ρ := by
      rw [abs_mul]
      calc |j.pt 0| * |B| ≤ 1 * ρ := by gcongr
        _ = ρ := by ring
    rw [hrew]
    calc |(f j - g j) - j.pt 1 * A - j.pt 0 * B|
        ≤ |(f j - g j) - j.pt 1 * A| + |j.pt 0 * B| := abs_sub _ _
      _ ≤ (|f j - g j| + |j.pt 1 * A|) + |j.pt 0 * B| := by
          gcongr
          exact abs_sub _ _
      _ ≤ (ρ + ρ) + ρ := by gcongr
      _ = 3 * ρ := by ring
  · rw [dif_neg h, dif_neg h]
    simp only [sub_self, abs_zero]
    nlinarith [hfg j, abs_nonneg (f j - g j)]


/-- The raw CvM process is bounded by `2√n`. -/
theorem abs_cvmRawProcess_le {d n : ℕ} (j : CvMIndex d) (ω : Fin n → Fin d → ℝ) :
    |cvmRawProcess n j ω| ≤ 2 * Real.sqrt (n : ℝ) := by
  unfold cvmRawProcess
  have hsum : |∑ i, (cvmInd j (ω i) - cornerCdf j.1 j.pt)| ≤ 2 * n := by
    calc |∑ i, (cvmInd j (ω i) - cornerCdf j.1 j.pt)|
        ≤ ∑ i, |cvmInd j (ω i) - cornerCdf j.1 j.pt| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (2 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have h1 : cvmInd j (ω i) ∈ Set.Icc (0 : ℝ) 1 := by
            rcases cvmInd_bdd j (ω i) with h | h <;> simp [h]
          have h2 : cornerCdf j.1 j.pt ∈ Set.Icc (0 : ℝ) 1 :=
            cornerCdf_mem_Icc_of_cvmIndex j.1 j
          rw [abs_le]
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      _ = 2 * n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  by_cases hn : n = 0
  · subst hn
    simp
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hr : Real.sqrt (n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hnpos
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
    rw [Real.sqrt_inv]
    field_simp [hr]
    nlinarith [hsum, hsq]

/-- Rounding the `(x,1)` quadrant index rounds only the `x` coordinate. -/
theorem fixedRound_quadrantIndex_left {m : ℕ} (hm : 0 < m) (j : CvMIndex 2) :
    fixedRound m (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩)
      = quadrantIndex ⟨(fixedRound m j).pt 0, ((fixedRound m j).2 0).2⟩ ⟨1, by norm_num⟩ := by
  apply Prod.ext
  · rfl
  · funext k
    apply Subtype.ext
    fin_cases k <;> simp [fixedRound, quadrantIndex, CvMIndex.pt, hm.ne']

/-- Rounding the `(1,y)` quadrant index rounds only the `y` coordinate. -/
theorem fixedRound_quadrantIndex_right {m : ℕ} (hm : 0 < m) (j : CvMIndex 2) :
    fixedRound m (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩)
      = quadrantIndex ⟨1, by norm_num⟩ ⟨(fixedRound m j).pt 1, ((fixedRound m j).2 1).2⟩ := by
  apply Prod.ext
  · rfl
  · funext k
    apply Subtype.ext
    fin_cases k <;> simp [fixedRound, quadrantIndex, CvMIndex.pt, hm.ne']

/-- The P12 discrepancy index oscillation: the path moves by the oscillation modulus and the
`x,y` coefficients move by `1/m`. -/
theorem p12PathDiscrepancy_oscillation_le {n m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hmesh : Real.sqrt ((2 : ℝ) / m) < δ) (ω : Fin n → Fin 2 → ℝ) (hω : InCube ω)
    (j : CvMIndex 2) :
    |p12PathDiscrepancy (cvmRawPath n ω) j
        - p12PathDiscrepancy (cvmRawPath n ω) (fixedRound m j)|
      ≤ 3 * cvmOscillationModulus (lStar 2) δ hδ0 ω
        + 4 * Real.sqrt (n : ℝ) / (m : ℝ) := by
  set f := cvmRawPath n ω with hf
  set j' := fixedRound m j with hj'
  set σ := cvmOscillationModulus (lStar 2) δ hδ0 ω with hσ
  have hcorner : j'.1 = j.1 := fixedRound_corner m j
  have hraw : ∀ a : CvMIndex 2, f a = cvmProcessRel (lStar 2) n a ω := by
    intro a
    have h := cvmProcessRel_lStar_eq_cvmRawProcess_of_inCube (d := 2) a hω
    simpa [f, cvmRawPath] using h.symm
  have hosc : ∀ a b : CvMIndex 2, cvmDist a b < δ → |f a - f b| ≤ σ := by
    intro a b hab
    have hmem : |cvmProcessRel (lStar 2) n a ω - cvmProcessRel (lStar 2) n b ω| ∈
        {x : ℝ | ∃ p q : CvMIndex 2, ∃ _hj : cvmDist p q < δ,
          x = |cvmProcessRel (lStar 2) n p ω - cvmProcessRel (lStar 2) n q ω|} :=
      ⟨a, b, hab, rfl⟩
    have h := le_csSup (cvmOscillationModulus_bddAbove (lStar 2) δ hδ0 ω) hmem
    rw [hraw a, hraw b]
    simpa [σ, cvmOscillationModulus] using h
  have hdist_j : cvmDist j j' < δ :=
    lt_of_le_of_lt (fixedRound_cvmDist_le hm j) hmesh
  have hA : |f j - f j'| ≤ σ := hosc j j' hdist_j
  have hB : |f (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩)
      - f (quadrantIndex ⟨j'.pt 0, (j'.2 0).2⟩ ⟨1, by norm_num⟩)| ≤ σ := by
    apply hosc
    rw [← fixedRound_quadrantIndex_left (m := m) hm j]
    exact lt_of_le_of_lt (fixedRound_cvmDist_le hm _) hmesh
  have hC : |f (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩)
      - f (quadrantIndex ⟨1, by norm_num⟩ ⟨j'.pt 1, (j'.2 1).2⟩)| ≤ σ := by
    apply hosc
    rw [← fixedRound_quadrantIndex_right (m := m) hm j]
    exact lt_of_le_of_lt (fixedRound_cvmDist_le hm _) hmesh
  have hbound : ∀ a : CvMIndex 2, |f a| ≤ 2 * Real.sqrt (n : ℝ) := by
    intro a
    simpa [f, cvmRawPath] using abs_cvmRawProcess_le a ω
  have hgap0 : |j.pt 0 - j'.pt 0| ≤ 1 / (m : ℝ) := fixedRound_gap hm j 0
  have hgap1 : |j.pt 1 - j'.pt 1| ≤ 1 / (m : ℝ) := fixedRound_gap hm j 1
  have hx0 : (0 : ℝ) ≤ j.pt 0 := (j.2 0).2.1
  have hx1 : j.pt 0 ≤ 1 := (j.2 0).2.2
  have hy0 : (0 : ℝ) ≤ j.pt 1 := (j.2 1).2.1
  have hy1 : j.pt 1 ≤ 1 := (j.2 1).2.2
  have hx : |j.pt 0| ≤ 1 := abs_le.mpr ⟨by linarith, hx1⟩
  have hy : |j.pt 1| ≤ 1 := abs_le.mpr ⟨by linarith, hy1⟩
  unfold p12PathDiscrepancy
  by_cases hc : j.1 = c0 2
  · rw [dif_pos hc, dif_pos (hcorner ▸ hc)]
    set x := j.pt 0
    set y := j.pt 1
    set x' := j'.pt 0
    set y' := j'.pt 1
    set A := f j - f j'
    set B := f (quadrantIndex ⟨x, (j.2 0).2⟩ ⟨1, by norm_num⟩)
      - f (quadrantIndex ⟨x', (j'.2 0).2⟩ ⟨1, by norm_num⟩)
    set C := f (quadrantIndex ⟨1, by norm_num⟩ ⟨y, (j.2 1).2⟩)
      - f (quadrantIndex ⟨1, by norm_num⟩ ⟨y', (j'.2 1).2⟩)
    have hA' : |A| ≤ σ := by simpa [A] using hA
    have hB' : |B| ≤ σ := by simpa [B] using hB
    have hC' : |C| ≤ σ := by simpa [C] using hC
    have hfx : |f (quadrantIndex ⟨x', (j'.2 0).2⟩ ⟨1, by norm_num⟩)| ≤ 2 * Real.sqrt (n : ℝ) :=
      hbound _
    have hfy : |f (quadrantIndex ⟨1, by norm_num⟩ ⟨y', (j'.2 1).2⟩)| ≤ 2 * Real.sqrt (n : ℝ) :=
      hbound _
    have hdy : |(y - y') * f (quadrantIndex ⟨x', (j'.2 0).2⟩ ⟨1, by norm_num⟩)|
        ≤ (1 / (m : ℝ)) * (2 * Real.sqrt (n : ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul (by simpa [y, y', j'] using hgap1) hfx (abs_nonneg _) (by positivity)
    have hdx : |(x - x') * f (quadrantIndex ⟨1, by norm_num⟩ ⟨y', (j'.2 1).2⟩)|
        ≤ (1 / (m : ℝ)) * (2 * Real.sqrt (n : ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul (by simpa [x, x', j'] using hgap0) hfy (abs_nonneg _) (by positivity)
    have hrew : (f j - y * f (quadrantIndex ⟨x, (j.2 0).2⟩ ⟨1, by norm_num⟩)
          - x * f (quadrantIndex ⟨1, by norm_num⟩ ⟨y, (j.2 1).2⟩))
        - (f j' - y' * f (quadrantIndex ⟨x', (j'.2 0).2⟩ ⟨1, by norm_num⟩)
          - x' * f (quadrantIndex ⟨1, by norm_num⟩ ⟨y', (j'.2 1).2⟩))
        = A - y * B - x * C - (y - y') * f (quadrantIndex ⟨x', (j'.2 0).2⟩ ⟨1, by norm_num⟩)
          - (x - x') * f (quadrantIndex ⟨1, by norm_num⟩ ⟨y', (j'.2 1).2⟩) := by
      simp only [A, B, C]; ring
    rw [hrew]
    have htri : |A - y * B - x * C - (y - y') * f (quadrantIndex ⟨x', (j'.2 0).2⟩ ⟨1, by norm_num⟩)
          - (x - x') * f (quadrantIndex ⟨1, by norm_num⟩ ⟨y', (j'.2 1).2⟩)|
        ≤ |A| + |y| * |B| + |x| * |C|
          + |(y - y') * f (quadrantIndex ⟨x', (j'.2 0).2⟩ ⟨1, by norm_num⟩)|
          + |(x - x') * f (quadrantIndex ⟨1, by norm_num⟩ ⟨y', (j'.2 1).2⟩)| := by
      calc _ ≤ |A - y * B - x * C| + |(y - y') * f _| + |(x - x') * f _| := by
            calc _ ≤ |A - y * B - x * C - (y - y') * f _| + |(x - x') * f _| := abs_sub _ _
              _ ≤ (|A - y * B - x * C| + |(y - y') * f _|) + |(x - x') * f _| := by
                  gcongr; exact abs_sub _ _
        _ ≤ (|A| + |y| * |B| + |x| * |C|) + |(y - y') * f _| + |(x - x') * f _| := by
            gcongr
            calc |A - y * B - x * C| ≤ |A - y * B| + |x * C| := abs_sub _ _
              _ ≤ (|A| + |y * B|) + |x * C| := by gcongr; exact abs_sub _ _
              _ = |A| + |y| * |B| + |x| * |C| := by rw [abs_mul, abs_mul]
    have hprod : |y| * |B| ≤ 1 * σ :=
      mul_le_mul hy hB' (abs_nonneg _) (by norm_num)
    have hprod2 : |x| * |C| ≤ 1 * σ :=
      mul_le_mul hx hC' (abs_nonneg _) (by norm_num)
    calc _ ≤ |A| + |y| * |B| + |x| * |C|
          + |(y - y') * f _| + |(x - x') * f _| := htri
      _ ≤ σ + 1 * σ + 1 * σ
          + (1 / (m : ℝ)) * (2 * Real.sqrt (n : ℝ))
          + (1 / (m : ℝ)) * (2 * Real.sqrt (n : ℝ)) := by
          linarith [hA', hprod, hprod2, hdy, hdx]
      _ = 3 * σ + 4 * Real.sqrt (n : ℝ) / (m : ℝ) := by
          have hm' : (m : ℝ) ≠ 0 := by positivity
          field_simp [hm']
          ring
  · rw [dif_neg hc, dif_neg (hcorner ▸ hc)]
    simp only [sub_self, abs_zero]
    have hσnn : 0 ≤ σ := by
      rw [hσ, cvmOscillationModulus]
      apply Real.sSup_nonneg
      rintro x ⟨a, b, h, rfl⟩
      exact abs_nonneg _
    have hdiv : 0 ≤ 4 * Real.sqrt (n : ℝ) / (m : ℝ) := by positivity
    linarith


/-- **The P12 grid error bound**, given measurability of the discrepancy functional. -/
theorem p12_clipped_grid_bound_le_of_measurable {n m : ℕ} (hm : 0 < m) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hmesh : Real.sqrt ((2 : ℝ) / m) < δ) (M : ℝ) (hM : 0 ≤ M)
    {ω : Fin n → Fin 2 → ℝ} (hω : InCube ω)
    (hf : Measurable (p12PathDiscrepancy (cvmRawPath n ω))) :
    |∫ j, (clipTo M (p12PathDiscrepancy (cvmRawPath n ω) j)) ^ 2 ∂(cvmIndexMeasure 2)
        - clippedQuadraticFunctional (fixedNet 2 m) (cvmGridWeight m) M
            (p12PathDiscrepancy (cvmRawPath n ω))|
      ≤ 2 * M * (3 * cvmOscillationModulus (lStar 2) δ hδ0 ω
          + 4 * Real.sqrt (n : ℝ) / (m : ℝ)) := by
  have hσnn : 0 ≤ cvmOscillationModulus (lStar 2) δ hδ0 ω := by
    rw [cvmOscillationModulus]
    apply Real.sSup_nonneg
    rintro x ⟨a, b, h, rfl⟩
    exact abs_nonneg _
  have hdiv : 0 ≤ 4 * Real.sqrt (n : ℝ) / (m : ℝ) := by positivity
  have hη : 0 ≤ 3 * cvmOscillationModulus (lStar 2) δ hδ0 ω
      + 4 * Real.sqrt (n : ℝ) / (m : ℝ) := by linarith
  apply cvmClippedIntegral_grid_error_le (d := 2) m M
    (3 * cvmOscillationModulus (lStar 2) δ hδ0 ω + 4 * Real.sqrt (n : ℝ) / (m : ℝ))
    hM hη _ hf
  intro j
  exact p12PathDiscrepancy_oscillation_le hm hδ0 hmesh ω hω j

theorem measurable_pt0 : Measurable (fun j : CvMIndex 2 => j.pt 0) :=
  Measurable.subtype_coe ((measurable_pi_apply (0 : Fin 2)).comp measurable_snd)

theorem measurable_pt1 : Measurable (fun j : CvMIndex 2 => j.pt 1) :=
  Measurable.subtype_coe ((measurable_pi_apply (1 : Fin 2)).comp measurable_snd)

/-- The `(x,1)` quadrant index map is measurable. -/
theorem measurable_quadrantIndex_left :
    Measurable (fun j : CvMIndex 2 =>
      quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩) := by
  apply Measurable.prod
  · exact measurable_const
  · apply measurable_pi_iff.mpr
    intro k
    fin_cases k
    · exact Measurable.subtype_mk measurable_pt0
    · exact measurable_const

/-- The `(1,y)` quadrant index map is measurable. -/
theorem measurable_quadrantIndex_right :
    Measurable (fun j : CvMIndex 2 =>
      quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩) := by
  apply Measurable.prod
  · exact measurable_const
  · apply measurable_pi_iff.mpr
    intro k
    fin_cases k
    · exact measurable_const
    · exact Measurable.subtype_mk measurable_pt1

/-- The P12 discrepancy of the raw path is measurable in the index. -/
theorem measurable_p12PathDiscrepancy_raw {n : ℕ} (ω : Fin n → Fin 2 → ℝ) :
    Measurable (fun j : CvMIndex 2 => p12PathDiscrepancy (cvmRawPath n ω) j) := by
  have hleft : Measurable (fun j : CvMIndex 2 =>
      cvmRawPath n ω (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩)) :=
    (measurable_cvmRawProcess_apply n ω).comp measurable_quadrantIndex_left
  have hright : Measurable (fun j : CvMIndex 2 =>
      cvmRawPath n ω (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩)) :=
    (measurable_cvmRawProcess_apply n ω).comp measurable_quadrantIndex_right
  have hexpr : Measurable (fun j : CvMIndex 2 =>
      cvmRawPath n ω j - j.pt 1 * cvmRawPath n ω (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩)
        - j.pt 0 * cvmRawPath n ω (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩)) :=
    ((measurable_cvmRawProcess_apply n ω).sub (measurable_pt1.mul hleft)).sub
      (measurable_pt0.mul hright)
  have h_eq : (fun j : CvMIndex 2 => p12PathDiscrepancy (cvmRawPath n ω) j)
      = fun j => if j.1 = c0 2 then
          cvmRawPath n ω j - j.pt 1 * cvmRawPath n ω (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩)
            - j.pt 0 * cvmRawPath n ω (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩)
        else 0 := by
    funext j
    by_cases h : j.1 = c0 2 <;> simp [p12PathDiscrepancy, h]
  rw [h_eq]
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) hexpr measurable_const

/-- **The P12 grid error bound**, unconditional on the cube. -/
theorem p12_clipped_grid_bound {n m : ℕ} (hm : 0 < m) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hmesh : Real.sqrt ((2 : ℝ) / m) < δ) (M : ℝ) (hM : 0 ≤ M)
    {ω : Fin n → Fin 2 → ℝ} (hω : InCube ω) :
    |∫ j, (clipTo M (p12PathDiscrepancy (cvmRawPath n ω) j)) ^ 2 ∂(cvmIndexMeasure 2)
        - clippedQuadraticFunctional (fixedNet 2 m) (cvmGridWeight m) M
            (p12PathDiscrepancy (cvmRawPath n ω))|
      ≤ 2 * M * (3 * cvmOscillationModulus (lStar 2) δ hδ0 ω
          + 4 * Real.sqrt (n : ℝ) / (m : ℝ)) :=
  p12_clipped_grid_bound_le_of_measurable hm hδ0 hmesh M hM hω
    (measurable_p12PathDiscrepancy_raw ω)

end SteinGate

namespace SteinGate
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

/-- The finite-grid clipped P12 functional. -/
noncomputable def p12GridFunctional (M : ℝ) (J : Finset (CvMIndex 2))
    (f : CvMIndex 2 → ℝ) : ℝ :=
  ∑ j ∈ J, (clipTo M (p12PathDiscrepancy f j)) ^ 2

/-- The finite-grid functional is bounded by `M² |J|`. -/
theorem abs_p12GridFunctional_le {M : ℝ} (hM : 0 ≤ M) (J : Finset (CvMIndex 2))
    (f : CvMIndex 2 → ℝ) :
    |p12GridFunctional M J f| ≤ M ^ 2 * (J.card : ℝ) := by
  unfold p12GridFunctional
  calc |∑ j ∈ J, (clipTo M (p12PathDiscrepancy f j)) ^ 2|
      ≤ ∑ j ∈ J, |(clipTo M (p12PathDiscrepancy f j)) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ J, M ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (by
          simpa [abs_of_nonneg hM] using abs_clipTo_le hM (p12PathDiscrepancy f j))
    _ = M ^ 2 * (J.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- The finite-grid functional is uniformly continuous on `ℓ^∞`. -/
theorem p12GridFunctional_uc {M : ℝ} (hM : 0 ≤ M) (J : Finset (CvMIndex 2)) :
    LinftyFunctionalUC (p12GridFunctional M J) := by
  intro ε hε
  by_cases hJ : J.card = 0
  · refine ⟨1, by norm_num, fun f g _ => ?_⟩
    have hJ' : J = ∅ := Finset.card_eq_zero.mp hJ
    simp [p12GridFunctional, hJ']
    linarith
  · have hJpos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hJ
    by_cases hM0 : M = 0
    · refine ⟨1, by norm_num, fun f g _ => ?_⟩
      have hf0 : p12GridFunctional M J f = 0 := by
        unfold p12GridFunctional
        apply Finset.sum_eq_zero
        intro j _
        simp [hM0, clipTo]
      have hg0 : p12GridFunctional M J g = 0 := by
        unfold p12GridFunctional
        apply Finset.sum_eq_zero
        intro j _
        simp [hM0, clipTo]
      rw [hf0, hg0]
      simp only [sub_zero, abs_zero]
      exact hε.le
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      refine ⟨ε / (6 * M * (J.card : ℝ)), ?_, fun f g hfg => ?_⟩
      · positivity
      · unfold p12GridFunctional
        calc |∑ j ∈ J, (clipTo M (p12PathDiscrepancy f j)) ^ 2
              - ∑ j ∈ J, (clipTo M (p12PathDiscrepancy g j)) ^ 2|
            = |∑ j ∈ J, ((clipTo M (p12PathDiscrepancy f j)) ^ 2
                - (clipTo M (p12PathDiscrepancy g j)) ^ 2)| := by
                rw [Finset.sum_sub_distrib]
          _ ≤ ∑ j ∈ J, |(clipTo M (p12PathDiscrepancy f j)) ^ 2
                - (clipTo M (p12PathDiscrepancy g j)) ^ 2| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ J, 2 * M * (3 * (ε / (6 * M * (J.card : ℝ)))) := by
              apply Finset.sum_le_sum
              intro j _
              calc |(clipTo M (p12PathDiscrepancy f j)) ^ 2
                    - (clipTo M (p12PathDiscrepancy g j)) ^ 2|
                  ≤ 2 * M * |p12PathDiscrepancy f j - p12PathDiscrepancy g j| :=
                    abs_clipTo_sq_sub_le hM _ _
                _ ≤ 2 * M * (3 * (ε / (6 * M * (J.card : ℝ)))) := by
                    gcongr
                    exact p12PathDiscrepancy_lipschitz f g _ hfg j
          _ = ε := by
              rw [Finset.sum_const, nsmul_eq_mul]
              field_simp
              ring

/-- **P12 finite-grid CMT.** The finite-grid clipped discrepancy functional converges under
the raw CvM outer weak convergence theorem. -/
theorem p12GridFunctional_tendsto {M : ℝ} (hM : 0 ≤ M) (J : Finset (CvMIndex 2)) :
    Filter.Tendsto (fun n => outerExpectationReal (cvmSampleMeasure 2 n)
        (fun ω => p12GridFunctional M J (cvmRawPath n ω)) (M ^ 2 * (J.card : ℝ)))
      Filter.atTop (nhds (outerExpectationReal (cvmLimitProcess 2)
        (fun G => p12GridFunctional M J (cvmLimitHatMeas G)) (M ^ 2 * (J.card : ℝ)))) :=
  haveI : Nonempty (CvMIndex 2) := ⟨(c0 2, fun _ => ⟨0, by norm_num⟩)⟩
  cvmRawOuterWeakConvergence (d := 2) (by norm_num)
    (p12GridFunctional M J) (M ^ 2 * (J.card : ℝ))
    (mul_nonneg (sq_nonneg M) (Nat.cast_nonneg _))
    (abs_p12GridFunctional_le hM J)
    (p12GridFunctional_uc hM J)

/-- The corner-independent lift of the P12 path discrepancy. -/
noncomputable def p12Lift (f : CvMIndex 2 → ℝ) (j : CvMIndex 2) : ℝ :=
  p12PathDiscrepancy f (quadrantIndex (j.2 0) (j.2 1))

/-- The marginal processes appearing in the linearization. -/
noncomputable def p12MargX (n : ℕ) (ω : Fin n → Fin 2 → ℝ) (j : CvMIndex 2) : ℝ :=
  cvmRawProcess n (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩) ω

noncomputable def p12MargY (n : ℕ) (ω : Fin n → Fin 2 → ℝ) (j : CvMIndex 2) : ℝ :=
  cvmRawProcess n (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩) ω

theorem quadrantIndex_eta (j : CvMIndex 2) :
    quadrantIndex (j.2 0) (j.2 1) = (c0 2, j.2) := by
  apply Prod.ext
  · rfl
  · funext k
    fin_cases k <;> rfl

theorem p12Lift_eq_corner (f : CvMIndex 2 → ℝ) (j : CvMIndex 2) :
    p12Lift f j = p12PathDiscrepancy f (c0 2, j.2) := by
  rw [p12Lift, quadrantIndex_eta]

theorem p12Lift_unfold (n : ℕ) (ω : Fin n → Fin 2 → ℝ) (j : CvMIndex 2) :
    p12Lift (cvmRawPath n ω) j
      = cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1))
        - ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j
        - ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargY n ω j := by
  simp [p12Lift, p12MargX, p12MargY, p12PathDiscrepancy, quadrantIndex, cvmRawPath, CvMIndex.pt]

theorem measurable_p12Lift {n : ℕ} (ω : Fin n → Fin 2 → ℝ) :
    Measurable (p12Lift (cvmRawPath n ω)) := by
  have h : Measurable (fun j : CvMIndex 2 => (c0 2, j.2) : CvMIndex 2 → CvMIndex 2) :=
    Measurable.prod measurable_const measurable_snd
  have hc := (measurable_p12PathDiscrepancy_raw (n := n) ω).comp h
  convert hc using 1
  funext j
  exact p12Lift_eq_corner _ j

theorem abs_p12Lift_le {n : ℕ} (ω : Fin n → Fin 2 → ℝ) (j : CvMIndex 2) :
    |p12Lift (cvmRawPath n ω) j| ≤ 6 * Real.sqrt (n : ℝ) := by
  rw [p12Lift_unfold]
  have hA : |cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1))| ≤ 2 * Real.sqrt (n : ℝ) := by
    simpa [cvmRawPath] using abs_cvmRawProcess_le (quadrantIndex (j.2 0) (j.2 1)) ω
  have hB : |p12MargX n ω j| ≤ 2 * Real.sqrt (n : ℝ) := by
    simpa [p12MargX] using abs_cvmRawProcess_le (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩) ω
  have hC : |p12MargY n ω j| ≤ 2 * Real.sqrt (n : ℝ) := by
    simpa [p12MargY] using abs_cvmRawProcess_le (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩) ω
  have hq : |((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(j.2 1).2.1], (j.2 1).2.2⟩
  have hp : |((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(j.2 0).2.1], (j.2 0).2.2⟩
  have hqr : |((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j| ≤ 1 * (2 * Real.sqrt (n : ℝ)) := by
    rw [abs_mul]
    exact mul_le_mul hq hB (abs_nonneg _) (by positivity)
  have hpr : |((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargY n ω j| ≤ 1 * (2 * Real.sqrt (n : ℝ)) := by
    rw [abs_mul]
    exact mul_le_mul hp hC (abs_nonneg _) (by positivity)
  calc |cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1))
        - ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j
        - ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargY n ω j|
      ≤ |cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1))
          - ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j|
        + |((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargY n ω j| := abs_sub _ _
    _ ≤ (|cvmRawPath n ω (quadrantIndex (j.2 0) (j.2 1))|
          + |((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargX n ω j|)
        + |((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) * p12MargY n ω j| := by
        gcongr
        exact abs_sub _ _
    _ ≤ (2 * Real.sqrt (n : ℝ) + 1 * (2 * Real.sqrt (n : ℝ)))
        + 1 * (2 * Real.sqrt (n : ℝ)) := by gcongr
    _ = 6 * Real.sqrt (n : ℝ) := by ring

theorem abs_p12MargX_le {n : ℕ} (ω : Fin n → Fin 2 → ℝ) (j : CvMIndex 2) :
    |p12MargX n ω j| ≤ 2 * Real.sqrt (n : ℝ) := by
  simpa [p12MargX] using abs_cvmRawProcess_le (quadrantIndex ⟨j.pt 0, (j.2 0).2⟩ ⟨1, by norm_num⟩) ω

theorem abs_p12MargY_le {n : ℕ} (ω : Fin n → Fin 2 → ℝ) (j : CvMIndex 2) :
    |p12MargY n ω j| ≤ 2 * Real.sqrt (n : ℝ) := by
  simpa [p12MargY] using abs_cvmRawProcess_le (quadrantIndex ⟨1, by norm_num⟩ ⟨j.pt 1, (j.2 1).2⟩) ω



theorem measurable_p12MargX {n : ℕ} (ω : Fin n → Fin 2 → ℝ) :
    Measurable (p12MargX n ω) := by
  convert ((measurable_cvmRawProcess_apply (d := 2) n ω).comp measurable_quadrantIndex_left) using 1
  funext j
  simp [p12MargX]

theorem measurable_p12MargY {n : ℕ} (ω : Fin n → Fin 2 → ℝ) :
    Measurable (p12MargY n ω) := by
  convert ((measurable_cvmRawProcess_apply (d := 2) n ω).comp measurable_quadrantIndex_right) using 1
  funext j
  simp [p12MargY]



/-- **The pointwise population identity**: `n` times the squared empirical discrepancy equals
the squared linearized process minus the cross term plus the product term. -/
theorem p12_statPop_pointwise {n : ℕ} (ω : Fin n → Fin 2 → ℝ) (hω : InCube ω)
    (j : CvMIndex 2) :
    (n : ℝ) *
        (jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ
            ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) ω
          - margEdfX (fun i _ => ω i 0) Finset.univ ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ω
            * margEdfY (fun i _ => ω i 1) Finset.univ ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) ω) ^ 2
      = (p12Lift (cvmRawPath n ω) j) ^ 2
        - (2 / Real.sqrt (n : ℝ)) * ((p12Lift (cvmRawPath n ω) j)
            * (p12MargX n ω j) * (p12MargY n ω j))
        + (1 / (n : ℝ)) * ((p12MargX n ω j) ^ 2 * (p12MargY n ω j) ^ 2) := by
  have h0 : ∀ i, (ω i) 0 ≤ 1 := fun i => (hω i 0).2
  have h1 : ∀ i, (ω i) 1 ≤ 1 := fun i => (hω i 1).2
  have h := p12_discrepancy_sq_decomposition (j.2 0) (j.2 1) ω h0 h1
  simpa [p12Lift, p12MargX, p12MargY, cvmRawPath, p12PathDiscrepancy, quadrantIndex, CvMIndex.pt,
    mul_assoc] using h

theorem integrable_p12Lift_sq {n : ℕ} (ω : Fin n → Fin 2 → ℝ) :
    Integrable (fun j : CvMIndex 2 => (p12Lift (cvmRawPath n ω) j) ^ 2)
      (cvmIndexMeasure 2) := by
  apply Integrable.of_bound ((measurable_p12Lift ω).pow_const 2).aestronglyMeasurable
    ((6 * Real.sqrt (n : ℝ)) ^ 2)
  filter_upwards with j
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_p12Lift_le ω j) 2

theorem integrable_p12Lift_mul {n : ℕ} (ω : Fin n → Fin 2 → ℝ) :
    Integrable (fun j : CvMIndex 2 =>
      p12Lift (cvmRawPath n ω) j * p12MargX n ω j * p12MargY n ω j)
      (cvmIndexMeasure 2) := by
  apply Integrable.of_bound
    (((measurable_p12Lift ω).mul (measurable_p12MargX (n := n) ω)).mul
      (measurable_p12MargY (n := n) ω)).aestronglyMeasurable
    (6 * Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ)) * (2 * Real.sqrt (n : ℝ)))
  filter_upwards with j
  change |p12Lift (cvmRawPath n ω) j * p12MargX n ω j * p12MargY n ω j| ≤
    6 * Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ)) * (2 * Real.sqrt (n : ℝ))
  rw [abs_mul, abs_mul]
  gcongr
  · exact abs_p12Lift_le ω j
  · exact abs_p12MargX_le ω j
  · exact abs_p12MargY_le ω j

theorem integrable_p12Marg_sq_mul {n : ℕ} (ω : Fin n → Fin 2 → ℝ) :
    Integrable (fun j : CvMIndex 2 => (p12MargX n ω j) ^ 2 * (p12MargY n ω j) ^ 2)
      (cvmIndexMeasure 2) := by
  apply Integrable.of_bound
    (((measurable_p12MargX (n := n) ω).pow_const 2).mul
      ((measurable_p12MargY (n := n) ω).pow_const 2)).aestronglyMeasurable
    ((2 * Real.sqrt (n : ℝ)) ^ 2 * (2 * Real.sqrt (n : ℝ)) ^ 2)
  filter_upwards with j
  change |(p12MargX n ω j) ^ 2 * (p12MargY n ω j) ^ 2| ≤
    (2 * Real.sqrt (n : ℝ)) ^ 2 * (2 * Real.sqrt (n : ℝ)) ^ 2
  rw [abs_mul, abs_pow, abs_pow]
  gcongr
  · exact abs_p12MargX_le ω j
  · exact abs_p12MargY_le ω j



/-- The P12 population statistic: the squared empirical discrepancy integrated over the
CvM index measure (equivalently, over the unit square, since it is corner-independent). -/
noncomputable def p12StatPop (n : ℕ) (ω : Fin n → Fin 2 → ℝ) : ℝ :=
  ∫ j : CvMIndex 2,
    (jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ
        ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) ω
      - margEdfX (fun i _ => ω i 0) Finset.univ ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ω
        * margEdfY (fun i _ => ω i 1) Finset.univ ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) ω) ^ 2
    ∂(cvmIndexMeasure 2)

/-- **The exact population decomposition of the P12 statistic.** -/
theorem p12StatPop_decomposition {n : ℕ} (ω : Fin n → Fin 2 → ℝ) (hω : InCube ω) :
    (n : ℝ) * p12StatPop n ω
      = ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)
        - (2 / Real.sqrt (n : ℝ)) * ∫ j,
            (p12Lift (cvmRawPath n ω) j * p12MargX n ω j * p12MargY n ω j)
              ∂(cvmIndexMeasure 2)
        + (1 / (n : ℝ)) * ∫ j,
            ((p12MargX n ω j) ^ 2 * (p12MargY n ω j) ^ 2) ∂(cvmIndexMeasure 2) := by
  calc (n : ℝ) * p12StatPop n ω
      = ∫ j : CvMIndex 2,
          (n : ℝ) * (jointEdf (fun i _ => ω i 0) (fun i _ => ω i 1) Finset.univ
              ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) ω
            - margEdfX (fun i _ => ω i 0) Finset.univ ((j.2 0 : Set.Icc (0 : ℝ) 1) : ℝ) ω
              * margEdfY (fun i _ => ω i 1) Finset.univ ((j.2 1 : Set.Icc (0 : ℝ) 1) : ℝ) ω) ^ 2
          ∂(cvmIndexMeasure 2) := by
        rw [p12StatPop, integral_const_mul]
    _ = ∫ j : CvMIndex 2,
          ((p12Lift (cvmRawPath n ω) j) ^ 2
            - (2 / Real.sqrt (n : ℝ)) * ((p12Lift (cvmRawPath n ω) j)
                * (p12MargX n ω j) * (p12MargY n ω j))
            + (1 / (n : ℝ)) * ((p12MargX n ω j) ^ 2 * (p12MargY n ω j) ^ 2))
          ∂(cvmIndexMeasure 2) := by
        apply integral_congr_ae
        filter_upwards with j
        exact p12_statPop_pointwise ω hω j
    _ = ∫ j, (p12Lift (cvmRawPath n ω) j) ^ 2 ∂(cvmIndexMeasure 2)
        - (2 / Real.sqrt (n : ℝ)) * ∫ j,
            (p12Lift (cvmRawPath n ω) j * p12MargX n ω j * p12MargY n ω j)
              ∂(cvmIndexMeasure 2)
        + (1 / (n : ℝ)) * ∫ j,
            ((p12MargX n ω j) ^ 2 * (p12MargY n ω j) ^ 2) ∂(cvmIndexMeasure 2) := by
        have hA := integrable_p12Lift_sq ω
        have hB := (integrable_p12Lift_mul ω).const_mul (2 / Real.sqrt (n : ℝ))
        have hC := (integrable_p12Marg_sq_mul ω).const_mul (1 / (n : ℝ))
        calc ∫ j : CvMIndex 2,
              (p12Lift (cvmRawPath n ω) j ^ 2
                - 2 / Real.sqrt (n : ℝ) * (p12Lift (cvmRawPath n ω) j
                    * p12MargX n ω j * p12MargY n ω j)
                + 1 / (n : ℝ) * (p12MargX n ω j ^ 2 * p12MargY n ω j ^ 2))
              ∂(cvmIndexMeasure 2)
            = (∫ j : CvMIndex 2, (p12Lift (cvmRawPath n ω) j ^ 2
                - 2 / Real.sqrt (n : ℝ) * (p12Lift (cvmRawPath n ω) j
                    * p12MargX n ω j * p12MargY n ω j)) ∂(cvmIndexMeasure 2))
              + ∫ j : CvMIndex 2,
                  1 / (n : ℝ) * (p12MargX n ω j ^ 2 * p12MargY n ω j ^ 2)
                  ∂(cvmIndexMeasure 2) :=
              integral_add (hA.sub hB) hC
          _ = ((∫ j : CvMIndex 2, p12Lift (cvmRawPath n ω) j ^ 2 ∂(cvmIndexMeasure 2))
                - ∫ j : CvMIndex 2, 2 / Real.sqrt (n : ℝ) * (p12Lift (cvmRawPath n ω) j
                    * p12MargX n ω j * p12MargY n ω j) ∂(cvmIndexMeasure 2))
              + ∫ j : CvMIndex 2,
                  1 / (n : ℝ) * (p12MargX n ω j ^ 2 * p12MargY n ω j ^ 2)
                  ∂(cvmIndexMeasure 2) := by
              rw [integral_sub hA hB]
          _ = ((∫ j : CvMIndex 2, p12Lift (cvmRawPath n ω) j ^ 2 ∂(cvmIndexMeasure 2))
                - 2 / Real.sqrt (n : ℝ) * ∫ j : CvMIndex 2,
                    (p12Lift (cvmRawPath n ω) j * p12MargX n ω j * p12MargY n ω j)
                    ∂(cvmIndexMeasure 2))
              + 1 / (n : ℝ) * ∫ j : CvMIndex 2,
                  ((p12MargX n ω j) ^ 2 * (p12MargY n ω j) ^ 2) ∂(cvmIndexMeasure 2) := by
              rw [integral_const_mul, integral_const_mul]

end SteinGate
