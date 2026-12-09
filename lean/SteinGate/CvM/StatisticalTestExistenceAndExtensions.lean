/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Numerical Benchmarks, Symmetry, Analytic Extensions (Bracketing Entropy, Lattice, Mixing) & Proper Statistical Test Existence

This module completes the four-stage architecture making the generalized
`d`-multivariate Cramér–von Mises (CvM) test family fully rigorous end to end:

1. **Stage I — Numerical benchmarks:** certified rational null means
   `2^{-d} - 3^{-d}` (`d = 1, 2, 3`), Chiu–Liu `SD_2^2` null expectation
   `2^d - (4/3)^d`, double kernel integrals, and explicit `n = 1` corner values.
2. **Stage II — Symmetry group invariance:** full hyperoctahedral group
   `B_d = (ℤ/2ℤ)^d ⋊ S_d` invariance (coordinate permutations `permCoordsSample`
   plus cube reflections `reflectSample`), sample permutation `S_n` invariance, and
   per-field invariance across `omegaBarSqD`, `sdSq`, `omegaBarSqDTwoSample`,
   `omegaBarSqDKSample`, `dFieldBkrStat`, and `dFieldContIndepCvM`.
3. **Stage III — Analytic extensions:**
   - **Bracketing entropy:** `cvmBracketingEntropyBound`, `bracketing_entropy_le`
     (`log N_{[]}(ε, F, L¹(P)) ≤ d log(2(⌈d/ε⌉ + 1))`), and `L²(P)` bracket
     squared-width control (`bracketing_L2_sq_le`).
   - **Lattice discretization & Lipschitz stability:** discrete unit-cube lattices
     `latticePoint`, `midpointLatticePoint`, discrete toroidal group shift
     `latticeToroidalShift` commuting with `toroidalShift`, coordinatewise Lipschitz
     bounds for `pairFactorAvg`/`crossFactorAvg`, and `O(d δ)` sup-norm stability
     `abs_omegaBarSqD_sub_le_of_linf`.
   - **α-Mixing covariance & variance bound:** bounded centered corner-indicator
     covariance (`abs_cov_cvmInd_le_four_alpha`) and finite-sample empirical variance
     bound (`cvm_mixing_empirical_variance_le`) under α-mixing.
4. **Stage IV — Measure-theoretic proper statistical test existence:** bundled
   existence, measurability, symmetry invariance, closed-form computability,
   non-degeneracy (strict positivity on explicit alternative witnesses), and exact
   tie-robust finite-sample level-α size control for two-sample, `k`-sample,
   `d`-field independence, stationarity, change-point, and irregular-window CSR tests.

## Roadmap

- ✔ Stage I (`exact_null_mean_d1`, `_d2`, `_d3`, `sdKernel_double_integral_d1..3`,
  `exact_sdSq_null_mean`, `omegaBarSqD_single_point_origin_pos`)
- ✔ Stage II (`permCoordsSample`, `permSample`, `omegaBarSqD_permCoords_invariant`,
  `omegaBarSqD_hyperoctahedral_invariant`, `sdSq_permCoords_invariant`,
  `omegaBarSqD_permSample_invariant`, `omegaBarSqDTwoSample_permCoords_invariant`,
  `omegaBarSqDTwoSample_hyperoctahedral_invariant`, `omegaBarSqDKSample_permCoords_invariant`,
  `dFieldBkrStat_permFields_invariant`, `dFieldContIndepCvM_permCoords_invariant`,
  `dFieldContIndepCvM_permSample_invariant`)
- ✔ Stage IIIa Bracketing entropy (`cvmBracketingEntropyBound`,
  `cvmBracketingEntropyBound_nonneg`, `bracketing_entropy_le`, `bracketing_L2_sq_le`)
- ✔ Stage IIIb Lattice & Lipschitz stability (`latticePoint`, `midpointLatticePoint`,
  `InCube_latticeSample`, `InCube_midpointLatticeSample`, `latticeToroidalShift`,
  `latticePoint_toroidalShift`, `abs_omegaBarSqD_sub_le_of_linf`,
  `abs_omegaBarSqD_midpointLattice_sub_le`)
- ✔ Stage IIIc α-Mixing empirical variance (`abs_cov_cvmInd_le_four_alpha`,
  `cvm_mixing_empirical_variance_le`)
- ✔ Stage IV Proper statistical test existence (`measurable_omegaBarSqDTwoSample`,
  `measurable_omegaBarSqDKSample`, `measurable_omegaBarSqDStationarity`,
  `measurable_omegaBarSqDChangePoint`, `measurable_dFieldContIndepCvM`,
  `omegaBarSqDTwoSample_pos_witness`, `dFieldBkrStat_pos_witness_d2`,
  `exists_proper_twoSample_cvm_test`, `exists_proper_kSample_cvm_test`,
  `exists_proper_dField_indep_cvm_test`, `exists_proper_stationarity_cvm_test`,
  `exists_proper_changePoint_cvm_test`, `exists_proper_window_csr_cvm_test`)
-/
import Mathlib
import SteinGate.CvM.GeneralDCvMProductFormula
import SteinGate.CvM.MultivariateFieldIndependenceCvM
import SteinGate.CvM.SpatialCvMFamilyClosedForms
import SteinGate.CvM.GeneralDCvMMixingLongRunCovariance
import SteinGate.EmpiricalProcess.Entropy

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

namespace SteinGate

/-! ## Stage I: Numerical Benchmarks & Exact Null Expectations -/

section NumericalBenchmarks

/-- Exact `d = 1` finite-sample null expectation `E[n · ω̄²_1] = 1 / 6`. -/
theorem exact_null_mean_d1 {n : ℕ} (hn : 0 < n) :
    ∫ X : Fin n → Fin 1 → ℝ, (n : ℝ) * omegaBarSqD X ∂(dataMeasure n 1) = 1 / 6 := by
  rw [exact_null_mean hn]
  norm_num

/-- Exact `d = 2` finite-sample null expectation `E[n · ω̄²_2] = 5 / 36`. -/
theorem exact_null_mean_d2 {n : ℕ} (hn : 0 < n) :
    ∫ X : Fin n → Fin 2 → ℝ, (n : ℝ) * omegaBarSqD X ∂(dataMeasure n 2) = 5 / 36 := by
  rw [exact_null_mean hn]
  norm_num

/-- Exact `d = 3` finite-sample null expectation `E[n · ω̄²_3] = 19 / 216`. -/
theorem exact_null_mean_d3 {n : ℕ} (hn : 0 < n) :
    ∫ X : Fin n → Fin 3 → ℝ, (n : ℝ) * omegaBarSqD X ∂(dataMeasure n 3) = 19 / 216 := by
  rw [exact_null_mean hn]
  norm_num

/-- Exact double kernel integral in `d = 1`: `4 / 3`. -/
theorem sdKernel_double_integral_d1 :
    ∫ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), sdKernel p.1 p.2 ∂((cvmUnitNu 1).prod (cvmUnitNu 1)) = 4 / 3 := by
  rw [sdKernel_double_integral]
  norm_num

/-- Exact double kernel integral in `d = 2`: `16 / 9`. -/
theorem sdKernel_double_integral_d2 :
    ∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), sdKernel p.1 p.2 ∂((cvmUnitNu 2).prod (cvmUnitNu 2)) = 16 / 9 := by
  rw [sdKernel_double_integral]
  norm_num

/-- Exact double kernel integral in `d = 3`: `64 / 27`. -/
theorem sdKernel_double_integral_d3 :
    ∫ p : (Fin 3 → ℝ) × (Fin 3 → ℝ), sdKernel p.1 p.2 ∂((cvmUnitNu 3).prod (cvmUnitNu 3)) = 64 / 27 := by
  rw [sdKernel_double_integral]
  norm_num

/-- **Exact null expectation of Chiu–Liu symmetric discrepancy**: for every `n ≥ 1` and `d`,
`E[n · SD_2^2(X)] = 2^d - (4 / 3)^d`. -/
theorem exact_sdSq_null_mean {n d : ℕ} (hn : 0 < n) :
    ∫ X : Fin n → Fin d → ℝ, (n : ℝ) * sdSq X ∂(dataMeasure n d)
      = (2 : ℝ) ^ d - (4 / 3 : ℝ) ^ d := by
  have hae : ∀ᵐ X ∂(dataMeasure n d),
      (n : ℝ) * sdSq X = (4 : ℝ) ^ d * ((n : ℝ) * omegaBarSqD X) := by
    filter_upwards [statistic_eq_scaled_sdSq_ae (d := d) (n := n)] with X hX
    have h4 : (4 : ℝ) ^ d ≠ 0 := by positivity
    calc
      (n : ℝ) * sdSq X = (4 : ℝ) ^ d * (((n : ℝ) / (4 : ℝ) ^ d) * sdSq X) := by
        field_simp [h4]
      _ = (4 : ℝ) ^ d * ((n : ℝ) * omegaBarSqD X) := by rw [← hX]
  rw [integral_congr_ae hae, integral_const_mul, exact_null_mean hn]
  have h24 : (4 : ℝ) ^ d * (1 / (2 : ℝ) ^ d) = (2 : ℝ) ^ d := by
    have h4eq : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4eq, mul_pow]
    have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
    field_simp [h2]
  have h34 : (4 : ℝ) ^ d * (1 / (3 : ℝ) ^ d) = (4 / 3 : ℝ) ^ d := by
    rw [div_pow]
    ring
  rw [mul_sub, h24, h34]

/-- Closed evaluation at a single origin point `n = 1, X₀ = 0`:
`ω̄²_d(0) = 2^{-d} - 2 · 4^{-d} + 3^{-d}`. -/
theorem omegaBarSqD_single_point_origin (d : ℕ) :
    omegaBarSqD (fun (_ : Fin 1) (_ : Fin d) => (0 : ℝ))
      = 1 / (2 : ℝ) ^ d - 2 / (4 : ℝ) ^ d + (1 / 3 : ℝ) ^ d := by
  have hX : InCube (fun (_ : Fin 1) (_ : Fin d) => (0 : ℝ)) := fun _ _ => ⟨le_rfl, zero_le_one⟩
  rw [omegaBarSqD_product_formula _ hX]
  have h0 : ((1 : ℝ) + 2 * (0 : ℝ) - 2 * (0 : ℝ) ^ 2) / 4 = 1 / 4 := by norm_num
  have h1 : (1 : ℝ) - |(0 : ℝ) - 0| = 1 := by norm_num
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h1, h0,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, mul_one, Nat.cast_one,
    div_one, div_pow]
  ring

/-- Non-degeneracy of a single origin atom (`d ≥ 1`): `0 < ω̄²_d(0)`. -/
theorem omegaBarSqD_single_point_origin_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < omegaBarSqD (fun (_ : Fin 1) (_ : Fin d) => (0 : ℝ)) := by
  rw [omegaBarSqD_single_point_origin]
  have h4 : (4 : ℝ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
  have h2ge : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hdiff : 2 / (4 : ℝ) ^ d ≤ 1 / (2 : ℝ) ^ d := by
    rw [h4]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    rw [div_le_div_iff₀ (by positivity) h2pos]
    nlinarith [h2ge, h2pos]
  have h3pos : (0 : ℝ) < (1 / 3 : ℝ) ^ d := by positivity
  linarith

end NumericalBenchmarks

/-! ## Stage II: Coordinate, Sample, and Hyperoctahedral Symmetry Invariances -/

section SymmetryGroupInvariance

/-- Coordinate-permutation action `σ ∈ S_d` on an `n`-point dataset in `ℝ^d`. -/
def permCoordsSample {d n : ℕ} (σ : Equiv.Perm (Fin d)) (X : Fin n → Fin d → ℝ) :
    Fin n → Fin d → ℝ :=
  fun i k => X i (σ k)

/-- Sample-permutation action `π ∈ S_n` on an `n`-point dataset in `ℝ^d`. -/
def permSample {d n : ℕ} (π : Equiv.Perm (Fin n)) (X : Fin n → Fin d → ℝ) :
    Fin n → Fin d → ℝ :=
  fun i => X (π i)

@[simp] theorem permCoordsSample_apply {d n : ℕ} (σ : Equiv.Perm (Fin d))
    (X : Fin n → Fin d → ℝ) (i : Fin n) (k : Fin d) :
    permCoordsSample σ X i k = X i (σ k) := rfl

@[simp] theorem permSample_apply {d n : ℕ} (π : Equiv.Perm (Fin n))
    (X : Fin n → Fin d → ℝ) (i : Fin n) :
    permSample π X i = X (π i) := rfl

theorem InCube_permCoordsSample {d n : ℕ} (σ : Equiv.Perm (Fin d))
    {X : Fin n → Fin d → ℝ} (hX : InCube X) : InCube (permCoordsSample σ X) :=
  fun i k => hX i (σ k)

theorem InCube_permSample {d n : ℕ} (π : Equiv.Perm (Fin n))
    {X : Fin n → Fin d → ℝ} (hX : InCube X) : InCube (permSample π X) :=
  fun i k => hX (π i) k

private lemma prod_abs_permCoords {d : ℕ} (σ : Equiv.Perm (Fin d)) (a b : Fin d → ℝ) :
    (∏ k : Fin d, (1 - |a (σ k) - b (σ k)|)) = ∏ k : Fin d, (1 - |a k - b k|) :=
  Equiv.prod_comp σ (fun k => 1 - |a k - b k|)

private lemma prod_cross_permCoords {d : ℕ} (σ : Equiv.Perm (Fin d)) (a : Fin d → ℝ) :
    (∏ k : Fin d, ((1 + 2 * a (σ k) - 2 * (a (σ k)) ^ 2) / 4))
      = ∏ k : Fin d, ((1 + 2 * a k - 2 * (a k) ^ 2) / 4) :=
  Equiv.prod_comp σ (fun k => (1 + 2 * a k - 2 * (a k) ^ 2) / 4)

/-- Coordinate-permutation `S_d` invariance of `omegaBarSqD` on `[0, 1]^d`. -/
theorem omegaBarSqD_permCoords_invariant {d n : ℕ} (σ : Equiv.Perm (Fin d))
    (X : Fin n → Fin d → ℝ) (hX : InCube X) :
    omegaBarSqD (permCoordsSample σ X) = omegaBarSqD X := by
  rw [omegaBarSqD_product_formula _ (InCube_permCoordsSample σ hX),
    omegaBarSqD_product_formula X hX]
  simp_rw [permCoordsSample_apply, prod_abs_permCoords, prod_cross_permCoords]

/-- Coordinate-permutation `S_d` invariance of `sdSq` on `[0, 1]^d`. -/
theorem sdSq_permCoords_invariant {d n : ℕ} (σ : Equiv.Perm (Fin d))
    (X : Fin n → Fin d → ℝ) (hX : InCube X) :
    sdSq (permCoordsSample σ X) = sdSq X := by
  have h1 := omegaBarSqD_eq_sdSq_div (permCoordsSample σ X) (InCube_permCoordsSample σ hX)
  have h2 := omegaBarSqD_eq_sdSq_div X hX
  rw [omegaBarSqD_permCoords_invariant σ X hX, h2] at h1
  have h4 : (4 : ℝ) ^ d ≠ 0 := by positivity
  exact (div_left_inj' h4).mp h1.symm

/-- **Full hyperoctahedral group `B_d = (ℤ/2ℤ)^d ⋊ S_d` invariance of `omegaBarSqD`**:
simultaneously permuting the `d` coordinates by `σ` and reflecting through any corner
`b` leaves `omegaBarSqD` strictly unchanged. -/
theorem omegaBarSqD_hyperoctahedral_invariant {d n : ℕ} (b : Corner d)
    (σ : Equiv.Perm (Fin d)) (X : Fin n → Fin d → ℝ) (hX : InCube X) :
    omegaBarSqD (reflectSample b (permCoordsSample σ X)) = omegaBarSqD X := by
  rw [omegaBarSqD_reflection_invariant b _ (InCube_permCoordsSample σ hX),
    omegaBarSqD_permCoords_invariant σ X hX]

/-- **Row-permutation `S_n` invariance of `omegaBarSqD`**: reordering the `n` sample points
leaves `omegaBarSqD` invariant. -/
theorem omegaBarSqD_permSample_invariant {d n : ℕ} (π : Equiv.Perm (Fin n))
    (X : Fin n → Fin d → ℝ) (hX : InCube X) :
    omegaBarSqD (permSample π X) = omegaBarSqD X := by
  rw [omegaBarSqD_product_formula _ (InCube_permSample π hX),
    omegaBarSqD_product_formula X hX]
  simp_rw [permSample_apply]
  have hdouble : (∑ i : Fin n, ∑ j : Fin n, (1 / 2 ^ d) * ∏ k : Fin d, (1 - |X (π i) k - X (π j) k|))
      = ∑ i : Fin n, ∑ j : Fin n, (1 / 2 ^ d) * ∏ k : Fin d, (1 - |X i k - X j k|) := by
    have hin : ∀ i : Fin n,
        (∑ j : Fin n, (1 / 2 ^ d) * ∏ k : Fin d, (1 - |X i k - X (π j) k|))
          = ∑ j : Fin n, (1 / 2 ^ d) * ∏ k : Fin d, (1 - |X i k - X j k|) :=
      fun i => Equiv.sum_comp π (fun j => (1 / 2 ^ d) * ∏ k : Fin d, (1 - |X i k - X j k|))
    simp_rw [hin]
    exact Equiv.sum_comp π (fun i => ∑ j : Fin n, (1 / 2 ^ d) * ∏ k : Fin d, (1 - |X i k - X j k|))
  have hsingle : (∑ i : Fin n, ∏ k : Fin d, ((1 + 2 * X (π i) k - 2 * (X (π i) k) ^ 2) / 4))
      = ∑ i : Fin n, ∏ k : Fin d, ((1 + 2 * X i k - 2 * (X i k) ^ 2) / 4) :=
    Equiv.sum_comp π (fun i => ∏ k : Fin d, ((1 + 2 * X i k - 2 * (X i k) ^ 2) / 4))
  rw [hdouble, hsingle]

/-- Coordinate-permutation `S_d` invariance of `omegaBarSqDTwoSample`. -/
theorem omegaBarSqDTwoSample_permCoords_invariant {d n m : ℕ} (σ : Equiv.Perm (Fin d))
    (X : Fin n → Fin d → ℝ) (Y : Fin m → Fin d → ℝ) (hX : InCube X) (hY : InCube Y) :
    omegaBarSqDTwoSample (permCoordsSample σ X) (permCoordsSample σ Y) = omegaBarSqDTwoSample X Y := by
  rw [omegaBarSqDTwoSample_product_formula _ _ (InCube_permCoordsSample σ hX)
      (InCube_permCoordsSample σ hY),
    omegaBarSqDTwoSample_product_formula X Y hX hY]
  simp_rw [permCoordsSample_apply, prod_abs_permCoords]

/-- **Full hyperoctahedral `B_d` invariance of `omegaBarSqDTwoSample`.** -/
theorem omegaBarSqDTwoSample_hyperoctahedral_invariant {d n m : ℕ} (b : Corner d)
    (σ : Equiv.Perm (Fin d)) (X : Fin n → Fin d → ℝ) (Y : Fin m → Fin d → ℝ)
    (hX : InCube X) (hY : InCube Y) :
    omegaBarSqDTwoSample (reflectSample b (permCoordsSample σ X))
      (reflectSample b (permCoordsSample σ Y)) = omegaBarSqDTwoSample X Y := by
  rw [omegaBarSqDTwoSample_reflection_invariant b _ _ (InCube_permCoordsSample σ hX)
      (InCube_permCoordsSample σ hY),
    omegaBarSqDTwoSample_permCoords_invariant σ X Y hX hY]

/-- Coordinate-permutation `S_d` invariance of `omegaBarSqDKSample`. -/
theorem omegaBarSqDKSample_permCoords_invariant {d n k : ℕ} (hk : 0 < k)
    (σ : Equiv.Perm (Fin d)) (X : Fin k → Fin n → Fin d → ℝ) (hX : ∀ r, InCube (X r)) :
    omegaBarSqDKSample (fun r => permCoordsSample σ (X r)) = omegaBarSqDKSample X := by
  rw [omegaBarSqDKSample_eq_sum_twoSample hk, omegaBarSqDKSample_eq_sum_twoSample hk]
  refine congrArg ((1 / (2 * (k : ℝ))) * ·) ?_
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  exact omegaBarSqDTwoSample_permCoords_invariant σ (X r) (X s) (hX r) (hX s)

/-- Field-permutation `S_d` invariance of `dFieldBkrStat`: permuting which of the `d`
co-located fields sits at each index does not change `dFieldBkrStat`. -/
theorem dFieldBkrStat_permFields_invariant {d : ℕ} (hd : 1 ≤ d) {Ω ι : Type*}
    (σ : Equiv.Perm (Fin d)) (X : Fin d → ι → Ω → ℝ) (s : Finset ι) (hs : s.Nonempty) (ω : Ω) :
    dFieldBkrStat (fun m => X (σ m)) s ω = dFieldBkrStat X s ω := by
  rw [dFieldBkrStat_computing_formula hd _ s hs ω, dFieldBkrStat_computing_formula hd X s hs ω]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hjoint : dFieldJointRankCount (fun m => X (σ m)) s k ω = dFieldJointRankCount X s k ω := by
    unfold dFieldJointRankCount
    congr 1
    refine Finset.filter_congr fun a _ => ?_
    exact ⟨fun h m => by simpa using h (σ.symm m), fun h m => h (σ m)⟩
  have hmarg : (∏ m : Fin d, (dFieldRankCount (fun m => X (σ m)) m s k ω : ℝ))
      = ∏ m : Fin d, (dFieldRankCount X m s k ω : ℝ) := by
    have heq : ∀ m : Fin d, (dFieldRankCount (fun m => X (σ m)) m s k ω : ℝ)
        = (dFieldRankCount X (σ m) s k ω : ℝ) := fun m => rfl
    simp_rw [heq]
    exact Equiv.prod_comp σ (fun m => (dFieldRankCount X m s k ω : ℝ))
  rw [hjoint, hmarg]

/-- Coordinate/field-permutation `S_d` invariance of `dFieldContIndepCvM`. -/
theorem dFieldContIndepCvM_permCoords_invariant {d n : ℕ} (σ : Equiv.Perm (Fin d))
    (X : Fin n → Fin d → ℝ) (hX : InCube X) :
    dFieldContIndepCvM (permCoordsSample σ X) = dFieldContIndepCvM X := by
  rw [dFieldContIndepCvM_computing_formula _ (InCube_permCoordsSample σ hX),
    dFieldContIndepCvM_computing_formula X hX]
  simp only [permCoordsSample_apply]
  have hp1 : ∀ i j : Fin n,
      (∏ m : Fin d, (1 - max (X i (σ m)) (X j (σ m))))
        = ∏ m : Fin d, (1 - max (X i m) (X j m)) :=
    fun i j => Equiv.prod_comp σ (fun m => 1 - max (X i m) (X j m))
  have hp2 : ∀ i : Fin n,
      (∏ m : Fin d, ((1 / (n : ℝ)) * ∑ j : Fin n, (1 - max (X i (σ m)) (X j (σ m)))))
        = ∏ m : Fin d, ((1 / (n : ℝ)) * ∑ j : Fin n, (1 - max (X i m) (X j m))) :=
    fun i => Equiv.prod_comp σ (fun m => (1 / (n : ℝ)) * ∑ j : Fin n, (1 - max (X i m) (X j m)))
  have hp3 :
      (∏ m : Fin d, ((1 / (n : ℝ) ^ 2) * ∑ a : Fin n, ∑ b : Fin n, (1 - max (X a (σ m)) (X b (σ m)))))
        = ∏ m : Fin d, ((1 / (n : ℝ) ^ 2) * ∑ a : Fin n, ∑ b : Fin n, (1 - max (X a m) (X b m))) :=
    Equiv.prod_comp σ (fun m => (1 / (n : ℝ) ^ 2) * ∑ a : Fin n, ∑ b : Fin n, (1 - max (X a m) (X b m)))
  simp_rw [hp1, hp2, hp3]

/-- Row-permutation `S_n` invariance of `dFieldContIndepCvM`. -/
theorem dFieldContIndepCvM_permSample_invariant {d n : ℕ} (π : Equiv.Perm (Fin n))
    (X : Fin n → Fin d → ℝ) (hX : InCube X) :
    dFieldContIndepCvM (permSample π X) = dFieldContIndepCvM X := by
  rw [dFieldContIndepCvM_computing_formula _ (InCube_permSample π hX),
    dFieldContIndepCvM_computing_formula X hX]
  simp only [permSample_apply]
  have hs1 : (∑ i : Fin n, ∑ j : Fin n, ∏ m : Fin d, (1 - max (X (π i) m) (X (π j) m)))
      = ∑ i : Fin n, ∑ j : Fin n, ∏ m : Fin d, (1 - max (X i m) (X j m)) := by
    have hin : ∀ i : Fin n,
        (∑ j : Fin n, ∏ m : Fin d, (1 - max (X i m) (X (π j) m)))
          = ∑ j : Fin n, ∏ m : Fin d, (1 - max (X i m) (X j m)) :=
      fun i => Equiv.sum_comp π (fun j => ∏ m : Fin d, (1 - max (X i m) (X j m)))
    simp_rw [hin]
    exact Equiv.sum_comp π (fun i => ∑ j : Fin n, ∏ m : Fin d, (1 - max (X i m) (X j m)))
  have hs2_in : ∀ i : Fin n, ∀ m : Fin d,
      ((1 / (n : ℝ)) * ∑ j : Fin n, (1 - max (X (π i) m) (X (π j) m)))
        = (1 / (n : ℝ)) * ∑ j : Fin n, (1 - max (X (π i) m) (X j m)) := by
    intro i m
    congr 1
    exact Equiv.sum_comp π (fun j => 1 - max (X (π i) m) (X j m))
  have hs2 : (∑ i : Fin n, ∏ m : Fin d, ((1 / (n : ℝ)) * ∑ j : Fin n, (1 - max (X (π i) m) (X (π j) m))))
      = ∑ i : Fin n, ∏ m : Fin d, ((1 / (n : ℝ)) * ∑ j : Fin n, (1 - max (X i m) (X j m))) := by
    have hcon : ∀ i : Fin n,
        (∏ m : Fin d, ((1 / (n : ℝ)) * ∑ j : Fin n, (1 - max (X (π i) m) (X (π j) m))))
          = ∏ m : Fin d, ((1 / (n : ℝ)) * ∑ j : Fin n, (1 - max (X (π i) m) (X j m))) :=
      fun i => Finset.prod_congr rfl (fun m _ => hs2_in i m)
    simp_rw [hcon]
    exact Equiv.sum_comp π (fun i => ∏ m : Fin d, ((1 / (n : ℝ)) * ∑ j : Fin n, (1 - max (X i m) (X j m))))
  have hs3 : ∀ m : Fin d,
      (∑ a : Fin n, ∑ b : Fin n, (1 - max (X (π a) m) (X (π b) m)))
        = ∑ a : Fin n, ∑ b : Fin n, (1 - max (X a m) (X b m)) := by
    intro m
    have hin : ∀ a : Fin n,
        (∑ b : Fin n, (1 - max (X a m) (X (π b) m))) = ∑ b : Fin n, (1 - max (X a m) (X b m)) :=
      fun a => Equiv.sum_comp π (fun b => 1 - max (X a m) (X b m))
    simp_rw [hin]
    exact Equiv.sum_comp π (fun a => ∑ b : Fin n, (1 - max (X a m) (X b m)))
  have hprod3 :
      (∏ m : Fin d, ((1 / (n : ℝ) ^ 2) * ∑ a : Fin n, ∑ b : Fin n, (1 - max (X (π a) m) (X (π b) m))))
        = ∏ m : Fin d, ((1 / (n : ℝ) ^ 2) * ∑ a : Fin n, ∑ b : Fin n, (1 - max (X a m) (X b m))) :=
    Finset.prod_congr rfl fun m _ => congrArg _ (hs3 m)
  rw [hs1, hs2, hprod3]

end SymmetryGroupInvariance

/-! ## Stage IIIa: Analytic Extension — Bracketing Entropy & `L²(P)` Bracket Width -/

section BracketingEntropyExtension

/-- Closed upper bound for the `L¹(P)`-bracketing entropy `log N_{[]}(ε, {cvmInd j}, L¹(P))`
of the `2^d`-corner indicator class in dimension `d ≥ 1`. -/
noncomputable def cvmBracketingEntropyBound (d : ℕ) (ε : ℝ) : ℝ :=
  (d : ℝ) * Real.log (2 * ((⌈(d : ℝ) / ε⌉₊ : ℝ) + 1))

theorem cvmBracketingEntropyBound_nonneg (d : ℕ) {ε : ℝ} (_hε : 0 < ε) :
    0 ≤ cvmBracketingEntropyBound d ε := by
  unfold cvmBracketingEntropyBound
  have hge1 : (1 : ℝ) ≤ 2 * ((⌈(d : ℝ) / ε⌉₊ : ℝ) + 1) := by
    have hc : (0 : ℝ) ≤ ⌈(d : ℝ) / ε⌉₊ := Nat.cast_nonneg _
    linarith
  exact mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg hge1)

/-- **Logarithmic bracketing entropy bound:** for any probability law `P` on `ℝ^d` (`d ≥ 1`)
and tolerance `ε > 0`, there exists an `ε`-bracket cover of cardinality `|B|` satisfying
`log |B| ≤ d * log (2 * (⌈d/ε⌉ + 1))`. -/
theorem bracketing_entropy_le {d : ℕ} (hd : 1 ≤ d) (P : Measure (Fin d → ℝ))
    [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (hM : 2 ≤ M) (B : Finset (Corner d × (Fin d → Fin M))),
      Real.log (B.card : ℝ) ≤ cvmBracketingEntropyBound d ε ∧
      (∀ j : CvMIndex d, ∃ b ∈ B, b.1 = j.1 ∧ ∀ a,
          tensorLow P M hM b.1 b.2 a ≤ cvmInd j a ∧ cvmInd j a ≤ tensorUp P M hM b.1 b.2 a) ∧
      (∀ b ∈ B, ∫ a, (tensorUp P M hM b.1 b.2 a - tensorLow P M hM b.1 b.2 a) ∂P ≤ ε) := by
  obtain ⟨M, hM, B, hcard, hcov, hwidth⟩ := bracketing_number_le hd P ε hε
  refine ⟨M, hM, B, ?_, hcov, hwidth⟩
  by_cases hBc : B.card = 0
  · simp only [hBc, Nat.cast_zero, Real.log_zero]
    exact cvmBracketingEntropyBound_nonneg d hε
  · have hposB : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hBc
    have hcardR : (B.card : ℝ) ≤ (2 * ((⌈(d : ℝ) / ε⌉₊ : ℝ) + 1)) ^ d := by
      have hcast : ((B.card : ℕ) : ℝ) ≤ ((2 ^ d * (⌈(d : ℝ) / ε⌉₊ + 1) ^ d : ℕ) : ℝ) := by
        exact_mod_cast hcard
      calc (B.card : ℝ)
          ≤ (2 : ℝ) ^ d * ((⌈(d : ℝ) / ε⌉₊ : ℝ) + 1) ^ d := by simpa using hcast
        _ = (2 * ((⌈(d : ℝ) / ε⌉₊ : ℝ) + 1)) ^ d := by rw [← mul_pow]
    have hlog := Real.log_le_log hposB hcardR
    rw [Real.log_pow] at hlog
    exact hlog

/-- **`L²(P)` squared bracket width bound:** filtering the cover to effective brackets
ensures pointwise `tensorLow ≤ tensorUp` and hence `∫ (tensorUp - tensorLow)^2 ∂P ≤ ε`,
since `{0,1}`-valued endpoints satisfy `(u - ℓ)^2 = u - ℓ` whenever `ℓ ≤ u`. -/
theorem bracketing_L2_sq_le {d : ℕ} (hd : 1 ≤ d) (P : Measure (Fin d → ℝ))
    [IsProbabilityMeasure P] {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (hM : 2 ≤ M) (B : Finset (Corner d × (Fin d → Fin M))),
      Real.log (B.card : ℝ) ≤ cvmBracketingEntropyBound d ε ∧
      (∀ j : CvMIndex d, ∃ b ∈ B, b.1 = j.1 ∧ ∀ a,
          tensorLow P M hM b.1 b.2 a ≤ cvmInd j a ∧ cvmInd j a ≤ tensorUp P M hM b.1 b.2 a) ∧
      (∀ b ∈ B, ∫ a, (tensorUp P M hM b.1 b.2 a - tensorLow P M hM b.1 b.2 a) ^ 2 ∂P ≤ ε) := by
  classical
  obtain ⟨M, hM, B, hlog, hcov, hwidth⟩ := bracketing_entropy_le hd P hε
  let B' : Finset (Corner d × (Fin d → Fin M)) :=
    B.filter (fun b => ∃ j : CvMIndex d, ∀ a,
      tensorLow P M hM b.1 b.2 a ≤ cvmInd j a ∧ cvmInd j a ≤ tensorUp P M hM b.1 b.2 a)
  refine ⟨M, hM, B', ?_, ?_, ?_⟩
  · by_cases hB' : B'.card = 0
    · simp only [hB', Nat.cast_zero, Real.log_zero]
      exact cvmBracketingEntropyBound_nonneg d hε
    · have hpos : (0 : ℝ) < (B'.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hB'
      have hle : (B'.card : ℝ) ≤ (B.card : ℝ) := by
        exact_mod_cast Finset.card_filter_le B _
      exact (Real.log_le_log hpos hle).trans hlog
  · intro j
    obtain ⟨b, hb, hcb, hj⟩ := hcov j
    exact ⟨b, Finset.mem_filter.mpr ⟨hb, ⟨j, hj⟩⟩, hcb, hj⟩
  · intro b hb'
    obtain ⟨hb, j, hj⟩ := Finset.mem_filter.mp hb'
    have hcongr : (fun a => (tensorUp P M hM b.1 b.2 a - tensorLow P M hM b.1 b.2 a) ^ 2)
        = (fun a => tensorUp P M hM b.1 b.2 a - tensorLow P M hM b.1 b.2 a) := by
      funext a
      have hle : tensorLow P M hM b.1 b.2 a ≤ tensorUp P M hM b.1 b.2 a :=
        (hj a).1.trans (hj a).2
      rcases tensorLow_eq_zero_or_one P M hM b.1 b.2 a with hl0 | hl1 <;>
        rcases tensorUp_eq_zero_or_one P M hM b.1 b.2 a with hu0 | hu1
      · simp [hl0, hu0]
      · simp [hl0, hu1]
      · linarith
      · simp [hl1, hu1]
    rw [hcongr]
    exact hwidth b hb

end BracketingEntropyExtension

/-! ## Stage IIIb: Analytic Extension — Lattice Grids, Toroidal Lattice Shift & Lipschitz Stability -/

section LatticeAndLipschitzExtension

/-- Uniform corner lattice point `(g k / M)` in `[0, 1]^d`. -/
noncomputable def latticePoint {d M : ℕ} (g : Fin d → Fin M) : Fin d → ℝ :=
  fun k => (g k : ℝ) / (M : ℝ)

/-- Uniform midpoint lattice point `(2 * g k + 1) / (2 * M)` in `[0, 1]^d`. -/
noncomputable def midpointLatticePoint {d M : ℕ} (g : Fin d → Fin M) : Fin d → ℝ :=
  fun k => (2 * (g k : ℝ) + 1) / (2 * (M : ℝ))

theorem InCube_latticeSample {d M n : ℕ} (hM : 0 < M) (G : Fin n → Fin d → Fin M) :
    InCube (fun i => latticePoint (G i)) := by
  intro i k
  have hm : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hg : (G i k : ℝ) ≤ (M : ℝ) := by
    have : (G i k : ℕ) < M := (G i k).isLt
    exact_mod_cast this.le
  exact ⟨by unfold latticePoint; positivity,
    by unfold latticePoint; rw [div_le_one hm]; exact hg⟩

theorem InCube_midpointLatticeSample {d M n : ℕ} (hM : 0 < M) (G : Fin n → Fin d → Fin M) :
    InCube (fun i => midpointLatticePoint (G i)) := by
  intro i k
  have hm : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hg : (G i k : ℝ) + 1 ≤ (M : ℝ) := by
    have : (G i k : ℕ) + 1 ≤ M := (G i k).isLt
    exact_mod_cast this
  constructor
  · unfold midpointLatticePoint; positivity
  · unfold midpointLatticePoint
    rw [div_le_one (by positivity)]
    have hnn : (0 : ℝ) ≤ (G i k : ℝ) := Nat.cast_nonneg _
    linarith

/-- Discrete toroidal group addition on the `M^d` lattice `(Fin d → Fin M)`. -/
def latticeToroidalShift {d M : ℕ} [NeZero M] (g s : Fin d → Fin M) : Fin d → Fin M :=
  fun k => ⟨((g k : ℕ) + (s k : ℕ)) % M, Nat.mod_lt _ (NeZero.pos M)⟩

/-- **Exact commutation of discrete lattice toroidal shift and continuous `toroidalShift`**:
for `M ≥ 1`, shifting lattice index `g` by `s` modulo `M` matches continuous toroidal wrapping
modulo `1` of `latticePoint g` by `latticePoint s`. -/
theorem latticePoint_toroidalShift {d M : ℕ} [NeZero M] (g s : Fin d → Fin M) (k : Fin d) :
    latticePoint (latticeToroidalShift g s) k
      = toroidalShift (latticePoint g) (latticePoint s) k := by
  have hm : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hsum_eq : (latticePoint g k + latticePoint s k)
      = (((g k : ℕ) + (s k : ℕ) : ℕ) : ℝ) / (M : ℝ) := by
    unfold latticePoint
    push_cast
    ring
  unfold toroidalShift
  rw [hsum_eq]
  unfold latticePoint latticeToroidalShift
  dsimp only
  by_cases hlt : (g k : ℕ) + (s k : ℕ) < M
  · have hmod : ((g k : ℕ) + (s k : ℕ)) % M = (g k : ℕ) + (s k : ℕ) := Nat.mod_eq_of_lt hlt
    have hmem : ((((g k : ℕ) + (s k : ℕ) : ℕ) : ℝ) / (M : ℝ)) ∈ Set.Ico (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one hm]
      exact_mod_cast hlt
    rw [hmod, fract_eq_self_of_mem_Ico hmem]
  · have hge : M ≤ (g k : ℕ) + (s k : ℕ) := le_of_not_gt hlt
    have hlt2 : (g k : ℕ) + (s k : ℕ) < 2 * M := by
      have hg : (g k : ℕ) < M := (g k).isLt
      have hs : (s k : ℕ) < M := (s k).isLt
      omega
    have hsublt : (g k : ℕ) + (s k : ℕ) - M < M := by omega
    have hmod : ((g k : ℕ) + (s k : ℕ)) % M = (g k : ℕ) + (s k : ℕ) - M := by
      have : ((g k : ℕ) + (s k : ℕ)) = M + ((g k : ℕ) + (s k : ℕ) - M) := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsublt]
    have heqdiv : (((g k : ℕ) + (s k : ℕ) : ℕ) : ℝ) / (M : ℝ)
        = ((((g k : ℕ) + (s k : ℕ) - M : ℕ) : ℝ) / (M : ℝ)) + (1 : ℤ) := by
      rw [Nat.cast_sub hge]
      push_cast
      field_simp [hm.ne']
      ring
    have hmem : ((((g k : ℕ) + (s k : ℕ) - M : ℕ) : ℝ) / (M : ℝ)) ∈ Set.Ico (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one hm]
      exact_mod_cast hsublt
    rw [hmod, heqdiv, Int.fract_add_intCast, fract_eq_self_of_mem_Ico hmem]

private lemma abs_finset_prod_sub_prod_le_sum {α : Type*} (s : Finset α) (u v : α → ℝ)
    (hu : ∀ i ∈ s, u i ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ i ∈ s, v i ∈ Set.Icc (0 : ℝ) 1) :
    |∏ i ∈ s, u i - ∏ i ∈ s, v i| ≤ ∑ i ∈ s, |u i - v i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hva := hv a (Finset.mem_insert_self a s)
    have hus : ∀ i ∈ s, u i ∈ Set.Icc (0 : ℝ) 1 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hvs : ∀ i ∈ s, v i ∈ Set.Icc (0 : ℝ) 1 := fun i hi => hv i (Finset.mem_insert_of_mem hi)
    have hpu0 : 0 ≤ ∏ i ∈ s, u i := Finset.prod_nonneg fun i hi => (hus i hi).1
    have hpu1 : ∏ i ∈ s, u i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => (hus i hi).1) (fun i hi => (hus i hi).2)
    have ihs := ih hus hvs
    have hid : u a * (∏ i ∈ s, u i) - v a * (∏ i ∈ s, v i)
        = (u a - v a) * (∏ i ∈ s, u i) + v a * (∏ i ∈ s, u i - ∏ i ∈ s, v i) := by ring
    rw [hid]
    calc
      |(u a - v a) * (∏ i ∈ s, u i) + v a * (∏ i ∈ s, u i - ∏ i ∈ s, v i)|
          ≤ |(u a - v a) * (∏ i ∈ s, u i)| + |v a * (∏ i ∈ s, u i - ∏ i ∈ s, v i)| := abs_add_le _ _
      _ = |u a - v a| * |∏ i ∈ s, u i| + |v a| * |∏ i ∈ s, u i - ∏ i ∈ s, v i| := by
          rw [abs_mul, abs_mul]
      _ ≤ |u a - v a| * 1 + 1 * ∑ i ∈ s, |u i - v i| := by
          gcongr
          · rw [abs_of_nonneg hpu0]; exact hpu1
          · exact (abs_le.mpr ⟨by linarith [hva.1], hva.2⟩)
      _ = |u a - v a| + ∑ i ∈ s, |u i - v i| := by ring

private lemma one_sub_abs_mem_Icc {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : 1 - |a - b| ∈ Set.Icc (0 : ℝ) 1 := by
  have hab : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  exact ⟨by linarith, by linarith [abs_nonneg (a - b)]⟩

private lemma cross1d_mem_Icc {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (1 + 2 * a - 2 * a ^ 2) / 4 ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : 0 ≤ a * (1 - a) := mul_nonneg ha.1 (by linarith [ha.2])
  have h2 : a * (1 - a) ≤ 1 := by nlinarith [ha.1, ha.2]
  constructor <;> linarith

private lemma abs_one_sub_abs_sub_le (a₁ b₁ a₂ b₂ : ℝ) :
    |(1 - |a₁ - b₁|) - (1 - |a₂ - b₂|)| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have h1 : (1 - |a₁ - b₁|) - (1 - |a₂ - b₂|) = |a₂ - b₂| - |a₁ - b₁| := by ring
  rw [h1]
  have htri : |(|a₂ - b₂| - |a₁ - b₁|)| ≤ |(a₂ - b₂) - (a₁ - b₁)| :=
    abs_abs_sub_abs_le_abs_sub (a₂ - b₂) (a₁ - b₁)
  have hsub : (a₂ - b₂) - (a₁ - b₁) = (a₂ - a₁) - (b₂ - b₁) := by ring
  rw [hsub] at htri
  exact htri.trans ((abs_sub (a₂ - a₁) (b₂ - b₁)).trans (by rw [abs_sub_comm a₂ a₁, abs_sub_comm b₂ b₁]))

private lemma abs_cross1d_sub_le {a₁ a₂ : ℝ} (h₁ : a₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : a₂ ∈ Set.Icc (0 : ℝ) 1) :
    |(1 + 2 * a₁ - 2 * a₁ ^ 2) / 4 - (1 + 2 * a₂ - 2 * a₂ ^ 2) / 4| ≤ (1 / 2 : ℝ) * |a₁ - a₂| := by
  have hid : (1 + 2 * a₁ - 2 * a₁ ^ 2) / 4 - (1 + 2 * a₂ - 2 * a₂ ^ 2) / 4
      = ((1 - (a₁ + a₂)) / 2) * (a₁ - a₂) := by ring
  rw [hid, abs_mul, abs_div]
  have hmid : |1 - (a₁ + a₂)| ≤ 1 := abs_le.mpr ⟨by linarith [h₁.2, h₂.2], by linarith [h₁.1, h₂.1]⟩
  have htwo : |(2 : ℝ)| = 2 := by norm_num
  rw [htwo]
  nlinarith [abs_nonneg (a₁ - a₂)]

/-- Coordinatewise Lipschitz bound for `pairFactorAvg` on `[0, 1]^d`. -/
theorem abs_pairFactorAvg_sub_le {d : ℕ} {a₁ b₁ a₂ b₂ : Fin d → ℝ}
    (ha₁ : ∀ k, a₁ k ∈ Set.Icc (0 : ℝ) 1) (hb₁ : ∀ k, b₁ k ∈ Set.Icc (0 : ℝ) 1)
    (ha₂ : ∀ k, a₂ k ∈ Set.Icc (0 : ℝ) 1) (hb₂ : ∀ k, b₂ k ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hda : ∀ k, |a₁ k - a₂ k| ≤ δ) (hdb : ∀ k, |b₁ k - b₂ k| ≤ δ) :
    |pairFactorAvg a₁ b₁ - pairFactorAvg a₂ b₂| ≤ (2 * (d : ℝ) / 2 ^ d) * δ := by
  rw [pairFactorAvg_eq_prod a₁ b₁, pairFactorAvg_eq_prod a₂ b₂, ← mul_sub, abs_mul]
  have hinv : |(1 : ℝ) / 2 ^ d| = 1 / 2 ^ d := abs_of_nonneg (by positivity)
  rw [hinv]
  have hprod := abs_finset_prod_sub_prod_le_sum (Finset.univ : Finset (Fin d))
    (fun k => 1 - |a₁ k - b₁ k|) (fun k => 1 - |a₂ k - b₂ k|)
    (fun k _ => one_sub_abs_mem_Icc (ha₁ k) (hb₁ k))
    (fun k _ => one_sub_abs_mem_Icc (ha₂ k) (hb₂ k))
  have hsum : (∑ k : Fin d, |(1 - |a₁ k - b₁ k|) - (1 - |a₂ k - b₂ k|)|)
      ≤ ∑ _k : Fin d, (2 * δ) := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact (abs_one_sub_abs_sub_le (a₁ k) (b₁ k) (a₂ k) (b₂ k)).trans (by linarith [hda k, hdb k])
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hle : (1 / (2 : ℝ) ^ d) * |∏ k : Fin d, (1 - |a₁ k - b₁ k|) - ∏ k : Fin d, (1 - |a₂ k - b₂ k|)|
      ≤ (1 / (2 : ℝ) ^ d) * ((d : ℝ) * (2 * δ)) :=
    mul_le_mul_of_nonneg_left (hprod.trans hsum) (by positivity)
  exact hle.trans (le_of_eq (by ring))

/-- Coordinatewise Lipschitz bound for `crossFactorAvg` on `[0, 1]^d`. -/
theorem abs_crossFactorAvg_sub_le {d : ℕ} {a₁ a₂ : Fin d → ℝ}
    (ha₁ : ∀ k, a₁ k ∈ Set.Icc (0 : ℝ) 1) (ha₂ : ∀ k, a₂ k ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hda : ∀ k, |a₁ k - a₂ k| ≤ δ) :
    |crossFactorAvg a₁ - crossFactorAvg a₂| ≤ ((d : ℝ) / 2) * δ := by
  rw [crossFactorAvg_eq_prod a₁, crossFactorAvg_eq_prod a₂]
  have hprod := abs_finset_prod_sub_prod_le_sum (Finset.univ : Finset (Fin d))
    (fun k => (1 + 2 * a₁ k - 2 * a₁ k ^ 2) / 4)
    (fun k => (1 + 2 * a₂ k - 2 * a₂ k ^ 2) / 4)
    (fun k _ => cross1d_mem_Icc (ha₁ k)) (fun k _ => cross1d_mem_Icc (ha₂ k))
  have hsum : (∑ k : Fin d, |(1 + 2 * a₁ k - 2 * a₁ k ^ 2) / 4 - (1 + 2 * a₂ k - 2 * a₂ k ^ 2) / 4|)
      ≤ ∑ _k : Fin d, ((1 / 2 : ℝ) * δ) := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact (abs_cross1d_sub_le (ha₁ k) (ha₂ k)).trans (by linarith [hda k])
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact hprod.trans (by linarith [hsum])

/-- **Uniform sup-norm stability of `omegaBarSqD`:** for any two samples `X, Y` in `[0, 1]^d`
with `∀ i k, |X i k - Y i k| ≤ δ`, `|ω̄²_d(X) - ω̄²_d(Y)| ≤ (2d / 2^d + d) · δ`. -/
theorem abs_omegaBarSqD_sub_le_of_linf {d n : ℕ} {X Y : Fin n → Fin d → ℝ}
    (hX : InCube X) (hY : InCube Y) {δ : ℝ} (hδ : 0 ≤ δ) (hdiff : ∀ i k, |X i k - Y i k| ≤ δ) :
    |omegaBarSqD X - omegaBarSqD Y| ≤ (2 * (d : ℝ) / 2 ^ d + (d : ℝ)) * δ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [omegaBarSqD_computing_formula X hX, omegaBarSqD_computing_formula Y hY]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      Finset.univ_eq_empty, Finset.sum_empty, mul_zero, sub_self, zero_add, abs_zero]
    positivity
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [omegaBarSqD_computing_formula X hX, omegaBarSqD_computing_formula Y hY]
    have hrew :
        ((1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, pairFactorAvg (X i) (X j)
          - (2 / (n : ℝ)) * ∑ i, crossFactorAvg (X i) + (1 / 3 : ℝ) ^ d)
        - ((1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, pairFactorAvg (Y i) (Y j)
          - (2 / (n : ℝ)) * ∑ i, crossFactorAvg (Y i) + (1 / 3 : ℝ) ^ d)
        = (1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, (pairFactorAvg (X i) (X j) - pairFactorAvg (Y i) (Y j))
          - (2 / (n : ℝ)) * ∑ i, (crossFactorAvg (X i) - crossFactorAvg (Y i)) := by
      simp only [Finset.sum_sub_distrib]
      ring
    rw [hrew]
    have ht1 : |(1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
          (pairFactorAvg (X i) (X j) - pairFactorAvg (Y i) (Y j))|
        ≤ (2 * (d : ℝ) / 2 ^ d) * δ := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hsum : |∑ i : Fin n, ∑ j : Fin n,
            (pairFactorAvg (X i) (X j) - pairFactorAvg (Y i) (Y j))|
          ≤ (n : ℝ) ^ 2 * ((2 * (d : ℝ) / 2 ^ d) * δ) := by
        calc
          |∑ i : Fin n, ∑ j : Fin n,
              (pairFactorAvg (X i) (X j) - pairFactorAvg (Y i) (Y j))|
              ≤ ∑ i : Fin n, |∑ j : Fin n, (pairFactorAvg (X i) (X j) - pairFactorAvg (Y i) (Y j))| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, ∑ j : Fin n, |pairFactorAvg (X i) (X j) - pairFactorAvg (Y i) (Y j)| :=
                Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ((2 * (d : ℝ) / 2 ^ d) * δ) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                  abs_pairFactorAvg_sub_le (hX i) (hX j) (hY i) (hY j) (hdiff i) (hdiff j)
          _ = (n : ℝ) ^ 2 * ((2 * (d : ℝ) / 2 ^ d) * δ) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
      calc
        (1 / (n : ℝ) ^ 2) * |∑ i : Fin n, ∑ j : Fin n,
              (pairFactorAvg (X i) (X j) - pairFactorAvg (Y i) (Y j))|
            ≤ (1 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 * ((2 * (d : ℝ) / 2 ^ d) * δ)) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (2 * (d : ℝ) / 2 ^ d) * δ := by field_simp [hn']
    have ht2 : |(2 / (n : ℝ)) * ∑ i : Fin n, (crossFactorAvg (X i) - crossFactorAvg (Y i))|
        ≤ (d : ℝ) * δ := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hsum : |∑ i : Fin n, (crossFactorAvg (X i) - crossFactorAvg (Y i))|
          ≤ (n : ℝ) * (((d : ℝ) / 2) * δ) := by
        calc
          |∑ i : Fin n, (crossFactorAvg (X i) - crossFactorAvg (Y i))|
              ≤ ∑ i : Fin n, |crossFactorAvg (X i) - crossFactorAvg (Y i)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, (((d : ℝ) / 2) * δ) :=
                Finset.sum_le_sum fun i _ => abs_crossFactorAvg_sub_le (hX i) (hY i) (hdiff i)
          _ = (n : ℝ) * (((d : ℝ) / 2) * δ) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        (2 / (n : ℝ)) * |∑ i : Fin n, (crossFactorAvg (X i) - crossFactorAvg (Y i))|
            ≤ (2 / (n : ℝ)) * ((n : ℝ) * (((d : ℝ) / 2) * δ)) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (d : ℝ) * δ := by field_simp [hn']
    exact (abs_sub _ _).trans (by linarith [ht1, ht2])

/-- **Lattice quantization stability of `omegaBarSqD`**: replacing each observation `X i`
in `[0, 1)^d` by its midpoint cell center on the `M^d` lattice changes `omegaBarSqD` by
at most `(d / 2^d + d / 2) / M`. -/
theorem abs_omegaBarSqD_midpointLattice_sub_le {d M n : ℕ} (hM : 0 < M)
    {X : Fin n → Fin d → ℝ} (hX : ∀ i k, X i k ∈ Set.Ico (0 : ℝ) 1)
    {G : Fin n → Fin d → Fin M}
    (hG : ∀ i k, |(X i k) - midpointLatticePoint (G i) k| ≤ 1 / (2 * (M : ℝ))) :
    |omegaBarSqD X - omegaBarSqD (fun i => midpointLatticePoint (G i))|
      ≤ (2 * (d : ℝ) / 2 ^ d + (d : ℝ)) / (2 * (M : ℝ)) := by
  have hXc : InCube X := fun i k => Set.Ico_subset_Icc_self (hX i k)
  have hGc := InCube_midpointLatticeSample hM G
  have hbd := abs_omegaBarSqD_sub_le_of_linf hXc hGc (by positivity) hG
  simpa [div_eq_mul_inv, mul_assoc] using hbd

end LatticeAndLipschitzExtension

/-! ## Stage IIIc: Analytic Extension — α-Mixing Covariance & Empirical Second Moment -/

section MixingExtension

/-- **Centered corner-indicator covariance bound** under single-sample α-mixing:
repackaging `abs_cov_indicatorCentered_le_phi` into `[0, 1]^d` index notation. -/
theorem abs_cov_cvmInd_le_four_alpha {d : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y : ℕ → Ω → Fin d → ℝ) (hYm : ∀ k, Measurable (Y k))
    {φ : ℕ → ℝ} (hmix : ∀ i j : ℕ, i ≠ j →
      @alphaMixCoef Ω m0 P (sampleSigma Y i) (sampleSigma Y j) ≤ φ (((i : ℤ) - (j : ℤ)).natAbs))
    (c : Corner d) (p : Fin d → ℝ) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) (i j : ℕ) (hij : i ≠ j) :
    |(∫ ω, indicatorCentered c p (Y i ω) * indicatorCentered c p (Y j ω) ∂P)
        - (∫ ω, indicatorCentered c p (Y i ω) ∂P) * (∫ ω, indicatorCentered c p (Y j ω) ∂P)|
      ≤ 4 * φ (((i : ℤ) - (j : ℤ)).natAbs) :=
  abs_cov_indicatorCentered_le_phi Y hYm hmix c c p p hp hp i j hij

/-- **Empirical corner-indicator variance under α-mixing:** for any sequence
`Y : ℕ → Ω → Fin d → ℝ` whose marginal laws have mean `cornerCdf c p` (centered
`indicatorCentered`), the empirical average second moment satisfies
`E[(n⁻¹ ∑_{i<n} indicatorCentered c p (Y i))²] ≤ 1/n + 4/n² ∑_{i≠j} φ(|i - j|)`. -/
theorem cvm_mixing_empirical_variance_le {d n : ℕ} (hn : 0 < n) {Ω : Type*} [m0 : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y : ℕ → Ω → Fin d → ℝ) (hYm : ∀ k, Measurable (Y k))
    (c : Corner d) (p : Fin d → ℝ) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1)
    (hcent : ∀ i : Fin n, ∫ ω, indicatorCentered c p (Y i ω) ∂P = 0)
    {φ : ℕ → ℝ} (_hφ0 : ∀ k, 0 ≤ φ k)
    (hmix : ∀ i j : ℕ, i ≠ j →
      @alphaMixCoef Ω m0 P (sampleSigma Y i) (sampleSigma Y j) ≤ φ (((i : ℤ) - (j : ℤ)).natAbs)) :
    ∫ ω, ((1 / (n : ℝ)) * ∑ i : Fin n, indicatorCentered c p (Y i ω)) ^ 2 ∂P
      ≤ 1 / (n : ℝ)
        + (4 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
            if i = j then (0 : ℝ) else φ (((i : ℤ) - (j : ℤ)).natAbs) := by
  have hmeas : ∀ i : Fin n, Measurable (fun ω => indicatorCentered c p (Y i ω)) :=
    fun i => (measurable_indicatorCentered c p).comp (hYm i)
  have hbd : ∀ i : Fin n, ∀ ω, |indicatorCentered c p (Y i ω)| ≤ 1 :=
    fun i ω => abs_indicatorCentered_le_one c p hp (Y i ω)
  have hint : ∀ i j : Fin n, Integrable
      (fun ω => indicatorCentered c p (Y i ω) * indicatorCentered c p (Y j ω)) P := by
    intro i j
    refine Integrable.of_bound ((hmeas i).mul (hmeas j)).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (indicatorCentered c p (Y i ω)), abs_nonneg (indicatorCentered c p (Y j ω)), hbd i ω, hbd j ω]
  have hexp : ∀ ω, ((1 / (n : ℝ)) * ∑ i : Fin n, indicatorCentered c p (Y i ω)) ^ 2
      = (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
          indicatorCentered c p (Y i ω) * indicatorCentered c p (Y j ω) := by
    intro ω
    rw [mul_pow, sq (∑ i : Fin n, _), Finset.sum_mul_sum, one_div_pow]
  simp_rw [hexp]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hint i j))]
  have hterm : ∀ i j : Fin n,
      ∫ ω, indicatorCentered c p (Y i ω) * indicatorCentered c p (Y j ω) ∂P
        ≤ (if i = j then (1 : ℝ) else 0)
          + 4 * (if i = j then (0 : ℝ) else φ (((i : ℤ) - (j : ℤ)).natAbs)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, mul_zero, add_zero]
      have hmono : ∫ ω, indicatorCentered c p (Y i ω) * indicatorCentered c p (Y i ω) ∂P
          ≤ ∫ _ω, (1 : ℝ) ∂P := by
        refine integral_mono (hint i i) (integrable_const _) fun ω => ?_
        have ha : |indicatorCentered c p (Y i ω)| ≤ 1 := hbd i ω
        rw [← sq]
        nlinarith [abs_le.mp ha]
      simpa using hmono
    · have hij' : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      have hcov := abs_cov_cvmInd_le_four_alpha Y hYm hmix c p hp i j hij'
      rw [hcent i, hcent j, mul_zero, sub_zero] at hcov
      simp only [hij, ite_false, zero_add]
      exact (le_abs_self _).trans hcov
  have hsum_bd :
      ∑ i : Fin n, ∫ ω, ∑ j : Fin n, indicatorCentered c p (Y i ω) * indicatorCentered c p (Y j ω) ∂P
        ≤ (n : ℝ) + 4 * ∑ i : Fin n, ∑ j : Fin n,
            if i = j then (0 : ℝ) else φ (((i : ℤ) - (j : ℤ)).natAbs) := by
    have hsplit : ∀ i : Fin n,
        ∫ ω, ∑ j : Fin n, indicatorCentered c p (Y i ω) * indicatorCentered c p (Y j ω) ∂P
          ≤ ∑ j : Fin n, ((if i = j then (1 : ℝ) else 0)
              + 4 * (if i = j then (0 : ℝ) else φ (((i : ℤ) - (j : ℤ)).natAbs))) := by
      intro i
      rw [integral_finsetSum Finset.univ (fun j _ => hint i j)]
      exact Finset.sum_le_sum fun j _ => hterm i j
    calc
      ∑ i : Fin n, ∫ ω, ∑ j : Fin n, indicatorCentered c p (Y i ω) * indicatorCentered c p (Y j ω) ∂P
          ≤ ∑ i : Fin n, ∑ j : Fin n, ((if i = j then (1 : ℝ) else 0)
              + 4 * (if i = j then (0 : ℝ) else φ (((i : ℤ) - (j : ℤ)).natAbs))) :=
            Finset.sum_le_sum fun i _ => hsplit i
      _ = (∑ i : Fin n, ∑ j : Fin n, if i = j then (1 : ℝ) else 0)
          + 4 * ∑ i : Fin n, ∑ j : Fin n,
              if i = j then (0 : ℝ) else φ (((i : ℤ) - (j : ℤ)).natAbs) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (n : ℝ) + 4 * ∑ i : Fin n, ∑ j : Fin n,
            if i = j then (0 : ℝ) else φ (((i : ℤ) - (j : ℤ)).natAbs) := by
            congr 1
            have hdiag : ∀ i : Fin n, (∑ j : Fin n, if i = j then (1 : ℝ) else 0) = 1 := by
              intro i
              simp [Finset.mem_univ]
            simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              mul_one]
  calc
    (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∫ ω, ∑ j : Fin n,
          indicatorCentered c p (Y i ω) * indicatorCentered c p (Y j ω) ∂P
        ≤ (1 / (n : ℝ) ^ 2) * ((n : ℝ) + 4 * ∑ i : Fin n, ∑ j : Fin n,
            if i = j then (0 : ℝ) else φ (((i : ℤ) - (j : ℤ)).natAbs)) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = 1 / (n : ℝ) + (4 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
          if i = j then (0 : ℝ) else φ (((i : ℤ) - (j : ℤ)).natAbs) := by
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp [hn']

end MixingExtension

/-! ## Stage IV: Measure-Theoretic Layer — Proper Statistical Test Existence Theorems -/

section ProperStatisticalTestExistence

/-! ### Measurability of family statistics -/

private lemma measurableSet_cornerLe_proj {α : Type*} [MeasurableSpace α] {d : ℕ}
    (c : Corner d) (f g : α → Fin d → ℝ)
    (hf : ∀ k, Measurable (fun a => f a k)) (hg : ∀ k, Measurable (fun a => g a k)) :
    MeasurableSet {a : α | cornerLe c (f a) (g a)} := by
  have hset : {a : α | cornerLe c (f a) (g a)}
      = ⋂ k : Fin d, {a : α | if c k then g a k ≤ f a k else f a k ≤ g a k} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, cornerLe]
  rw [hset]
  refine MeasurableSet.iInter fun k => ?_
  rcases Bool.eq_false_or_eq_true (c k) with hck | hck
  · simp only [hck, ite_true]
    exact measurableSet_le (hg k) (hf k)
  · simp only [hck, Bool.false_eq_true, ite_false]
    exact measurableSet_le (hf k) (hg k)

private lemma measurable_eval_coord {d n : ℕ} (i : Fin n) (k : Fin d) :
    Measurable (fun X : Fin n → Fin d → ℝ => X i k) := by
  have h1 : Measurable (fun X : Fin n → Fin d → ℝ => X i) := measurable_pi_apply i
  have h2 : Measurable (fun v : Fin d → ℝ => v k) := measurable_pi_apply k
  exact h2.comp h1

private lemma measurable_edf_proj {α : Type*} [MeasurableSpace α] {d n : ℕ}
    (c : Corner d) (F : α → Fin n → Fin d → ℝ)
    (hF : ∀ i k, Measurable (fun a => F a i k)) :
    Measurable (fun q : α × (Fin d → ℝ) => edf c (F q.1) q.2) := by
  unfold edf
  have heq : (fun q : α × (Fin d → ℝ) =>
      (((Finset.univ.filter (fun i => cornerLe c (F q.1 i) q.2)).card : ℕ) : ℝ))
      = fun q => ∑ i : Fin n, if cornerLe c (F q.1 i) q.2 then (1 : ℝ) else 0 := by
    funext q
    rw [Finset.card_filter]
    push_cast
    rfl
  refine Measurable.div_const ?_ _
  rw [heq]
  have hpi : ∀ k : Fin d, Measurable (fun x : Fin d → ℝ => x k) :=
    fun k => measurable_pi_apply k
  refine Finset.univ.measurable_sum fun i _ => ?_
  have hset : MeasurableSet {q : α × (Fin d → ℝ) | cornerLe c (F q.1 i) q.2} :=
    measurableSet_cornerLe_proj c (fun q : α × (Fin d → ℝ) => F q.1 i)
      (fun q : α × (Fin d → ℝ) => q.2)
      (fun k => (hF i k).comp measurable_fst)
      (fun k => (hpi k).comp measurable_snd)
  exact Measurable.ite hset measurable_const measurable_const

private lemma measurable_integral_unitCube_of_joint {α : Type*} [MeasurableSpace α] {d : ℕ}
    (g : α → (Fin d → ℝ) → ℝ)
    (hg : Measurable (fun q : α × (Fin d → ℝ) => g q.1 q.2)) :
    Measurable (fun a : α => ∫ x in unitCube d, g a x) := by
  have hcubeMeas : MeasurableSet (unitCube d) :=
    MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Icc
  have hcube : MeasurableSet {q : α × (Fin d → ℝ) | q.2 ∈ unitCube d} :=
    hcubeMeas.preimage measurable_snd
  have hind : StronglyMeasurable (fun q : α × (Fin d → ℝ) =>
      {q : α × (Fin d → ℝ) | q.2 ∈ unitCube d}.indicator (fun q => g q.1 q.2) q) :=
    (hg.indicator hcube).stronglyMeasurable
  have hmeas := hind.integral_prod_right' (ν := (volume : Measure (Fin d → ℝ)))
  have heq : (fun a : α =>
      ∫ x, {q : α × (Fin d → ℝ) | q.2 ∈ unitCube d}.indicator (fun q => g q.1 q.2) (a, x))
      = fun a => ∫ x in unitCube d, g a x := by
    funext a
    rw [← integral_indicator hcubeMeas]
    congr 1
  rw [heq] at hmeas
  exact hmeas.measurable

private lemma measurable_twoSampleCvmAtCorner_comp {α : Type*} [MeasurableSpace α] {d n m : ℕ}
    (c : Corner d) (F : α → Fin n → Fin d → ℝ) (G : α → Fin m → Fin d → ℝ)
    (hF : ∀ i k, Measurable (fun a => F a i k))
    (hG : ∀ j k, Measurable (fun a => G a j k)) :
    Measurable (fun a : α => twoSampleCvmAtCorner c (F a) (G a)) := by
  have h1 : Measurable (fun q : α × (Fin d → ℝ) => edf c (F q.1) q.2) :=
    measurable_edf_proj c F hF
  have h2 : Measurable (fun q : α × (Fin d → ℝ) => edf c (G q.1) q.2) :=
    measurable_edf_proj c G hG
  exact measurable_integral_unitCube_of_joint
    (fun a x => twoSampleEdfDiff c (F a) (G a) x ^ 2) ((h1.sub h2).pow_const 2)

private lemma measurable_omegaBarSqDTwoSample_comp {α : Type*} [MeasurableSpace α] {d n m : ℕ}
    (F : α → Fin n → Fin d → ℝ) (G : α → Fin m → Fin d → ℝ)
    (hF : ∀ i k, Measurable (fun a => F a i k))
    (hG : ∀ j k, Measurable (fun a => G a j k)) :
    Measurable (fun a : α => omegaBarSqDTwoSample (F a) (G a)) := by
  unfold omegaBarSqDTwoSample zimmermanAvg
  exact (Finset.univ.measurable_sum fun c _ =>
    measurable_twoSampleCvmAtCorner_comp c F G hF hG).div_const _

/-- Measurability of `twoSampleCvmAtCorner c · ·` on product sample spaces. -/
theorem measurable_twoSampleCvmAtCorner {d n m : ℕ} (c : Corner d) :
    Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin m → Fin d → ℝ) =>
      twoSampleCvmAtCorner c p.1 p.2) := by
  have hF : ∀ (i : Fin n) (k : Fin d),
      Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin m → Fin d → ℝ) => p.1 i k) :=
    fun i k => (measurable_eval_coord i k).comp measurable_fst
  have hG : ∀ (j : Fin m) (k : Fin d),
      Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin m → Fin d → ℝ) => p.2 j k) :=
    fun j k => (measurable_eval_coord j k).comp measurable_snd
  exact @measurable_twoSampleCvmAtCorner_comp
    ((Fin n → Fin d → ℝ) × (Fin m → Fin d → ℝ)) inferInstance d n m c
    (fun p => p.1) (fun p => p.2) hF hG

/-- Measurability of the origin-invariant two-sample CvM statistic `omegaBarSqDTwoSample`. -/
theorem measurable_omegaBarSqDTwoSample {d n m : ℕ} :
    Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin m → Fin d → ℝ) =>
      omegaBarSqDTwoSample p.1 p.2) := by
  unfold omegaBarSqDTwoSample zimmermanAvg
  exact (Finset.univ.measurable_sum fun c _ => measurable_twoSampleCvmAtCorner c).div_const _

/-- Measurability of the `k`-sample CvM statistic `omegaBarSqDKSample`. -/
theorem measurable_omegaBarSqDKSample {d n k : ℕ} (hk : 0 < k) :
    Measurable (fun X : Fin k → Fin n → Fin d → ℝ => omegaBarSqDKSample X) := by
  have heq : (fun X : Fin k → Fin n → Fin d → ℝ => omegaBarSqDKSample X)
      = fun X => (1 / (2 * (k : ℝ))) * ∑ r : Fin k, ∑ s : Fin k, omegaBarSqDTwoSample (X r) (X s) := by
    funext X
    exact omegaBarSqDKSample_eq_sum_twoSample hk X
  rw [heq]
  have hpi : ∀ r : Fin k, Measurable (fun X : Fin k → Fin n → Fin d → ℝ => X r) :=
    fun r => measurable_pi_apply r
  have hcoord : ∀ (r : Fin k) (i : Fin n) (l : Fin d),
      Measurable (fun X : Fin k → Fin n → Fin d → ℝ => X r i l) :=
    fun r i l => (measurable_eval_coord i l).comp (hpi r)
  have hpair : ∀ r s : Fin k,
      Measurable (fun X : Fin k → Fin n → Fin d → ℝ => omegaBarSqDTwoSample (X r) (X s)) :=
    fun r s => @measurable_omegaBarSqDTwoSample_comp
      (Fin k → Fin n → Fin d → ℝ) inferInstance d n n
      (fun X => X r) (fun X => X s) (hcoord r) (hcoord s)
  refine Measurable.const_mul ?_ _
  exact Finset.univ.measurable_sum fun r _ => Finset.univ.measurable_sum fun s _ => hpair r s

private lemma measurable_toroidalShift_coord {d n : ℕ} (s : Fin d → ℝ) (i : Fin n) (k : Fin d) :
    Measurable (fun X : Fin n → Fin d → ℝ => toroidalShiftDataset X s i k) := by
  unfold toroidalShiftDataset toroidalShift
  exact measurable_fract.comp ((measurable_eval_coord i k).add_const (s k))

/-- Measurability of `X ↦ toroidalShiftDataset X s` for any shift vector `s`. -/
theorem measurable_toroidalShiftDataset {d n : ℕ} (s : Fin d → ℝ) :
    Measurable (fun X : Fin n → Fin d → ℝ => toroidalShiftDataset X s) := by
  rw [measurable_pi_iff]
  intro i
  rw [measurable_pi_iff]
  intro k
  exact measurable_toroidalShift_coord s i k

/-- Measurability of the toroidal-shift stationarity CvM statistic `omegaBarSqDStationarity`. -/
theorem measurable_omegaBarSqDStationarity {d n : ℕ} (S : Finset (Fin d → ℝ)) :
    Measurable (fun X : Fin n → Fin d → ℝ => omegaBarSqDStationarity X S) := by
  have heq : (fun X : Fin n → Fin d → ℝ => omegaBarSqDStationarity X S)
      = fun X => ∑ s ∈ S, omegaBarSqDTwoSample X (toroidalShiftDataset X s) := by
    funext X
    exact omegaBarSqDStationarity_eq_sum_twoSample X S
  rw [heq]
  have hterm : ∀ s : Fin d → ℝ,
      Measurable (fun X : Fin n → Fin d → ℝ => omegaBarSqDTwoSample X (toroidalShiftDataset X s)) :=
    fun s => measurable_omegaBarSqDTwoSample_comp (fun X => X) (fun X => toroidalShiftDataset X s)
      (fun i k => measurable_eval_coord i k)
      (fun i k => measurable_toroidalShift_coord s i k)
  exact Finset.measurable_sum S fun s _ => hterm s

/-- Measurability of the fixed-split change-point CvM statistic `omegaBarSqDChangePoint`. -/
theorem measurable_omegaBarSqDChangePoint {d N k : ℕ} (hk : k ≤ N) :
    Measurable (fun X : Fin N → Fin d → ℝ => omegaBarSqDChangePoint hk X) := by
  have heq : (fun X : Fin N → Fin d → ℝ => omegaBarSqDChangePoint hk X)
      = fun X => omegaBarSqDTwoSample (prefixSample X k hk) (suffixSample X k hk) := by
    funext X
    exact omegaBarSqDChangePoint_eq_twoSample hk X
  rw [heq]
  exact measurable_omegaBarSqDTwoSample_comp
    (fun X => prefixSample X k hk) (fun X => suffixSample X k hk)
    (fun i l => by unfold prefixSample; exact measurable_eval_coord (Fin.castLE hk i) l)
    (fun j l => by
      unfold suffixSample
      exact measurable_eval_coord (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd k j)) l)

/-- Measurability of the continuum `[0, 1]^d` `d`-field independence statistic `dFieldContIndepCvM`. -/
theorem measurable_dFieldContIndepCvM {d n : ℕ} :
    Measurable (fun X : Fin n → Fin d → ℝ => dFieldContIndepCvM X) := by
  have hj : Measurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) =>
      dFieldCubeJointEdf q.1 q.2) := by
    have heq : (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) => dFieldCubeJointEdf q.1 q.2)
        = fun q => edf (c0 d) q.1 q.2 := by
      funext q
      exact dFieldCubeJointEdf_eq_edf q.1 q.2
    rw [heq]
    exact measurable_edf_proj (c0 d) (fun X => X) measurable_eval_coord
  have hm : Measurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) =>
      ∏ m : Fin d, dFieldCubeMargEdf q.1 m (q.2 m)) := by
    refine Finset.measurable_prod Finset.univ fun m _ => ?_
    unfold dFieldCubeMargEdf
    refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ => ?_) _
    have hXi : Measurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) => q.1 i m) :=
      (measurable_eval_coord i m).comp measurable_fst
    have hxm : Measurable (fun q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) => q.2 m) :=
      (measurable_pi_apply m).comp measurable_snd
    exact Measurable.ite (measurableSet_le hXi hxm) measurable_const measurable_const
  exact measurable_integral_unitCube_of_joint
    (fun X x => (dFieldCubeJointEdf X x - ∏ m : Fin d, dFieldCubeMargEdf X m (x m)) ^ 2)
    ((hj.sub hm).pow_const 2)

/-! ### Explicit positive alternative witnesses (non-degeneracy) -/

/-- Exact positive witness separating point mass at `0` from point mass at `1` in `d ≥ 1`. -/
theorem omegaBarSqDTwoSample_pos_witness {d n m : ℕ} (hd : 1 ≤ d) (hn : 0 < n) (hm : 0 < m) :
    0 < omegaBarSqDTwoSample (fun (_ : Fin n) (_ : Fin d) => (0 : ℝ))
      (fun (_ : Fin m) (_ : Fin d) => (1 : ℝ)) := by
  have hX : InCube (fun (_ : Fin n) (_ : Fin d) => (0 : ℝ)) := fun _ _ => ⟨le_rfl, zero_le_one⟩
  have hY : InCube (fun (_ : Fin m) (_ : Fin d) => (1 : ℝ)) := fun _ _ => ⟨zero_le_one, le_rfl⟩
  rw [omegaBarSqDTwoSample_product_formula _ _ hX hY]
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hxy : ∏ _k : Fin d, (1 - |(0 : ℝ) - 1|) = 0 := by
    have hk0 : Fin d := ⟨0, hd⟩
    refine Finset.prod_eq_zero (Finset.mem_univ hk0) ?_
    norm_num
  simp only [sub_self, abs_zero, sub_zero, Finset.prod_const_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hxy, mul_zero]
  positivity

/-- Exact positive witness for `dFieldBkrStat` at `d ≥ 2`, `n = 2` on the comonotone diagonal
`{(0,...,0), (1,...,1)}`. -/
theorem dFieldBkrStat_pos_witness_d2 {d : ℕ} (hd : 2 ≤ d) :
    0 < dFieldBkrStat (fun (_ : Fin d) (i : Fin 2) (_ : Unit) => (i : ℝ))
      (Finset.univ : Finset (Fin 2)) () := by
  have hs : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
  rw [dFieldBkrStat_computing_formula (by omega : 1 ≤ d) _ Finset.univ hs ()]
  have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
  rw [hcard]
  have hk0_joint :
      dFieldJointRankCount (fun (_ : Fin d) (i : Fin 2) (_ : Unit) => (i : ℝ))
        Finset.univ (0 : Fin 2) () = 1 := by
    unfold dFieldJointRankCount
    have hfilt : Finset.univ.filter
        (fun a : Fin 2 => ∀ _m : Fin d, (a : ℝ) ≤ ((0 : Fin 2) : ℝ)) = {0} := by
      ext a
      fin_cases a
      · simp
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          have h0 := h ⟨0, by omega⟩
          exfalso
          norm_num at h0
        · intro h
          exfalso
          have h' : (1 : ℕ) = 0 := congrArg Fin.val h
          omega
    rw [hfilt, Finset.card_singleton]
  have hk0_marg : ∀ m : Fin d,
      dFieldRankCount (fun (_ : Fin d) (i : Fin 2) (_ : Unit) => (i : ℝ)) m
        Finset.univ (0 : Fin 2) () = 1 := by
    intro m
    unfold dFieldRankCount
    have hfilt : Finset.univ.filter
        (fun a : Fin 2 => (a : ℝ) ≤ ((0 : Fin 2) : ℝ)) = {0} := by
      ext a
      fin_cases a <;> simp
    rw [hfilt, Finset.card_singleton]
  have h0_pos : 0 <
      ((2 : ℝ) ^ (d - 1) *
        (dFieldJointRankCount (fun (_ : Fin d) (i : Fin 2) (_ : Unit) => (i : ℝ))
          Finset.univ (0 : Fin 2) () : ℝ)
        - ∏ m : Fin d, (dFieldRankCount (fun (_ : Fin d) (i : Fin 2) (_ : Unit) => (i : ℝ)) m
          Finset.univ (0 : Fin 2) () : ℝ)) ^ 2 := by
    rw [hk0_joint]
    simp_rw [hk0_marg, Nat.cast_one, Finset.prod_const_one, mul_one]
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (2 : ℝ) ^ (d - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hne : (2 : ℝ) ^ (d - 1) - 1 ≠ 0 := by linarith
    exact sq_pos_of_ne_zero hne
  have hsum_pos : 0 < ∑ k : Fin 2,
      ((2 : ℝ) ^ (d - 1) *
        (dFieldJointRankCount (fun (_ : Fin d) (i : Fin 2) (_ : Unit) => (i : ℝ))
          Finset.univ k () : ℝ)
        - ∏ m : Fin d, (dFieldRankCount (fun (_ : Fin d) (i : Fin 2) (_ : Unit) => (i : ℝ)) m
          Finset.univ k () : ℝ)) ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0, Finset.mem_univ _, h0_pos⟩
  exact div_pos hsum_pos (by positivity)

/-! ### Bundled proper statistical test existence theorems -/

/-- **Existence of a proper origin-invariant two-sample CvM test**:
supplies a measurable, nonnegative, full-hyperoctahedral `B_d`-invariant,
`O((n+m)^2 d)` closed-form statistic vanishing on identical samples, strictly
positive on separated samples (`d ≥ 1`), and achieving exact tie-robust
finite-sample level-`α` Monte Carlo size control for every `0 ≤ α ≤ 1`. -/
theorem exists_proper_twoSample_cvm_test {d n m : ℕ} (hd : 1 ≤ d) (hn : 0 < n) (hm : 0 < m) :
    ∃ T : (Fin n → Fin d → ℝ) × (Fin m → Fin d → ℝ) → ℝ,
      Measurable T ∧
      (∀ p, 0 ≤ T p) ∧
      (∀ X Y, InCube X → InCube Y → ∀ b : Corner d, ∀ σ : Equiv.Perm (Fin d),
        T (reflectSample b (permCoordsSample σ X), reflectSample b (permCoordsSample σ Y)) = T (X, Y)) ∧
      (∀ hnm : n = m, ∀ X : Fin n → Fin d → ℝ,
        T (X, fun i => X (Fin.cast hnm.symm i)) = 0) ∧
      (∃ p : (Fin n → Fin d → ℝ) × (Fin m → Fin d → ℝ),
        InCube p.1 ∧ InCube p.2 ∧ 0 < T p) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {M : ℕ} [NeZero M] (Z : Fin M → Ω → (Fin n → Fin d → ℝ) × (Fin m → Fin d → ℝ)),
        (∀ i, Measurable (Z i)) → iIndepFun Z P → (∀ i, IdentDistrib (Z i) (Z 0) P P) →
        ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
          P {ω | tuplePValue (fun i ω => T (Z i ω)) 0 ω ≤ a} ≤ ENNReal.ofReal a) := by
  refine ⟨fun p => omegaBarSqDTwoSample p.1 p.2, measurable_omegaBarSqDTwoSample,
    fun p => omegaBarSqDTwoSample_nonneg p.1 p.2,
    fun X Y hX hY b σ => omegaBarSqDTwoSample_hyperoctahedral_invariant b σ X Y hX hY,
    ?_, ?_, ?_⟩
  · intro hnm X
    subst hnm
    simpa using omegaBarSqDTwoSample_self X
  · refine ⟨(fun _ _ => 0, fun _ _ => 1), fun _ _ => ⟨le_rfl, zero_le_one⟩,
      fun _ _ => ⟨zero_le_one, le_rfl⟩, omegaBarSqDTwoSample_pos_witness hd hn hm⟩
  · intro Ω _ P _ M _ Z hZ hind hid a ha0 ha1
    exact monteCarlo_test_valid Z hZ hind hid (fun p => omegaBarSqDTwoSample p.1 p.2)
      measurable_omegaBarSqDTwoSample a ha0 ha1

/-- **Existence of a proper origin-invariant `k`-sample CvM test**:
measurable, nonnegative, `S_k` sample-permutation invariant, `B_d` coordinate-hyperoctahedral
invariant, zero when all `k` samples coincide, strictly positive on separated groups (`k ≥ 2`),
and finite-sample valid via Monte Carlo at every level `0 ≤ α ≤ 1`. -/
theorem exists_proper_kSample_cvm_test {d n k : ℕ} (hd : 1 ≤ d) (hn : 0 < n) (hk : 2 ≤ k) :
    ∃ T : (Fin k → Fin n → Fin d → ℝ) → ℝ,
      Measurable T ∧
      (∀ X, 0 ≤ T X) ∧
      (∀ X (π : Equiv.Perm (Fin k)), T (fun r => X (π r)) = T X) ∧
      (∀ X, (∀ r, InCube (X r)) → ∀ b : Corner d, ∀ σ : Equiv.Perm (Fin d),
        T (fun r => reflectSample b (permCoordsSample σ (X r))) = T X) ∧
      (∀ X0 : Fin n → Fin d → ℝ, T (fun _ => X0) = 0) ∧
      (∃ X, (∀ r, InCube (X r)) ∧ 0 < T X) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {M : ℕ} [NeZero M] (Z : Fin M → Ω → Fin k → Fin n → Fin d → ℝ),
        (∀ i, Measurable (Z i)) → iIndepFun Z P → (∀ i, IdentDistrib (Z i) (Z 0) P P) →
        ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
          P {ω | tuplePValue (fun i ω => T (Z i ω)) 0 ω ≤ a} ≤ ENNReal.ofReal a) := by
  have hkpos : 0 < k := by omega
  refine ⟨omegaBarSqDKSample, measurable_omegaBarSqDKSample hkpos, omegaBarSqDKSample_nonneg,
    omegaBarSqDKSample_perm, ?_, fun X0 => omegaBarSqDKSample_const X0 hkpos, ?_, ?_⟩
  · intro X hX b σ
    rw [omegaBarSqDKSample_reflection_invariant b _ (fun r => InCube_permCoordsSample σ (hX r)),
      omegaBarSqDKSample_permCoords_invariant hkpos σ X hX]
  · let r0 : Fin k := ⟨0, hkpos⟩
    let r1 : Fin k := ⟨1, hk⟩
    let Xalt : Fin k → Fin n → Fin d → ℝ :=
      fun r _ _ => if r = r0 then (0 : ℝ) else 1
    have hXalt : ∀ r, InCube (Xalt r) := fun r _ _ => by
      by_cases h : r = r0 <;> simp [Xalt, h, zero_le_one]
    refine ⟨Xalt, hXalt, ?_⟩
    rw [omegaBarSqDKSample_eq_sum_twoSample hkpos]
    have hpos_pair : 0 < omegaBarSqDTwoSample (Xalt r0) (Xalt r1) := by
      have h0 : Xalt r0 = fun (_ : Fin n) (_ : Fin d) => (0 : ℝ) := by
        funext i l; simp [Xalt]
      have h1 : Xalt r1 = fun (_ : Fin n) (_ : Fin d) => (1 : ℝ) := by
        funext i l
        have hne : r1 ≠ r0 := by simp [r1, r0, Fin.ext_iff]
        simp [Xalt, hne]
      rw [h0, h1]
      exact omegaBarSqDTwoSample_pos_witness hd hn hn
    have hsum : 0 < ∑ r : Fin k, ∑ s : Fin k, omegaBarSqDTwoSample (Xalt r) (Xalt s) :=
      Finset.sum_pos' (fun r _ => Finset.sum_nonneg fun s _ => omegaBarSqDTwoSample_nonneg _ _)
        ⟨r0, Finset.mem_univ _, Finset.sum_pos' (fun s _ => omegaBarSqDTwoSample_nonneg _ _)
          ⟨r1, Finset.mem_univ _, hpos_pair⟩⟩
    exact mul_pos (by positivity) hsum
  · intro Ω _ P _ M _ Z hZ hind hid a ha0 ha1
    exact monteCarlo_test_valid Z hZ hind hid omegaBarSqDKSample
      (measurable_omegaBarSqDKSample hkpos) a ha0 ha1

/-- **Existence of a proper multivariate `d`-field rank independence test**:
for `d ≥ 2`, `n = 2`, supplies `dFieldBkrStat` which is measurable, bounded in `[0, 1]`,
strictly monotone coordinate-invariant, `S_d` field-permutation invariant, `d = 2` backward
compatible with `bkrStat`, null-expectation-factoring and permutation-invariant under
`iIndepFun`, strictly positive on the comonotone diagonal, and tie-robust Monte Carlo valid. -/
theorem exists_proper_dField_indep_cvm_test {d : ℕ} (hd : 2 ≤ d) :
    ∃ T : (Fin d → Fin 2 → ℝ) → ℝ,
      Measurable T ∧
      (∀ x, 0 ≤ T x ∧ T x ≤ 1) ∧
      (∀ (f : Fin d → ℝ → ℝ), (∀ m, StrictMono (f m)) →
        ∀ x, T (fun m i => f m (x m i)) = T x) ∧
      (∀ (σ : Equiv.Perm (Fin d)) x, T (fun m => x (σ m)) = T x) ∧
      (∃ x : Fin d → Fin 2 → ℝ, 0 < T x) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {M : ℕ} [NeZero M] (Z : Fin M → Ω → Fin d → Fin 2 → ℝ),
        (∀ i, Measurable (Z i)) → iIndepFun Z P → (∀ i, IdentDistrib (Z i) (Z 0) P P) →
        ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
          P {ω | tuplePValue (fun i ω => T (Z i ω)) 0 ω ≤ a} ≤ ENNReal.ofReal a) := by
  let T : (Fin d → Fin 2 → ℝ) → ℝ :=
    fun x => dFieldBkrStat (fun m i (_ : Unit) => x m i) (Finset.univ : Finset (Fin 2)) ()
  have hTm : Measurable T := measurable_dFieldBkrStat Finset.univ
  have hs : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ _⟩
  refine ⟨T, hTm, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨dFieldBkrStat_nonneg _ _ (), dFieldBkrStat_le_one _ _ ()⟩
  · intro f hf x
    dsimp only [T]
    exact dFieldBkrStat_comp_strictMono (fun m i (_ : Unit) => x m i) Finset.univ () hf
  · intro σ x
    dsimp only [T]
    exact dFieldBkrStat_permFields_invariant (by omega) σ
      (fun m i (_ : Unit) => x m i) Finset.univ hs ()
  · refine ⟨fun (_ : Fin d) (i : Fin 2) => (i : ℝ), dFieldBkrStat_pos_witness_d2 hd⟩
  · intro Ω _ P _ M _ Z hZ hind hid a ha0 ha1
    exact monteCarlo_test_valid Z hZ hind hid T hTm a ha0 ha1

/-- **Existence of a proper toroidal-shift stationarity CvM test**:
measurable, nonnegative, vanishes on `{0}` inside `[0, 1)^d`, strictly positive on the
non-stationary origin mass under half-shift `{fun _ => 1/2}` (`d ≥ 1, n ≥ 1`), and finite-sample
Monte Carlo valid. -/
theorem exists_proper_stationarity_cvm_test {d n : ℕ} (hd : 1 ≤ d) (hn : 0 < n)
    (S : Finset (Fin d → ℝ)) :
    ∃ T : (Fin n → Fin d → ℝ) → ℝ,
      Measurable T ∧
      (∀ X, 0 ≤ T X) ∧
      (∀ X, (∀ i k, X i k ∈ Set.Ico (0 : ℝ) 1) → S = {(fun _ => (0 : ℝ))} → T X = 0) ∧
      (S = {(fun _ => (1 / 2 : ℝ))} →
        ∃ X : Fin n → Fin d → ℝ, InCube X ∧ 0 < T X) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {M : ℕ} [NeZero M] (Z : Fin M → Ω → Fin n → Fin d → ℝ),
        (∀ i, Measurable (Z i)) → iIndepFun Z P → (∀ i, IdentDistrib (Z i) (Z 0) P P) →
        ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
          P {ω | tuplePValue (fun i ω => T (Z i ω)) 0 ω ≤ a} ≤ ENNReal.ofReal a) := by
  refine ⟨fun X => omegaBarSqDStationarity X S, measurable_omegaBarSqDStationarity S,
    fun X => omegaBarSqDStationarity_nonneg X S, ?_, ?_, ?_⟩
  · intro X hX hS
    subst hS
    exact omegaBarSqDStationarity_singleton_zero X hX
  · intro hS
    subst hS
    let X : Fin n → Fin d → ℝ := fun _ _ => 0
    have hX : InCube X := fun _ _ => ⟨le_rfl, zero_le_one⟩
    refine ⟨X, hX, ?_⟩
    dsimp only
    rw [omegaBarSqDStationarity_product_formula X {(fun _ => (1 / 2 : ℝ))} hX,
      Finset.sum_singleton]
    have hshift : ∀ j k, toroidalShiftDataset X (fun _ => (1 / 2 : ℝ)) j k = (1 / 2 : ℝ) := by
      intro j k
      unfold toroidalShiftDataset toroidalShift
      have hmem : (0 + (1 / 2 : ℝ)) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      rw [show X j k = 0 from rfl, fract_eq_self_of_mem_Ico hmem]
      ring
    simp_rw [hshift]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h2 : (1 / 2 : ℝ) ^ d < 1 := by
      calc (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
        _ < 1 := by norm_num
    have hsum1 : ∑ i : Fin n, ∑ j : Fin n, ∏ _k : Fin d, (1 - |(0 : ℝ) - 0|) = (n : ℝ) ^ 2 := by
      simp [sq]
    have hsum2 : ∑ i : Fin n, ∑ j : Fin n, ∏ _k : Fin d, (1 - |(0 : ℝ) - 1 / 2|)
        = (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ d := by
      simp only [zero_sub, abs_neg, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]
      ring
    have hsum3 : ∑ i : Fin n, ∑ j : Fin n, ∏ _k : Fin d, (1 - |(1 / 2 : ℝ) - 1 / 2|) = (n : ℝ) ^ 2 := by
      simp [sq]
    simp only [show ∀ j k, X j k = (0 : ℝ) from fun _ _ => rfl]
    rw [hsum1, hsum2, hsum3]
    have hval : (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 - (2 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ d)
        + (1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 = 2 * (1 - (1 / 2 : ℝ) ^ d) := by
      field_simp [hn']
      ring
    rw [hval]
    exact mul_pos (by positivity) (mul_pos (by norm_num) (sub_pos.mpr h2))
  · intro Ω _ P _ M _ Z hZ hind hid a ha0 ha1
    exact monteCarlo_test_valid Z hZ hind hid (fun X => omegaBarSqDStationarity X S)
      (measurable_omegaBarSqDStationarity S) a ha0 ha1

/-- **Existence of a proper origin-invariant fixed-split change-point CvM test**:
measurable, nonnegative, `B_d` hyperoctahedral invariant, strictly positive across a step
change from `0` to `1` (`1 ≤ k < N`), and finite-sample permutation/Monte Carlo valid. -/
theorem exists_proper_changePoint_cvm_test {d N k : ℕ} (hd : 1 ≤ d) (hk0 : 0 < k) (hkN : k < N) :
    ∃ T : (Fin N → Fin d → ℝ) → ℝ,
      Measurable T ∧
      (∀ X, 0 ≤ T X) ∧
      (∀ X, InCube X → ∀ b : Corner d, ∀ σ : Equiv.Perm (Fin d),
        T (reflectSample b (permCoordsSample σ X)) = T X) ∧
      (∃ X : Fin N → Fin d → ℝ, InCube X ∧ 0 < T X) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {M : ℕ} [NeZero M] (Z : Fin M → Ω → Fin N → Fin d → ℝ),
        (∀ i, Measurable (Z i)) → iIndepFun Z P → (∀ i, IdentDistrib (Z i) (Z 0) P P) →
        ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
          P {ω | tuplePValue (fun i ω => T (Z i ω)) 0 ω ≤ a} ≤ ENNReal.ofReal a) := by
  have hk : k ≤ N := hkN.le
  refine ⟨omegaBarSqDChangePoint hk, measurable_omegaBarSqDChangePoint hk,
    omegaBarSqDChangePoint_nonneg hk, ?_, ?_, ?_⟩
  · intro X hX b σ
    rw [omegaBarSqDChangePoint_reflection_invariant b hk _ (InCube_permCoordsSample σ hX),
      omegaBarSqDChangePoint_eq_twoSample, omegaBarSqDChangePoint_eq_twoSample]
    exact omegaBarSqDTwoSample_permCoords_invariant σ (prefixSample X k hk) (suffixSample X k hk)
      (InCube_prefixSample hk hX) (InCube_suffixSample hk hX)
  · let Xalt : Fin N → Fin d → ℝ := fun i _ => if (i : ℕ) < k then 0 else 1
    have hXalt : InCube Xalt := fun i _ => by
      by_cases hi : (i : ℕ) < k <;> simp [Xalt, hi, zero_le_one]
    refine ⟨Xalt, hXalt, ?_⟩
    rw [omegaBarSqDChangePoint_eq_twoSample]
    have hpref : prefixSample Xalt k hk = fun (_ : Fin k) (_ : Fin d) => (0 : ℝ) := by
      funext i _
      simp [Xalt, prefixSample, i.isLt]
    have hsuf : suffixSample Xalt k hk = fun (_ : Fin (N - k)) (_ : Fin d) => (1 : ℝ) := by
      funext j _
      have hge : ¬ (k + (j : ℕ) < k) := by omega
      simp [Xalt, suffixSample, hge]
    rw [hpref, hsuf]
    exact omegaBarSqDTwoSample_pos_witness hd hk0 (Nat.sub_pos_of_lt hkN)
  · intro Ω _ P _ M _ Z hZ hind hid a ha0 ha1
    exact monteCarlo_test_valid Z hZ hind hid (omegaBarSqDChangePoint hk)
      (measurable_omegaBarSqDChangePoint hk) a ha0 ha1

/-- **Existence of a proper irregular-window origin-invariant CSR CvM test**:
for any measurable window `W ⊆ ℝ^d` with `IsProbabilityMeasure (windowLaw W)`, `(n : ℝ) * omegaWD W`
is measurable, nonnegative, specializes to `n * omegaBarSqD` on `[0, 1]^d`, has exact finite-sample
null mean `2^{-d} ∑_c ∫_{[0,1]^d} p_{W,c}(1 - p_{W,c}) dx`, is strictly positive on `W = unitCube d`
at `n = 1` (`d ≥ 1`), and achieves exact tie-robust finite-sample level-`α` Monte Carlo control. -/
theorem exists_proper_window_csr_cvm_test {d n : ℕ} (hd : 1 ≤ d) (hn : 0 < n)
    (W : Set (Fin d → ℝ)) [IsProbabilityMeasure (windowLaw W)] :
    ∃ T : (Fin n → Fin d → ℝ) → ℝ,
      Measurable T ∧
      (∀ X, 0 ≤ T X) ∧
      (∫ X : Fin n → Fin d → ℝ, T X ∂(Measure.pi fun _ : Fin n => windowLaw W)
        = (1 / 2 ^ d) * ∑ c : Corner d, ∫ x in unitCube d, pW W c x * (1 - pW W c x)) ∧
      (n = 1 → W = unitCube d → ∃ X : Fin n → Fin d → ℝ, InCube X ∧ 0 < T X) ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {M : ℕ} [NeZero M] (Z : Fin M → Ω → Fin n → Fin d → ℝ),
        (∀ i, Measurable (Z i)) → iIndepFun Z P → (∀ i, IdentDistrib (Z i) (Z 0) P P) →
        ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
          P {ω | tuplePValue (fun i ω => T (Z i ω)) 0 ω ≤ a} ≤ ENNReal.ofReal a) := by
  refine ⟨fun X => (n : ℝ) * omegaWD W X,
    (measurable_omegaWD W).const_mul (n : ℝ), ?_, exact_window_null_mean W hn, ?_,
    window_monteCarlo_valid W⟩
  · intro X
    apply mul_nonneg (Nat.cast_nonneg n)
    unfold omegaWD zimmermanAvg
    exact div_nonneg (Finset.sum_nonneg fun c _ => (cvmAtCornerW_mem W hn c X).1) (by positivity)
  · rintro rfl rfl
    refine ⟨fun _ _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
    dsimp only
    rw [Nat.cast_one, one_mul, omegaWD_unitCube]
    exact omegaBarSqD_single_point_origin_pos hd

end ProperStatisticalTestExistence

/-! ## Stage V: Donsker Bracketing-Entropy Bridge, General-`d` Orthant Process Embedding,
    and `d`-Parameter Orthant-Bridge FDD Covariance -/

section DonskerAndBracketingBridge

/-- Explicit polynomial-in-`1/ε` bracketing cover count `(2 * (d / ε + 2)) ^ d` for the
`2^d`-corner indicator class in dimension `d ≥ 1`. -/
noncomputable def cvmBracketCount (d : ℕ) (ε : ℝ) : ℝ :=
  (2 * ((d : ℝ) / ε + 2)) ^ d

theorem cvmBracketCount_ge_one {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    1 ≤ cvmBracketCount d ε := by
  unfold cvmBracketCount
  have hbase : (1 : ℝ) ≤ 2 * ((d : ℝ) / ε + 2) := by
    have hdiv : (0 : ℝ) ≤ (d : ℝ) / ε := div_nonneg (Nat.cast_nonneg d) hε.1.le
    linarith
  exact one_le_pow₀ hbase

/-- **Donsker bracketing-entropy integral converges in every dimension `d`:**
$$\int_0^1 \sqrt{\log \mathrm{cvmBracketCount}(d, \varepsilon)}\,d\varepsilon < \infty.$$
Discharges the `entropyIntegrable` field of `EmpiricalProcess/Entropy.lean`'s
`BracketingEntropy` structure for the `2^d`-corner orthant class. -/
theorem cvmBracketingEntropy_integrableOn (d : ℕ) :
    IntegrableOn (fun ε => Real.sqrt (Real.log (cvmBracketCount d ε))) (Set.Ioo (0 : ℝ) 1) := by
  let C : ℝ := Real.sqrt ((d : ℝ) * (2 * ((d : ℝ) + 2)))
  have hg : IntegrableOn (fun ε : ℝ => C * ε ^ (-(1 : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)).mpr (by norm_num)).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun ε : ℝ => Real.sqrt (Real.log (cvmBracketCount d ε)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    apply Measurable.aestronglyMeasurable
    unfold cvmBracketCount
    fun_prop
  refine hg.mono' hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards with ε hε
  obtain ⟨hε0, hε1⟩ := hε
  have hbase_ge : (1 : ℝ) ≤ 2 * ((d : ℝ) / ε + 2) := by
    have hdiv : (0 : ℝ) ≤ (d : ℝ) / ε := div_nonneg (Nat.cast_nonneg d) hε0.le
    linarith
  have hbase_pos : 0 < 2 * ((d : ℝ) / ε + 2) := lt_of_lt_of_le zero_lt_one hbase_ge
  have hlog_base : Real.log (2 * ((d : ℝ) / ε + 2)) ≤ 2 * ((d : ℝ) + 2) / ε := by
    have h1 : Real.log (2 * ((d : ℝ) / ε + 2)) ≤ 2 * ((d : ℝ) / ε + 2) - 1 :=
      Real.log_le_sub_one_of_pos hbase_pos
    have h2 : 2 ≤ 2 / ε := by
      have : (2 : ℝ) * ε ≤ 2 := by nlinarith
      exact (le_div_iff₀ hε0).mpr this
    have heq : 2 * ((d : ℝ) / ε + 2) = 2 * (d : ℝ) / ε + 4 := by ring
    have h4 : (4 : ℝ) - 1 ≤ 4 / ε := by
      have : 3 * ε ≤ 4 := by nlinarith
      linarith [(le_div_iff₀ hε0).mpr this]
    have hsum : 2 * ((d : ℝ) / ε + 2) - 1 ≤ 2 * ((d : ℝ) + 2) / ε := by
      calc 2 * ((d : ℝ) / ε + 2) - 1
          = 2 * (d : ℝ) / ε + (4 - 1) := by ring
        _ ≤ 2 * (d : ℝ) / ε + 4 / ε := by linarith [h4]
        _ = 2 * ((d : ℝ) + 2) / ε := by ring
    exact h1.trans hsum
  have hlog_pow : Real.log (cvmBracketCount d ε)
      ≤ ((d : ℝ) * (2 * ((d : ℝ) + 2))) * (1 / ε) := by
    unfold cvmBracketCount
    rw [Real.log_pow]
    have hmul := mul_le_mul_of_nonneg_left hlog_base (Nat.cast_nonneg d)
    calc (d : ℝ) * Real.log (2 * ((d : ℝ) / ε + 2))
        ≤ (d : ℝ) * (2 * ((d : ℝ) + 2) / ε) := hmul
      _ = ((d : ℝ) * (2 * ((d : ℝ) + 2))) * (1 / ε) := by ring
  have hsqrt : Real.sqrt (Real.log (cvmBracketCount d ε)) ≤ C * ε ^ (-(1 : ℝ) / 2) := by
    calc Real.sqrt (Real.log (cvmBracketCount d ε))
        ≤ Real.sqrt (((d : ℝ) * (2 * ((d : ℝ) + 2))) * (1 / ε)) := Real.sqrt_le_sqrt hlog_pow
      _ = Real.sqrt ((d : ℝ) * (2 * ((d : ℝ) + 2))) * Real.sqrt (1 / ε) :=
          Real.sqrt_mul (by positivity) (1 / ε)
      _ = C * ε ^ (-(1 : ℝ) / 2) := by
          have heq : Real.sqrt (1 / ε) = ε ^ (-(1 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg_one ε, ← Real.rpow_mul hε0.le]
            norm_num
          rw [heq]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact hsqrt

/-- Explicit kernel-discharged `BracketingEntropy` certificate (connecting `CvM` to
`EmpiricalProcess/Entropy.lean`) for any probability measure `P` on `ℝ^d` (`d ≥ 1`). -/
noncomputable def cvmBracketingEntropyInstance (d : ℕ) (_hd : 1 ≤ d)
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] :
    BracketingEntropy (Fin d → ℝ) inferInstance P where
  bracketCount := cvmBracketCount d
  bracketCount_ge_one := fun _ hε => cvmBracketCount_ge_one _hd hε
  entropyIntegrable := cvmBracketingEntropy_integrableOn d

/-- **Donsker bracketing-entropy integrability projection** via
`donsker_of_bracketingEntropy` (`EmpiricalProcess/Entropy.lean`). -/
theorem cvm_donsker_bracketing_entropy_finite (d : ℕ) (hd : 1 ≤ d)
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] :
    IntegrableOn (fun ε => Real.sqrt (Real.log ((cvmBracketingEntropyInstance d hd P).bracketCount ε)))
      (Set.Ioo (0 : ℝ) 1) :=
  donsker_of_bracketingEntropy inferInstance (cvmBracketingEntropyInstance d hd P)

/-! ### General-`d` orthant and marginal-process embedding into `CvMIndex d` -/

/-- The `CvMIndex d` index for the lower orthant threshold `p : Fin d → [0, 1]`. -/
def orthantIndex {d : ℕ} (p : Fin d → Set.Icc (0 : ℝ) 1) : CvMIndex d :=
  (c0 d, p)

theorem cvmInd_orthantIndex {d : ℕ} (p : Fin d → Set.Icc (0 : ℝ) 1) (a : Fin d → ℝ) :
    cvmInd (orthantIndex p) a = if (∀ m : Fin d, a m ≤ (p m : ℝ)) then 1 else 0 := by
  unfold cvmInd orthantIndex
  refine if_congr ?_ rfl rfl
  simp [cornerLe, c0, CvMIndex.pt]

theorem cornerCdf_orthantIndex {d : ℕ} (p : Fin d → Set.Icc (0 : ℝ) 1) :
    cornerCdf (orthantIndex p).1 (orthantIndex p).pt = ∏ m : Fin d, (p m : ℝ) := by
  unfold orthantIndex cornerCdf CvMIndex.pt
  simp [c0]

/-- Embed a single-coordinate marginal threshold `(m, t)` into `CvMIndex d` by setting all
other coordinates to `1`. -/
def marginalOrthantIndex {d : ℕ} (m : Fin d) (t : Set.Icc (0 : ℝ) 1) : CvMIndex d :=
  (c0 d, fun k => if k = m then t else ⟨1, zero_le_one, le_rfl⟩)

theorem cornerCdf_marginalOrthantIndex {d : ℕ} (m : Fin d) (t : Set.Icc (0 : ℝ) 1) :
    cornerCdf (marginalOrthantIndex m t).1 (marginalOrthantIndex m t).pt = (t : ℝ) := by
  unfold marginalOrthantIndex cornerCdf CvMIndex.pt
  have hprod : (∏ k : Fin d, (if (c0 d k = true) then
      1 - ((if k = m then t else ⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) : ℝ)
      else ((if k = m then t else ⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) : ℝ)))
      = ∏ k : Fin d, (if k = m then (t : ℝ) else 1) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [c0]
    split_ifs <;> simp
  simp only [c0, Bool.false_eq_true, ite_false] at hprod ⊢
  rw [show (∏ k : Fin d, ((if k = m then t else ⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) : ℝ))
      = ∏ k : Fin d, (if k = m then (t : ℝ) else 1) from by
    refine Finset.prod_congr rfl fun k _ => by split_ifs <;> rfl]
  simp [Finset.prod_ite_eq']

theorem edf_marginalOrthantIndex_eq_dFieldCubeMargEdf {d n : ℕ} (X : Fin n → Fin d → ℝ)
    (hX : InCube X) (m : Fin d) (t : Set.Icc (0 : ℝ) 1) :
    edf (c0 d) X (marginalOrthantIndex m t).pt = dFieldCubeMargEdf X m (t : ℝ) := by
  unfold edf dFieldCubeMargEdf marginalOrthantIndex CvMIndex.pt
  have hfilt : (Finset.univ.filter fun i : Fin n =>
      cornerLe (c0 d) (X i) (fun k => ((if k = m then t else ⟨1, zero_le_one, le_rfl⟩ :
        Set.Icc (0 : ℝ) 1) : ℝ)))
      = Finset.univ.filter fun i : Fin n => X i m ≤ (t : ℝ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cornerLe, c0, Bool.false_eq_true,
      ite_false]
    constructor
    · intro h
      simpa using h m
    · intro hm k
      by_cases hkm : k = m
      · subst hkm; simpa using hm
      · simpa [hkm] using (hX i k).2
  rw [hfilt, Finset.card_filter]
  push_cast
  rw [div_eq_inv_mul]

/-! ### General-`d` lower-orthant FDD covariance (Donsker FDD half in `ℝ^d`) -/

/-- Lower-orthant indicator `1_{a ≤ p}` on `Fin d → ℝ`. -/
noncomputable def orthantInd {d : ℕ} (p a : Fin d → ℝ) : ℝ :=
  if ∀ m : Fin d, a m ≤ p m then 1 else 0

theorem measurable_orthantInd {d : ℕ} (p : Fin d → ℝ) :
    Measurable (orthantInd p) := by
  unfold orthantInd
  have hset : MeasurableSet {a : Fin d → ℝ | ∀ m : Fin d, a m ≤ p m} := by
    have heq : {a : Fin d → ℝ | ∀ m : Fin d, a m ≤ p m}
        = ⋂ m : Fin d, {a : Fin d → ℝ | a m ≤ p m} := by ext a; simp
    rw [heq]
    exact MeasurableSet.iInter fun m => measurableSet_le (measurable_pi_apply m) measurable_const
  exact Measurable.ite hset measurable_const measurable_const

theorem orthantInd_mul_eq_inf {d : ℕ} (p q a : Fin d → ℝ) :
    orthantInd p a * orthantInd q a = orthantInd (fun m => min (p m) (q m)) a := by
  unfold orthantInd
  by_cases hp : ∀ m, a m ≤ p m <;> by_cases hq : ∀ m, a m ≤ q m <;>
    simp [hp, hq, le_min_iff, forall_and]

/-- General-`d` Brownian-bridge covariance matrix for a multivariate CDF `F` on grid points `p`. -/
noncomputable def orthantBridgeCov {d k : ℕ} (F : (Fin d → ℝ) → ℝ)
    (p : Fin k → Fin d → ℝ) (i j : Fin k) : ℝ :=
  F (fun m => min (p i m) (p j m)) - F (p i) * F (p j)

/-- **Finite-dimensional covariance identity for the `d`-dimensional orthant empirical process**:
generalizes `Entropy.variance_inner_empVec` from `d = 1` to any `d ≥ 0`. Every finite linear
combination `∑ j, a j * (1_{X ≤ p j} − F(p j))` has mean `0` and second moment equal to the
quadratic form `∑ i, ∑ j, a i * a j * (F(p_i ∧ p_j) - F(p_i) F(p_j))`. -/
theorem variance_inner_orthantEmpVec {d k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Fin d → ℝ} (hXm : Measurable X)
    (F : (Fin d → ℝ) → ℝ) (hF : ∀ x, F x = (μ {ω | ∀ m : Fin d, X ω m ≤ x m}).toReal)
    (p : Fin k → Fin d → ℝ) (a : Fin k → ℝ) :
    ∫ ω, (∑ j : Fin k, a j * (orthantInd (p j) (X ω) - F (p j))) ∂μ = 0
    ∧ ∫ ω, (∑ j : Fin k, a j * (orthantInd (p j) (X ω) - F (p j))) ^ 2 ∂μ
        = ∑ i : Fin k, ∑ j : Fin k, a i * a j * orthantBridgeCov F p i j := by
  let Z : Fin k → Ω → ℝ := fun j ω => orthantInd (p j) (X ω) - F (p j)
  have hF_bd : ∀ q : Fin d → ℝ, 0 ≤ F q ∧ F q ≤ 1 := by
    intro q
    rw [hF q]
    exact ⟨ENNReal.toReal_nonneg,
      by rw [show (1 : ℝ) = (1 : ENNReal).toReal by simp]; exact ENNReal.toReal_mono (by simp) prob_le_one⟩
  have hZbdd : ∀ j ω, |Z j ω| ≤ 2 := by
    intro j ω
    have h0 := (hF_bd (p j)).1
    have h1 := (hF_bd (p j)).2
    dsimp only [Z, orthantInd]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hZmeas : ∀ j, Measurable (Z j) := fun j =>
    ((measurable_orthantInd (p j)).comp hXm).sub_const (F (p j))
  have hZint : ∀ j, Integrable (Z j) μ := fun j =>
    Integrable.mono' (integrable_const 2) (hZmeas j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hZbdd j ω)
  have hZZint : ∀ i j, Integrable (fun ω => Z i ω * Z j ω) μ := by
    intro i j
    refine Integrable.mono' (integrable_const 4) ((hZmeas i).mul (hZmeas j)).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]
    calc |Z i ω| * |Z j ω| ≤ 2 * 2 := mul_le_mul (hZbdd i ω) (hZbdd j ω) (abs_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  have hInd_int : ∀ q : Fin d → ℝ, Integrable (fun ω => orthantInd q (X ω)) μ := by
    intro q
    refine Integrable.mono' (integrable_const (1 : ℝ))
      ((measurable_orthantInd q).comp hXm).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    dsimp only [orthantInd]
    split_ifs <;> norm_num
  have hInd_mean : ∀ q : Fin d → ℝ, ∫ ω, orthantInd q (X ω) ∂μ = F q := by
    intro q
    have hset : MeasurableSet {ω | ∀ m : Fin d, X ω m ≤ q m} := by
      have heq : {ω : Ω | ∀ m : Fin d, X ω m ≤ q m} = ⋂ m : Fin d, {ω | X ω m ≤ q m} := by
        ext ω; simp
      rw [heq]
      exact MeasurableSet.iInter fun m =>
        measurableSet_le ((measurable_pi_apply m).comp hXm) measurable_const
    have heq : (fun ω => orthantInd q (X ω))
        = Set.indicator {ω | ∀ m : Fin d, X ω m ≤ q m} (fun _ => (1 : ℝ)) := by
      funext ω
      unfold orthantInd
      by_cases h : ∀ m : Fin d, X ω m ≤ q m <;> simp [h]
    rw [heq, integral_indicator_const 1 hset, hF q]
    simp [Measure.real]
  have hZi : ∀ j, ∫ ω, Z j ω ∂μ = 0 := by
    intro j
    dsimp only [Z]
    rw [integral_sub (hInd_int (p j)) (integrable_const _), hInd_mean (p j)]
    simp [integral_const, probReal_univ]
  have hZZi : ∀ i j, ∫ ω, Z i ω * Z j ω ∂μ = orthantBridgeCov F p i j := by
    intro i j
    have hexp : ∀ ω, Z i ω * Z j ω
        = (orthantInd (fun m => min (p i m) (p j m)) (X ω)
            - F (p j) * orthantInd (p i) (X ω))
          - F (p i) * orthantInd (p j) (X ω) + F (p i) * F (p j) := by
      intro ω
      dsimp only [Z]
      rw [← orthantInd_mul_eq_inf (p i) (p j) (X ω)]
      ring
    simp_rw [hexp]
    have hi12 : Integrable (fun ω =>
        orthantInd (fun m => min (p i m) (p j m)) (X ω) - F (p j) * orthantInd (p i) (X ω)) μ :=
      (hInd_int _).sub ((hInd_int _).const_mul _)
    have hi123 : Integrable (fun ω =>
        (orthantInd (fun m => min (p i m) (p j m)) (X ω) - F (p j) * orthantInd (p i) (X ω))
          - F (p i) * orthantInd (p j) (X ω)) μ :=
      hi12.sub ((hInd_int _).const_mul _)
    rw [integral_add hi123 (integrable_const _),
      integral_sub hi12 ((hInd_int _).const_mul _),
      integral_sub (hInd_int _) ((hInd_int _).const_mul _),
      integral_const_mul, integral_const_mul,
      hInd_mean, hInd_mean, hInd_mean]
    simp only [integral_const, smul_eq_mul, probReal_univ]
    unfold orthantBridgeCov
    ring
  refine ⟨?_, ?_⟩
  · rw [integral_finsetSum Finset.univ (fun j _ => (hZint j).const_mul (a j))]
    simp_rw [integral_const_mul, hZi]
    simp
  · have hpt : ∀ ω, (∑ j : Fin k, a j * Z j ω) ^ 2
        = ∑ i : Fin k, ∑ j : Fin k, (a i * a j) * (Z i ω * Z j ω) := by
      intro ω
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    change ∫ ω, (∑ j : Fin k, a j * Z j ω) ^ 2 ∂μ = ∑ i : Fin k, ∑ j : Fin k, a i * a j * orthantBridgeCov F p i j
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ
      fun j _ => (hZZint i j).const_mul (a i * a j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum Finset.univ fun j _ => (hZZint i j).const_mul (a i * a j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hZZi i j]

end DonskerAndBracketingBridge

end SteinGate
