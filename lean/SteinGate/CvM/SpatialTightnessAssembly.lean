/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Spatial tightness assembly, conditional on a chaining budget

`docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md`'s Gap B thread ends with a machine-checked
negative result: the repository's sharpest variance envelope for the normalized window sum,

`Var(T_s) ≤ ΔF + 32√ΔF · Σ_k k√α(k)`,

has leading term `ΔF^{1/2}`, and *no* dyadic Chebyshev/chaining schedule can turn that into
a small union bound (`ChebyshevChainingBudget.chebyshev_chaining_budget_diverges`). The exact
criterion is `Σ_j (N_j V_j)^{1/3} < ∞`; with the natural cardinality `N_j = 2^j` it requires
`V(Δ) ≲ Δ^{1+β}` for some `β > 0`, which is stronger than any covariance bound the repository
has (and stronger than what `min(Δ, α(k))` summation gives under either polynomial or
exponential mixing).

This module makes the residual hypothesis exact and reusable. It defines the budget

`SpatialChainingBudget V` — `V > 0` on `(0,∞)` and `Σ_j (2^j V(2^{-j}))^{1/3} < ∞` —

and derives the threshold schedule that any tightness assembly consumes: for every `η > 0`
and every finite level count `K`, thresholds `ε j > 0` with `Σ_{j<K} ε j ≤ η` and
`Σ_{j<K} a_j/ε_j² ≤ (Σ_{j<K} b_j)³/η²`, where `a_j = 2^j V(2^{-j})` and `b_j = a_j^{1/3}`.

The point is to separate the two questions that the Gap B thread had conflated:

* **the variance exponent** — whether some admissible `V` (e.g. one coming from a sharper
  covariance estimate or a stronger mixing hypothesis) satisfies the budget;
* **the assembly** — whether the budget, once available, yields exceedance probabilities
  that vanish uniformly.

This file settles the second half's combinatorial core. The first half remains the open
analytic input; the `Δ^{1/2}` envelope is a valid `V` but provably fails the budget, which is
why the conditional formulation is the honest one.

## Roadmap

- ✔ `SpatialChainingBudget` — the named hypothesis.
- ✔ `spatialLevelBudget` / `spatialLevelMajorant` — the dyadic level budget and its cube root.
- ✔ `spatialLevelBudget_le_majorant_cube` — `a_j ≤ b_j³`.
- ✔ `exists_thresholds_of_budget` — the threshold schedule.
- ✔ the cell-oscillation identity (`normalizedWindowSumDiff_cell_oscillation`) and its cell-mass
  variance instances (`spatialCellVariance_le_of_cellMass`,
  `spatialCellIntegralSq_le_of_cellMass`).
- ✔ `SpatialMeshOscillation` — the named mesh-`δ` oscillation input, and the single-mesh
  whole-square assembly `spatial_exceedance_le_of_grid_and_oscillation`.
- ✔ `abs_le_of_nested_projection` — the nested-net chaining telescope.
- ✔ `spatial_chaining_exceedance_le_of_level_budget` — the multi-level chaining assembly
  (multi-resolution union bound × level budget).
- ✔ `exists_summable_thresholds_of_budget` — a summable level schedule from the chaining budget.
- ✔ `spatial_tightness_of_budget` — tightness at the shrinking mesh `δ_n = 2^{-n}`.
- ⏳ the mesh-`δ_n` oscillation *input* itself (Billingsley equicontinuity for the window sum):
  the reduction of a cell supremum to the finite net-pair family `PN n`, and the construction of
  the uniform nets `Q n`/`proj n` with `#Q n ≤ 2^n` and `#PN n ≤ 2^{n+1}`; then the final
  Prokhorov assembly (separate files).
-/
import Mathlib
import SteinGate.CvM.ChebyshevChainingBudget
import SteinGate.CvM.ChebyshevMultiResolution

namespace SteinGate

open MeasureTheory Real Finset

/-- **The spatial chaining budget.** A variance envelope `V` is admissible for the dyadic
Chebyshev/chaining route when it is strictly positive on `(0,∞)` and the cube-root level
budget is summable:
`Σ_j (2^j · V(2^{-j}))^{1/3} < ∞`. -/
def SpatialChainingBudget (V : ℝ → ℝ) : Prop :=
  (∀ Δ : ℝ, 0 < Δ → 0 < V Δ) ∧
    Summable (fun j : ℕ => ((2 : ℝ) ^ j * V ((1 / 2 : ℝ) ^ j)) ^ ((3 : ℕ)⁻¹ : ℝ))

/-- The dyadic level budget `a_j = 2^j · V(2^{-j})`: the level-`j` union-bound numerator. -/
noncomputable def spatialLevelBudget (V : ℝ → ℝ) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ j * V ((1 / 2 : ℝ) ^ j)

/-- The cube-root majorant `b_j = a_j^{1/3}`. -/
noncomputable def spatialLevelMajorant (V : ℝ → ℝ) (j : ℕ) : ℝ :=
  (spatialLevelBudget V j) ^ ((3 : ℕ)⁻¹ : ℝ)

theorem spatialLevelBudget_pos (V : ℝ → ℝ) (hV : SpatialChainingBudget V) (j : ℕ) :
    0 < spatialLevelBudget V j := by
  unfold spatialLevelBudget
  have h2 : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hVj : 0 < V ((1 / 2 : ℝ) ^ j) := hV.1 _ (by positivity)
  exact mul_pos h2 hVj

theorem spatialLevelMajorant_pos (V : ℝ → ℝ) (hV : SpatialChainingBudget V) (j : ℕ) :
    0 < spatialLevelMajorant V j := by
  unfold spatialLevelMajorant
  exact Real.rpow_pos_of_pos (spatialLevelBudget_pos V hV j) _

/-- **The cube-root budget is the cube root:** `a_j ≤ b_j³`. -/
theorem spatialLevelBudget_le_majorant_cube (V : ℝ → ℝ) (hV : SpatialChainingBudget V)
    (j : ℕ) : spatialLevelBudget V j ≤ (spatialLevelMajorant V j) ^ 3 := by
  unfold spatialLevelMajorant
  rw [Real.rpow_inv_natCast_pow (spatialLevelBudget_pos V hV j).le (by norm_num : (3 : ℕ) ≠ 0)]

theorem spatialLevelMajorant_summable (V : ℝ → ℝ) (hV : SpatialChainingBudget V) :
    Summable (spatialLevelMajorant V) :=
  hV.2

/-- **The threshold schedule.** Given an admissible envelope `V`, any target `η > 0`, and any
finite level count `K ≥ 1`, there are positive thresholds `ε j` with
`Σ_{j<K} ε j ≤ η` and `Σ_{j<K} a_j/ε_j² ≤ (Σ_{j<K} b_j)³/η²`. This is exactly the schedule
that the per-level Chebyshev bounds (`ChebyshevMultiResolution`) are summed against. -/
theorem exists_thresholds_of_budget (V : ℝ → ℝ) (hV : SpatialChainingBudget V) {η : ℝ}
    (hη : 0 < η) {K : ℕ} (hK : 0 < K) :
    ∃ ε : ℕ → ℝ, (∀ j, 0 < ε j) ∧
      (∑ j ∈ Finset.range K, ε j ≤ η) ∧
      (∑ j ∈ Finset.range K, spatialLevelBudget V j / (ε j) ^ 2)
        ≤ (∑ j ∈ Finset.range K, spatialLevelMajorant V j) ^ 3 / η ^ 2 :=
  exists_chaining_thresholds hK (spatialLevelBudget V) (spatialLevelMajorant V)
    (fun j => spatialLevelMajorant_pos V hV j)
    (fun j => spatialLevelBudget_le_majorant_cube V hV j) hη



/-! ## The deterministic grid-to-continuum bridge

`T_s(x,x',y)` is **exactly additive** in the threshold pair,
`T(x,z) = T(x,y) + T(y,z)`, and antisymmetric, `T(x,y) = -T(y,x)`. Consequently control on
the edges of a finite grid, together with an oscillation bound on `δ`-balls, controls the
whole continuum: telescope along the grid, and pay one oscillation at each end.

This replaces the monotone grid sandwich (`abs_sub_lt_of_grid_2d`) for the linearized
process, which is *not* monotone: it is a difference of monotone pieces, so the sandwich
does not apply to `T_s` itself. -/

/-- **Grid edges plus oscillation control the continuum.** For an additive, antisymmetric
`T`, a grid `q` that is `δ`-dense in `[0,1]`, edge bounds `|T (q i) (q (i+1))| ≤ ε i`, and
oscillation at most `η` on `δ`-balls, every `(x,y) ∈ [0,1]²` satisfies
`|T x y| ≤ (Σ_{i<m-1} ε i) + 2η`. -/
theorem abs_le_of_grid_edges
    {T : ℝ → ℝ → ℝ} (hadd : ∀ x y z : ℝ, T x z = T x y + T y z)
    (hanti : ∀ x y : ℝ, T x y = -T y x)
    {q : ℕ → ℝ} {m : ℕ} (hm : 0 < m) {δ η : ℝ} (hδ : 0 ≤ δ) {ε : ℕ → ℝ}
    (hε : ∀ i, 0 ≤ ε i)
    (hcover : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ i, i < m ∧ |x - q i| ≤ δ)
    (hedge : ∀ i, i + 1 < m → |T (q i) (q (i + 1))| ≤ ε i)
    (hosc : ∀ x x' y y' : ℝ, |x - x'| ≤ δ → |y - y'| ≤ δ → |T x y - T x' y'| ≤ η)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |T x y| ≤ (∑ i ∈ Finset.range m, ε i) + 2 * η := by
  classical
  obtain ⟨i, hi, hxi⟩ := hcover x hx
  obtain ⟨j, hj, hyj⟩ := hcover y hy
  have hzero : ∀ z : ℝ, T z z = 0 := by
    intro z
    have h := hadd z z z
    linarith
  -- telescoping along the grid
  have htelescope_aux : ∀ n a : ℕ,
      T (q a) (q (a + n)) = ∑ k ∈ Finset.range n, T (q (a + k)) (q (a + k + 1)) := by
    intro n
    induction n with
    | zero =>
        intro a
        simp [hzero]
    | succ n ih =>
        intro a
        rw [Finset.sum_range_succ, ← ih a]
        have h1 : a + (n + 1) = (a + n) + 1 := by ring
        rw [h1, hadd (q a) (q (a + n)) (q (a + n + 1))]
  have htelescope : ∀ a b : ℕ, a ≤ b →
      T (q a) (q b) = ∑ k ∈ Finset.range (b - a), T (q (a + k)) (q (a + k + 1)) := by
    intro a b hab
    have hb : b = a + (b - a) := by omega
    conv_lhs => rw [hb]
    exact htelescope_aux (b - a) a
  have hedge_sum : ∀ a b : ℕ, a ≤ b → b < m →
      |T (q a) (q b)| ≤ ∑ k ∈ Finset.range m, ε k := by
    intro a b hab hb
    rw [htelescope a b hab]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ k ∈ Finset.range (b - a), |T (q (a + k)) (q (a + k + 1))|
        ≤ ∑ k ∈ Finset.range (b - a), ε (a + k) := by
      refine Finset.sum_le_sum ?_
      intro k hk
      rw [Finset.mem_range] at hk
      have hkab : k + a < b := Nat.add_lt_of_lt_sub hk
      exact hedge (a + k) (by omega)
    have h2 : ∑ k ∈ Finset.range (b - a), ε (a + k)
        = ∑ j ∈ (Finset.range (b - a)).image (fun k => a + k), ε j := by
      rw [Finset.sum_image]
      intro x _ y _ hxy
      simp only [] at hxy
      omega
    have h3 : ∑ j ∈ (Finset.range (b - a)).image (fun k => a + k), ε j
        ≤ ∑ k ∈ Finset.range m, ε k := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro j hj
        rw [Finset.mem_image] at hj
        obtain ⟨k, hk, rfl⟩ := hj
        rw [Finset.mem_range] at hk ⊢
        have hkab : k + a < b := Nat.add_lt_of_lt_sub hk
        omega
      · intro j _ _
        exact hε j
    linarith
  rcases le_total i j with hij | hji
  · have hsplit : T x y = T x (q i) + T (q i) (q j) + T (q j) y := by
      rw [hadd x (q i) y, hadd (q i) (q j) y]
      ring
    have h1 : |T x (q i)| ≤ η := by
      have h := hosc x (q i) (q i) (q i) hxi (by simpa using hδ)
      simpa [hzero] using h
    have h3 : |T (q j) y| ≤ η := by
      have h := hosc (q j) (q j) y (q j) (by simpa using hδ) hyj
      simpa [hzero] using h
    have h2 : |T (q i) (q j)| ≤ ∑ k ∈ Finset.range m, ε k := hedge_sum i j hij hj
    calc |T x y| = |T x (q i) + T (q i) (q j) + T (q j) y| := by rw [hsplit]
      _ ≤ (|T x (q i)| + |T (q i) (q j)|) + |T (q j) y| := by
          linarith [abs_add_le (T x (q i) + T (q i) (q j)) (T (q j) y),
            abs_add_le (T x (q i)) (T (q i) (q j))]
      _ ≤ η + (∑ k ∈ Finset.range m, ε k) + η := by linarith
      _ = (∑ k ∈ Finset.range m, ε k) + 2 * η := by ring
  · have hsplit : T x y = -(T y (q j) + T (q j) (q i) + T (q i) x) := by
      rw [hanti x y, hadd y (q j) x, hadd (q j) (q i) x]
      ring
    have h1 : |T y (q j)| ≤ η := by
      have h := hosc y (q j) (q j) (q j) hyj (by simpa using hδ)
      simpa [hzero] using h
    have h3 : |T (q i) x| ≤ η := by
      have h := hosc (q i) (q i) x (q i) (by simpa using hδ) hxi
      simpa [hzero] using h
    have h2 : |T (q j) (q i)| ≤ ∑ k ∈ Finset.range m, ε k := hedge_sum j i hji hi
    calc |T x y| = |T y (q j) + T (q j) (q i) + T (q i) x| := by rw [hsplit, abs_neg]
      _ ≤ (|T y (q j)| + |T (q j) (q i)|) + |T (q i) x| := by
          linarith [abs_add_le (T y (q j) + T (q j) (q i)) (T (q i) x),
            abs_add_le (T y (q j)) (T (q j) (q i))]
      _ ≤ η + (∑ k ∈ Finset.range m, ε k) + η := by linarith
      _ = (∑ k ∈ Finset.range m, ε k) + 2 * η := by ring

/-! ## Instantiation to the normalized window sum -/

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}

/-- The normalized window sum is additive in the threshold pair. -/
theorem normalizedWindowSumDiff_add (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ)
    (x y z yv : ℝ) (ω : Ω) :
    normalizedWindowSumDiff μ X s t x z yv ω
      = normalizedWindowSumDiff μ X s t x y yv ω
        + normalizedWindowSumDiff μ X s t y z yv ω := by
  unfold normalizedWindowSumDiff
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun a _ => by ring)

/-- The normalized window sum is antisymmetric in the threshold pair. -/
theorem normalizedWindowSumDiff_anti (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ)
    (x z yv : ℝ) (ω : Ω) :
    normalizedWindowSumDiff μ X s t x z yv ω
      = -normalizedWindowSumDiff μ X s t z x yv ω := by
  unfold normalizedWindowSumDiff
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun a _ => by ring)

/-- **Grid edges plus oscillation control `T_s` on the continuum.** This is
`abs_le_of_grid_edges` instantiated at `T x x' := normalizedWindowSumDiff … x x' y`. -/
theorem abs_normalizedWindowSumDiff_le_of_grid
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (yv : ℝ) (ω : Ω)
    {q : ℕ → ℝ} {m : ℕ} (hm : 0 < m) {δ η : ℝ} (hδ : 0 ≤ δ) {ε : ℕ → ℝ}
    (hε : ∀ i, 0 ≤ ε i)
    (hcover : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ i, i < m ∧ |x - q i| ≤ δ)
    (hedge : ∀ i, i + 1 < m →
      |normalizedWindowSumDiff μ X s t (q i) (q (i + 1)) yv ω| ≤ ε i)
    (hosc : ∀ x x' y y' : ℝ, |x - x'| ≤ δ → |y - y'| ≤ δ →
      |normalizedWindowSumDiff μ X s t x y yv ω
        - normalizedWindowSumDiff μ X s t x' y' yv ω| ≤ η)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |normalizedWindowSumDiff μ X s t x y yv ω|
      ≤ (∑ i ∈ Finset.range m, ε i) + 2 * η :=
  abs_le_of_grid_edges
    (fun x y z => normalizedWindowSumDiff_add X s t x y z yv ω)
    (fun x y => normalizedWindowSumDiff_anti X s t x y yv ω)
    hm hδ hε hcover hedge hosc hx hy

/-- **Grid-edge exceedance probability bounded by a summed variance budget.** Applies
`ChebyshevChainingBudget.measureReal_exists_ge_le_sum_div_sq` across the `m - 1` adjacent
edges `(q i, q (i + 1))`. -/
theorem spatialGridEdge_exceedance_le_of_budget
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (yv : ℝ)
    {q : ℕ → ℝ} {m : ℕ} (ε V : ℕ → ℝ)
    (hε : ∀ i, i + 1 < m → 0 < ε i)
    (hInt : ∀ i, i + 1 < m →
      Integrable (fun ω => (normalizedWindowSumDiff μ X s t (q i) (q (i + 1)) yv ω) ^ 2) μ)
    (hVar : ∀ i, i + 1 < m →
      ∫ ω, (normalizedWindowSumDiff μ X s t (q i) (q (i + 1)) yv ω) ^ 2 ∂μ ≤ V i) :
    μ.real {ω | ∃ i, i + 1 < m ∧
        ε i ≤ |normalizedWindowSumDiff μ X s t (q i) (q (i + 1)) yv ω|}
      ≤ ∑ i ∈ Finset.range (m - 1), V i / (ε i) ^ 2 := by
  have hset :
      {ω | ∃ i, i + 1 < m ∧ ε i ≤ |normalizedWindowSumDiff μ X s t (q i) (q (i + 1)) yv ω|}
        = {ω | ∃ i ∈ Finset.range (m - 1),
            ε i ≤ |normalizedWindowSumDiff μ X s t (q i) (q (i + 1)) yv ω|} := by
    ext ω
    simp only [Set.mem_setOf_eq, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨i, by omega, h⟩
  rw [hset]
  have h1 :
      μ.real {ω | ∃ i ∈ Finset.range (m - 1),
          ε i ≤ |normalizedWindowSumDiff μ X s t (q i) (q (i + 1)) yv ω|}
        ≤ ∑ i ∈ Finset.range (m - 1),
            (∫ ω, (normalizedWindowSumDiff μ X s t (q i) (q (i + 1)) yv ω) ^ 2 ∂μ) / (ε i) ^ 2 :=
    measureReal_exists_ge_le_sum_div_sq
      (fun i hi => hε i (by rw [Finset.mem_range] at hi; omega))
      (fun i hi => hInt i (by rw [Finset.mem_range] at hi; omega))
  refine h1.trans (Finset.sum_le_sum (fun i hi => ?_))
  exact div_le_div_of_nonneg_right
    (hVar i (by rw [Finset.mem_range] at hi; omega)) (sq_nonneg _)

/-- **Continuum exceedance probability bounded by grid-edge budget plus oscillation event.**
Combines the deterministic `abs_normalizedWindowSumDiff_le_of_grid` assembly with
`spatialGridEdge_exceedance_le_of_budget` and union subadditivity. -/
theorem continuum_exceedance_le_of_grid_and_osc
    [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (yv : ℝ)
    {q : ℕ → ℝ} {m : ℕ} (hm : 0 < m) {δ η : ℝ} (hδ : 0 ≤ δ) (ε V : ℕ → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i)
    (hε : ∀ i, i + 1 < m → 0 < ε i)
    (hcover : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ i, i < m ∧ |x - q i| ≤ δ)
    (hInt : ∀ i, i + 1 < m →
      Integrable (fun ω => (normalizedWindowSumDiff μ X s t (q i) (q (i + 1)) yv ω) ^ 2) μ)
    (hVar : ∀ i, i + 1 < m →
      ∫ ω, (normalizedWindowSumDiff μ X s t (q i) (q (i + 1)) yv ω) ^ 2 ∂μ ≤ V i)
    {Eosc : Set Ω}
    (hosc : ∀ ω ∉ Eosc, ∀ x x' y y' : ℝ, |x - x'| ≤ δ → |y - y'| ≤ δ →
      |normalizedWindowSumDiff μ X s t x y yv ω
        - normalizedWindowSumDiff μ X s t x' y' yv ω| ≤ η) :
    μ.real {ω | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1,
        (∑ i ∈ Finset.range m, ε i) + 2 * η
          < |normalizedWindowSumDiff μ X s t x y yv ω|}
      ≤ (∑ i ∈ Finset.range (m - 1), V i / (ε i) ^ 2) + μ.real Eosc := by
  let Egrid : Set Ω := {ω | ∃ i, i + 1 < m ∧
    ε i ≤ |normalizedWindowSumDiff μ X s t (q i) (q (i + 1)) yv ω|}
  have hsub :
      {ω | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1,
          (∑ i ∈ Finset.range m, ε i) + 2 * η
            < |normalizedWindowSumDiff μ X s t x y yv ω|}
        ⊆ Egrid ∪ Eosc := by
    rintro ω ⟨x, hx, y, hy, hgt⟩
    by_contra hnot
    have hng : ω ∉ Egrid := fun h => hnot (Or.inl h)
    have hno : ω ∉ Eosc := fun h => hnot (Or.inr h)
    have hedge : ∀ i, i + 1 < m →
        |normalizedWindowSumDiff μ X s t (q i) (q (i + 1)) yv ω| ≤ ε i := by
      intro i hi
      by_contra hlt
      exact hng ⟨i, hi, le_of_lt (not_le.mp hlt)⟩
    have hle := abs_normalizedWindowSumDiff_le_of_grid
      X s t yv ω hm hδ hε0 hcover hedge (hosc ω hno) hx hy
    linarith
  have hm1 : μ.real {ω | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1,
      (∑ i ∈ Finset.range m, ε i) + 2 * η
        < |normalizedWindowSumDiff μ X s t x y yv ω|}
      ≤ μ.real (Egrid ∪ Eosc) :=
    measureReal_mono hsub (measure_ne_top μ _)
  have hm2 : μ.real (Egrid ∪ Eosc) ≤ μ.real Egrid + μ.real Eosc :=
    measureReal_union_le Egrid Eosc
  have hm3 : μ.real Egrid ≤ ∑ i ∈ Finset.range (m - 1), V i / (ε i) ^ 2 :=
    spatialGridEdge_exceedance_le_of_budget X s t yv ε V hε hInt hVar
  linarith

/-! ## Cell oscillation: the mesh-`δ` increment identity

The oscillation input consumed by the deterministic bridge `abs_le_of_grid_edges` is, for the
*linearized* window sum, not an independent object: a difference of two increments that share a
coordinate telescopes back to a single window increment. Concretely, with the third (CDF)
coordinate `yv` held fixed,

`T x z − T x' z' = T x x' + T z' z`,

so the `δ`-ball oscillation is controlled by `|T|` on `δ`-separated pairs, and the difference of
two increments sharing their second coordinate is a *single* increment. That is the precise sense
in which "`T_s(x,y) − T_s(x',y)` is itself a window-sum increment", and it is what lets the
oscillation event be fed the same cell-mass variance envelope as the grid edges.

Archive note: the identity sketched in the Gap B plan,
`T(x,y) − T(x',y) = T(q,x) − T(q,x')`, holds with a **minus sign** on the right; the sign-free
form is `T(x,y) − T(x',y) = T(q,x') − T(q,x) = T(x,x')`. Both are recorded below, so the
absolute-value statements that the assembly actually uses are unambiguous. -/

/-- The normalized window sum vanishes on the diagonal. -/
theorem normalizedWindowSumDiff_self (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ)
    (z yv : ℝ) (ω : Ω) :
    normalizedWindowSumDiff μ X s t z z yv ω = 0 := by
  have h := normalizedWindowSumDiff_add (μ := μ) X s t z z z yv ω
  linarith

/-- **Two-dimensional oscillation decomposition.** With the third coordinate fixed,
`T x z − T x' z' = T x x' + T z' z`: an increment difference splits into its two "diagonal"
increments. -/
theorem normalizedWindowSumDiff_sub_sub (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ)
    (x x' z z' yv : ℝ) (ω : Ω) :
    normalizedWindowSumDiff μ X s t x z yv ω - normalizedWindowSumDiff μ X s t x' z' yv ω
      = normalizedWindowSumDiff μ X s t x x' yv ω
        + normalizedWindowSumDiff μ X s t z' z yv ω := by
  have h1 := normalizedWindowSumDiff_add (μ := μ) X s t x x' z yv ω
  have h2 := normalizedWindowSumDiff_add (μ := μ) X s t x' z' z yv ω
  linarith

/-- **The cell-oscillation identity.** Two increments that share their second coordinate differ
by exactly the increment between their first coordinates — so a mesh-`δ` oscillation bound is a
bound on a *single* window-sum increment, with the cell mass as its `ΔF`. -/
theorem normalizedWindowSumDiff_cell_oscillation
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (x x' yv : ℝ) (ω : Ω) :
    normalizedWindowSumDiff μ X s t x yv yv ω - normalizedWindowSumDiff μ X s t x' yv yv ω
      = normalizedWindowSumDiff μ X s t x x' yv ω := by
  have h := normalizedWindowSumDiff_sub_sub (μ := μ) X s t x x' yv yv yv ω
  rw [h, normalizedWindowSumDiff_self, add_zero]

/-- **The anchored cell-oscillation identity.** Version with an arbitrary anchor `q`: the
increment difference is minus the anchored increment difference (the plan's identity holds with
the opposite sign, since `T(q,x') − T(q,x) = T(x,x')`). -/
theorem normalizedWindowSumDiff_cell_oscillation_anchor
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (q x x' yv : ℝ) (ω : Ω) :
    normalizedWindowSumDiff μ X s t x yv yv ω - normalizedWindowSumDiff μ X s t x' yv yv ω
      = -(normalizedWindowSumDiff μ X s t q x yv ω - normalizedWindowSumDiff μ X s t q x' yv ω) := by
  rw [normalizedWindowSumDiff_cell_oscillation]
  have h := normalizedWindowSumDiff_add (μ := μ) X s t q x' x yv ω
  have hanti := normalizedWindowSumDiff_anti (μ := μ) X s t x x' yv ω
  linarith

/-- Absolute-value form of the anchored cell-oscillation identity. -/
theorem abs_normalizedWindowSumDiff_cell_oscillation
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (q x x' yv : ℝ) (ω : Ω) :
    |normalizedWindowSumDiff μ X s t x yv yv ω - normalizedWindowSumDiff μ X s t x' yv yv ω|
      = |normalizedWindowSumDiff μ X s t q x yv ω - normalizedWindowSumDiff μ X s t q x' yv ω| := by
  rw [normalizedWindowSumDiff_cell_oscillation_anchor, abs_neg]

/-! ## The cell mass: the `ΔF` of a mesh cell

For `x,x'` inside one cell `[q i, q (i+1)]`, the marginal increment
`|F_a(x) − F_a(x')|` is dominated by the cell mass `F_a(q (i+1)) − F_a(q i)`, purely by
monotonicity of `x ↦ μ.real {X a ≤ x}`. Feeding that to the variance envelope gives the
cell-mass instance of `normalizedWindowSum_variance_le` that the chaining assembly consumes. -/

/-- **The cell mass dominates the marginal increment.** For `x,x'` in one mesh cell, the
marginal CDF increment is bounded by the cell's mass — no measurability of `X` needed. -/
theorem abs_cdfDiff_le_cellMass
    [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (a : ℤ × ℤ) (q : ℕ → ℝ) (i : ℕ)
    {x x' ΔF : ℝ} (hx : x ∈ Set.Icc (q i) (q (i + 1)))
    (hx' : x' ∈ Set.Icc (q i) (q (i + 1)))
    (hcell : μ.real {ω | X a ω ≤ q (i + 1)} - μ.real {ω | X a ω ≤ q i} ≤ ΔF) :
    |μ.real {ω | X a ω ≤ x} - μ.real {ω | X a ω ≤ x'}| ≤ ΔF := by
  have hmono : ∀ {u v : ℝ}, u ≤ v →
      μ.real {ω | X a ω ≤ u} ≤ μ.real {ω | X a ω ≤ v} := by
    intro u v huv
    exact measureReal_mono (fun ω hω => by
      simp only [Set.mem_setOf_eq] at hω ⊢
      linarith) (measure_ne_top μ _)
  have h1 : μ.real {ω | X a ω ≤ q i} ≤ μ.real {ω | X a ω ≤ x} := hmono hx.1
  have h2 : μ.real {ω | X a ω ≤ x} ≤ μ.real {ω | X a ω ≤ q (i + 1)} := hmono hx.2
  have h3 : μ.real {ω | X a ω ≤ q i} ≤ μ.real {ω | X a ω ≤ x'} := hmono hx'.1
  have h4 : μ.real {ω | X a ω ≤ x'} ≤ μ.real {ω | X a ω ≤ q (i + 1)} := hmono hx'.2
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- **The cell-mass variance bound.** `normalizedWindowSum_variance_le` instantiated at a pair
`x, x'` lying in the mesh cell `[q i, q (i+1)]`, with `ΔF` the cell mass. The variance is at most
`ΔF + 32√ΔF·Σ k√α(k)`, exactly the envelope the Chebyshev/chaining budget consumes. -/
theorem spatialCellVariance_le_of_cellMass
    [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (s : Finset (ℤ × ℤ))
    (hs : s.Nonempty) (t : ℤ × ℤ) (yv : ℝ) (q : ℕ → ℝ) (i : ℕ)
    {x x' ΔF : ℝ} (hΔF0 : 0 ≤ ΔF)
    (hx : x ∈ Set.Icc (q i) (q (i + 1))) (hx' : x' ∈ Set.Icc (q i) (q (i + 1)))
    (hcell : ∀ a ∈ s, μ.real {ω | X a ω ≤ q (i + 1)} - μ.real {ω | X a ω ≤ q i} ≤ ΔF)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 ≤ α k)
    (hαsum : Summable (fun k : ℕ => (k : ℝ) * Real.sqrt (α k)))
    (hmix : ∀ a ∈ s, ∀ b ∈ s, @alphaMixCoef Ω m0 μ
        (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) (fieldSigma X ({b, b + t} : Set (ℤ × ℤ)))
        ≤ α (distInf a b))
    (hindep1 : ∀ a ∈ s, indicatorCov μ {ω | X a ω ≤ x} {ω | X (a + t) ω ≤ yv} = 0)
    (hindep2 : ∀ a ∈ s, indicatorCov μ {ω | X a ω ≤ x'} {ω | X (a + t) ω ≤ yv} = 0)
    (hWWint : ∀ a ∈ s, ∀ b ∈ s, Integrable (fun ω =>
        (linearizedTerm μ X a t x yv ω - linearizedTerm μ X a t x' yv ω)
          * (linearizedTerm μ X b t x yv ω - linearizedTerm μ X b t x' yv ω)) μ)
    (hW2int : ∀ a ∈ s, Integrable
        (fun ω => (linearizedTerm μ X a t x yv ω - linearizedTerm μ X a t x' yv ω) ^ 2) μ) :
    |(∫ ω, (normalizedWindowSumDiff μ X s t x x' yv ω) ^ 2 ∂μ)
        - (∫ ω, normalizedWindowSumDiff μ X s t x x' yv ω ∂μ) ^ 2|
      ≤ ΔF + 32 * Real.sqrt ΔF
          * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0) :=
  normalizedWindowSum_variance_le X hXm s hs t x x' yv ΔF hΔF0 α hα0 hαsum hmix
    hindep1 hindep2 (fun a ha => abs_cdfDiff_le_cellMass X a q i hx hx' (hcell a ha))
    hWWint hW2int

/-- **The cell-mass second-moment bound.** The `∫ T_s²` form of
`spatialCellVariance_le_of_cellMass` (centering under the lag-`t` independence null), which is
what the Chebyshev/Boole step consumes as its level budget. -/
theorem spatialCellIntegralSq_le_of_cellMass
    [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (s : Finset (ℤ × ℤ))
    (hs : s.Nonempty) (t : ℤ × ℤ) (yv : ℝ) (q : ℕ → ℝ) (i : ℕ)
    {x x' ΔF : ℝ} (hΔF0 : 0 ≤ ΔF)
    (hx : x ∈ Set.Icc (q i) (q (i + 1))) (hx' : x' ∈ Set.Icc (q i) (q (i + 1)))
    (hcell : ∀ a ∈ s, μ.real {ω | X a ω ≤ q (i + 1)} - μ.real {ω | X a ω ≤ q i} ≤ ΔF)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 ≤ α k)
    (hαsum : Summable (fun k : ℕ => (k : ℝ) * Real.sqrt (α k)))
    (hmix : ∀ a ∈ s, ∀ b ∈ s, @alphaMixCoef Ω m0 μ
        (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) (fieldSigma X ({b, b + t} : Set (ℤ × ℤ)))
        ≤ α (distInf a b))
    (hindep1 : ∀ a ∈ s, indicatorCov μ {ω | X a ω ≤ x} {ω | X (a + t) ω ≤ yv} = 0)
    (hindep2 : ∀ a ∈ s, indicatorCov μ {ω | X a ω ≤ x'} {ω | X (a + t) ω ≤ yv} = 0)
    (hWWint : ∀ a ∈ s, ∀ b ∈ s, Integrable (fun ω =>
        (linearizedTerm μ X a t x yv ω - linearizedTerm μ X a t x' yv ω)
          * (linearizedTerm μ X b t x yv ω - linearizedTerm μ X b t x' yv ω)) μ)
    (hW2int : ∀ a ∈ s, Integrable
        (fun ω => (linearizedTerm μ X a t x yv ω - linearizedTerm μ X a t x' yv ω) ^ 2) μ) :
    ∫ ω, (normalizedWindowSumDiff μ X s t x x' yv ω) ^ 2 ∂μ
      ≤ ΔF + 32 * Real.sqrt ΔF
          * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0) :=
  integral_sq_normalizedWindowSumDiff_le X hXm s hs t x x' yv ΔF hΔF0 α hα0 hαsum hmix
    hindep1 hindep2 (fun a ha => abs_cdfDiff_le_cellMass X a q i hx hx' (hcell a ha))
    hWWint hW2int

/-! ## The mesh-`δ` oscillation input

`abs_le_of_grid_edges` needs, besides the grid-edge bounds, one genuinely analytic input: that
the increment `T_s(x,x')` is small for threshold pairs within `δ` of each other, off an event of
small probability. This is Billingsley's equicontinuity condition for the linearized window sum.
It is stated here as a named `Prop` — `SpatialMeshOscillation` — so that the assembly below is
*conditional on exactly that input* and nothing else.

Two facts make the input consumable:

* `spatialMeshOscillation_twoD` — the one-dimensional mesh condition implies the two-dimensional
  `δ`-ball oscillation bound that `abs_le_of_grid_edges` expects, by the decomposition
  `T x z − T x' z' = T x x' + T z' z`.
* `spatial_exceedance_le_of_grid_and_oscillation` — the assembly step: grid-edge Chebyshev
  budget plus the oscillation event bounds the **full supremum**
  `⨆ p : [0,1]², |T_s(p₁,p₂)|`, via `abs_normalizedWindowSumDiff_le_of_grid`. -/

/-- **The mesh-`δ` oscillation input.** Off an event of `μ`-probability at most `prob`, every
window-sum increment over a threshold pair at distance at most `δ` is bounded by `osc`. -/
def SpatialMeshOscillation (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ)
    (yv δ osc prob : ℝ) : Prop :=
  ∃ E : Set Ω, μ.real E ≤ prob ∧
    ∀ ω ∉ E, ∀ x x' : ℝ, |x - x'| ≤ δ →
      |normalizedWindowSumDiff μ X s t x x' yv ω| ≤ osc

/-- **The mesh input yields the two-dimensional `δ`-ball oscillation bound.**
`abs_le_of_grid_edges` asks for `|T x z − T x' z'| ≤ η` whenever `|x−x'| ≤ δ` and
`|z−z'| ≤ δ`; by `T x z − T x' z' = T x x' + T z' z` the mesh input at level `η/2` delivers
this. -/
theorem spatialMeshOscillation_twoD
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (yv : ℝ)
    {δ osc prob : ℝ} (h : SpatialMeshOscillation (μ := μ) X s t yv δ osc prob) :
    ∃ E : Set Ω, μ.real E ≤ prob ∧
      ∀ ω ∉ E, ∀ x x' y y' : ℝ, |x - x'| ≤ δ → |y - y'| ≤ δ →
        |normalizedWindowSumDiff μ X s t x y yv ω
          - normalizedWindowSumDiff μ X s t x' y' yv ω| ≤ 2 * osc := by
  obtain ⟨E, hE, hosc⟩ := h
  refine ⟨E, hE, fun ω hω x x' y y' hxx' hyy' => ?_⟩
  have h1 : |normalizedWindowSumDiff μ X s t x x' yv ω| ≤ osc := hosc ω hω x x' hxx'
  have h2 : |normalizedWindowSumDiff μ X s t y' y yv ω| ≤ osc := by
    refine hosc ω hω y' y ?_
    rw [abs_sub_comm]
    exact hyy'
  calc |normalizedWindowSumDiff μ X s t x y yv ω
        - normalizedWindowSumDiff μ X s t x' y' yv ω|
      = |normalizedWindowSumDiff μ X s t x x' yv ω
          + normalizedWindowSumDiff μ X s t y' y yv ω| := by
        rw [normalizedWindowSumDiff_sub_sub]
    _ ≤ |normalizedWindowSumDiff μ X s t x x' yv ω|
          + |normalizedWindowSumDiff μ X s t y' y yv ω| := abs_add_le _ _
    _ ≤ 2 * osc := by linarith

/-- **The full supremum over `[0,1]²`, as a set, is the set of pointwise exceedances.** This is
the `iSup`-elimination step that lets the deterministic pointwise bound act on the event
`{ε < ⨆ p, |T_s(p₁,p₂)|}`. The pointwise bound `|T_s| ≤ 2√|s|` supplies the `BddAbove`. -/
theorem lt_iSup_normalizedWindowSumDiff_iff
    [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (t : ℤ × ℤ) (yv : ℝ) (ω : Ω) {eps : ℝ} :
    eps < (⨆ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        |normalizedWindowSumDiff μ X s t (p.1 : ℝ) (p.2 : ℝ) yv ω|)
      ↔ ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ x' ∈ Set.Icc (0 : ℝ) 1,
          eps < |normalizedWindowSumDiff μ X s t x x' yv ω| := by
  haveI : Nonempty (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
    ⟨(⟨0, by norm_num⟩, ⟨0, by norm_num⟩)⟩
  have hbdd : BddAbove (Set.range (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 =>
      |normalizedWindowSumDiff μ X s t (p.1 : ℝ) (p.2 : ℝ) yv ω|)) := by
    refine ⟨2 * Real.sqrt (s.card : ℝ), ?_⟩
    rintro _ ⟨p, rfl⟩
    exact abs_normalizedWindowSumDiff_le X hXm s hs t (p.1 : ℝ) (p.2 : ℝ) yv ω
  rw [lt_ciSup_iff hbdd]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨(p.1 : ℝ), p.1.2, (p.2 : ℝ), p.2.2, hp⟩
  · rintro ⟨x, hx, x', hx', hlt⟩
    exact ⟨(⟨x, hx⟩, ⟨x', hx'⟩), hlt⟩

/-- **The single-mesh assembly.** Given a `δ`-dense grid `q` on `[0,1]`, per-edge Chebyshev
budgets `∫ T_s(q i, q (i+1))² ≤ V i`, and the mesh-`δ` oscillation input, the probability that
the *full* supremum `⨆ p : [0,1]², |T_s(p₁,p₂)|` exceeds `eps` is at most the summed edge budget
plus the oscillation probability — provided the deterministic scales fit:
`Σ_i ε_i + 4·osc ≤ eps`.

This is `abs_le_of_grid_edges` (through `abs_normalizedWindowSumDiff_le_of_grid`) combined with
`spatialGridEdge_exceedance_le_of_budget` and union subadditivity, with the supremum eliminated
by `lt_iSup_normalizedWindowSumDiff_iff`. -/
theorem spatial_exceedance_le_of_grid_and_oscillation
    [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (t : ℤ × ℤ) (yv : ℝ)
    {q : ℕ → ℝ} {m : ℕ} (hm : 0 < m) {δ osc prob : ℝ} (hδ : 0 ≤ δ)
    (ε V : ℕ → ℝ)
    (hε0 : ∀ i, 0 ≤ ε i)
    (hε : ∀ i, i + 1 < m → 0 < ε i)
    (hcover : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ i, i < m ∧ |x - q i| ≤ δ)
    (hInt : ∀ i, i + 1 < m →
      Integrable (fun ω => (normalizedWindowSumDiff μ X s t (q i) (q (i + 1)) yv ω) ^ 2) μ)
    (hVar : ∀ i, i + 1 < m →
      ∫ ω, (normalizedWindowSumDiff μ X s t (q i) (q (i + 1)) yv ω) ^ 2 ∂μ ≤ V i)
    {E : Set Ω} (hE : μ.real E ≤ prob)
    (hOsc : ∀ ω ∉ E, ∀ x x' : ℝ, |x - x'| ≤ δ →
      |normalizedWindowSumDiff μ X s t x x' yv ω| ≤ osc)
    {eps : ℝ} (hdet : (∑ i ∈ Finset.range m, ε i) + 4 * osc ≤ eps) :
    μ.real {ω | eps < (⨆ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        |normalizedWindowSumDiff μ X s t (p.1 : ℝ) (p.2 : ℝ) yv ω|)}
      ≤ (∑ i ∈ Finset.range (m - 1), V i / (ε i) ^ 2) + prob := by
  classical
  set Egrid : Set Ω := {ω | ∃ i, i + 1 < m ∧
    ε i ≤ |normalizedWindowSumDiff μ X s t (q i) (q (i + 1)) yv ω|} with hEgrid
  have hsub : {ω | eps < (⨆ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        |normalizedWindowSumDiff μ X s t (p.1 : ℝ) (p.2 : ℝ) yv ω|)}
      ⊆ Egrid ∪ E := by
    intro ω hω
    by_contra hnot
    have hgrid : ω ∉ Egrid := fun h => hnot (Or.inl h)
    have hEω : ω ∉ E := fun h => hnot (Or.inr h)
    have hedge : ∀ i, i + 1 < m →
        |normalizedWindowSumDiff μ X s t (q i) (q (i + 1)) yv ω| ≤ ε i := by
      intro i hi
      by_contra hlt
      exact hgrid ⟨i, hi, le_of_lt (not_le.mp hlt)⟩
    have hosc2D : ∀ x x' y y' : ℝ, |x - x'| ≤ δ → |y - y'| ≤ δ →
        |normalizedWindowSumDiff μ X s t x y yv ω
          - normalizedWindowSumDiff μ X s t x' y' yv ω| ≤ 2 * osc := by
      intro x x' y y' hxx' hyy'
      have h2 : |normalizedWindowSumDiff μ X s t y' y yv ω| ≤ osc := by
        refine hOsc ω hEω y' y ?_
        rw [abs_sub_comm]
        exact hyy'
      calc |normalizedWindowSumDiff μ X s t x y yv ω
            - normalizedWindowSumDiff μ X s t x' y' yv ω|
          = |normalizedWindowSumDiff μ X s t x x' yv ω
              + normalizedWindowSumDiff μ X s t y' y yv ω| := by
            rw [normalizedWindowSumDiff_sub_sub]
        _ ≤ |normalizedWindowSumDiff μ X s t x x' yv ω|
              + |normalizedWindowSumDiff μ X s t y' y yv ω| := abs_add_le _ _
        _ ≤ 2 * osc := by linarith [hOsc ω hEω x x' hxx', h2]
    obtain ⟨x, hx, x', hx', hlt⟩ :=
      (lt_iSup_normalizedWindowSumDiff_iff X hXm s hs t yv ω).mp hω
    have hle := abs_normalizedWindowSumDiff_le_of_grid X s t yv ω hm hδ hε0 hcover hedge
      hosc2D hx hx'
    linarith
  have hm1 : μ.real {ω | eps < (⨆ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        |normalizedWindowSumDiff μ X s t (p.1 : ℝ) (p.2 : ℝ) yv ω|)}
      ≤ μ.real (Egrid ∪ E) := measureReal_mono hsub
  have hm2 : μ.real (Egrid ∪ E) ≤ μ.real Egrid + μ.real E := measureReal_union_le Egrid E
  have hm3 : μ.real Egrid ≤ ∑ i ∈ Finset.range (m - 1), V i / (ε i) ^ 2 :=
    spatialGridEdge_exceedance_le_of_budget X s t yv ε V hε hInt hVar
  linarith

/-! ## Nested-net chaining

A single mesh cannot exploit the chaining budget: it needs every edge of the mesh to carry its
own threshold, so the deterministic cost is `Σ_i ε_i ≈ N·ε` while the union bound is `N·V/ε²`,
i.e. a failure probability of order `N³V`. Chaining uses a *nested* family of nets: the chain from
`x` down to the anchor `0` crosses one link per level, so each level costs a single threshold in
the deterministic sum while the union bound still pays for the `N_j` possible links at that level.
That is exactly the shape `SpatialChainingBudget` was designed for: `Σ_j (N_j V_j)^{1/3} < ∞`.

* `abs_le_of_nested_projection` — the deterministic telescope: projections collapsing to the
  anchor, level link bounds `ε j`, finest-scale control `osc`, give
  `|T x y| ≤ 2·(osc + Σ_{j<K} ε j)`.
* `spatial_chaining_exceedance_le_of_level_budget` — the probabilistic assembly: per-level
  Chebyshev union bounds (through `measureReal_exists_multiResolution_windowSumDiff_ge_le`) with
  the cell-mass envelope, summed against a level budget. -/

/-- **The nested-projection chaining telescope.** For an additive, antisymmetric `T` and a
projection family collapsing level `0` to the anchor `0`, control of the `K` level links and of
the finest-scale increment `T x (proj K x)` controls every increment:
`|T x y| ≤ 2·(osc + Σ_{j<K} ε j)`. Only `proj 0 x = 0` is needed: the telescope peels the chain
`proj K x → proj (K-1) x → ⋯ → proj 0 x = 0` one link at a time, so no refinement-compatibility
of `proj` is required here. -/
theorem abs_le_of_nested_projection
    {T : ℝ → ℝ → ℝ} (hadd : ∀ x y z : ℝ, T x z = T x y + T y z)
    (hanti : ∀ x y : ℝ, T x y = - T y x)
    {proj : ℕ → ℝ → ℝ}
    (hproj0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, proj 0 x = 0)
    {K : ℕ} {ε : ℕ → ℝ} {osc : ℝ}
    (hlink : ∀ j, j < K → ∀ x ∈ Set.Icc (0 : ℝ) 1, |T (proj (j + 1) x) (proj j x)| ≤ ε j)
    (hfin : ∀ x ∈ Set.Icc (0 : ℝ) 1, |T x (proj K x)| ≤ osc)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |T x y| ≤ 2 * (osc + ∑ j ∈ Finset.range K, ε j) := by
  have hzero : ∀ z : ℝ, T z z = 0 := by
    intro z
    have h := hadd z z z
    linarith
  have htel : ∀ (n : ℕ) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      T (proj n x) 0 = ∑ j ∈ Finset.range n, T (proj (j + 1) x) (proj j x) := by
    intro n
    induction n with
    | zero =>
        intro x hx
        rw [hproj0 x hx, hzero, Finset.sum_range_zero]
    | succ n ih =>
        intro x hx
        rw [hadd (proj (n + 1) x) (proj n x) 0, ih x hx, Finset.sum_range_succ]
        ring
  have hbound : ∀ z ∈ Set.Icc (0 : ℝ) 1, |T z 0| ≤ osc + ∑ j ∈ Finset.range K, ε j := by
    intro z hz
    have h1 : T z 0 = T z (proj K z) + ∑ j ∈ Finset.range K, T (proj (j + 1) z) (proj j z) := by
      rw [hadd z (proj K z) 0, htel K z hz]
    rw [h1]
    calc |T z (proj K z) + ∑ j ∈ Finset.range K, T (proj (j + 1) z) (proj j z)|
        ≤ |T z (proj K z)| + |∑ j ∈ Finset.range K, T (proj (j + 1) z) (proj j z)| := abs_add_le _ _
      _ ≤ osc + ∑ j ∈ Finset.range K, ε j := by
          refine add_le_add (hfin z hz) ?_
          calc |∑ j ∈ Finset.range K, T (proj (j + 1) z) (proj j z)|
              ≤ ∑ j ∈ Finset.range K, |T (proj (j + 1) z) (proj j z)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.range K, ε j :=
                Finset.sum_le_sum (fun j hj => hlink j (Finset.mem_range.mp hj) z hz)
  have hsplit : T x y = T x 0 - T y 0 := by
    have h := hadd x 0 y
    have h2 := hanti y 0
    linarith
  have hx0 := hbound x hx
  have hy0 := hbound y hy
  calc |T x y| = |T x 0 - T y 0| := by rw [hsplit]
    _ ≤ |T x 0| + |T y 0| := by simpa using abs_sub_le (T x 0) 0 (T y 0)
    _ ≤ 2 * (osc + ∑ j ∈ Finset.range K, ε j) := by linarith

/-- **The chaining assembly.** Nested nets `Q j` with at most `N j` points, projections `proj`
into them that collapse to the anchor and are stable under refinement, per-link cell masses
`Δ j`, and a level threshold schedule `ε`. Off the level-link event (probability at most the
summed level budget `Σ_j N(j+1)·V(Δ j)/ε_j²`) and off the mesh-`δ_L` oscillation event, the
deterministic telescope bounds the **full supremum** by `2·(osc + Σ_{j<L} ε j)`.

The level budgets are exactly `measureReal_exists_multiResolution_windowSumDiff_ge_le`'s summands,
with the raw envelope `Δ + 32√Δ·T` dominated by the admissible `V`. -/
theorem spatial_chaining_exceedance_le_of_level_budget
    [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (s : Finset (ℤ × ℤ))
    (hs : s.Nonempty) (t : ℤ × ℤ) (yv : ℝ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 ≤ α k)
    (hαsum : Summable (fun k : ℕ => (k : ℝ) * Real.sqrt (α k)))
    (hmix : ∀ a ∈ s, ∀ b ∈ s, @alphaMixCoef Ω m0 μ
        (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) (fieldSigma X ({b, b + t} : Set (ℤ × ℤ)))
        ≤ α (distInf a b))
    (hindep1 : ∀ x : ℝ, ∀ a ∈ s, indicatorCov μ {ω | X a ω ≤ x} {ω | X (a + t) ω ≤ yv} = 0)
    (hindep2 : ∀ x : ℝ, ∀ a ∈ s, indicatorCov μ {ω | X a ω ≤ x} {ω | X (a + t) ω ≤ yv} = 0)
    (hWWint : ∀ x x' : ℝ, ∀ a ∈ s, ∀ b ∈ s, Integrable (fun ω =>
        (linearizedTerm μ X a t x yv ω - linearizedTerm μ X a t x' yv ω)
          * (linearizedTerm μ X b t x yv ω - linearizedTerm μ X b t x' yv ω)) μ)
    (hW2int : ∀ x x' : ℝ, ∀ a ∈ s, Integrable
        (fun ω => (linearizedTerm μ X a t x yv ω - linearizedTerm μ X a t x' yv ω) ^ 2) μ)
    (V : ℝ → ℝ)
    (hEnv : ∀ Δ : ℝ, 0 ≤ Δ →
      Δ + 32 * Real.sqrt Δ
        * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0) ≤ V Δ)
    {Q : ℕ → Finset ℝ} {N : ℕ → ℕ} (hQcard : ∀ j, (Q j).card ≤ N j)
    {proj : ℕ → ℝ → ℝ}
    (hproj0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, proj 0 x = 0)
    (hprojmem : ∀ (j : ℕ) (x : ℝ), proj j x ∈ Q j)
    (hprojstep : ∀ (j : ℕ) (x : ℝ), proj j (proj (j + 1) x) = proj j x)
    {Δ : ℕ → ℝ} (hΔ0 : ∀ j, 0 ≤ Δ j)
    (hcell : ∀ (j : ℕ) (y : ℝ), y ∈ Q (j + 1) → ∀ a ∈ s,
      |μ.real {ω | X a ω ≤ y} - μ.real {ω | X a ω ≤ proj j y}| ≤ Δ j)
    {L : ℕ} (hL : 0 < L)
    {ε : ℕ → ℝ} (hεpos : ∀ j, 0 < ε j)
    {ηbudget ηosc osc eps : ℝ}
    (hbudget : ∑ ℓ ∈ Finset.range L, (N (ℓ + 1) : ℝ) * V (Δ ℓ) / (ε ℓ) ^ 2 ≤ ηbudget)
    {E : Set Ω} (hE : μ.real E ≤ ηosc)
    (hOsc : ∀ ω ∉ E, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |normalizedWindowSumDiff μ X s t x (proj L x) yv ω| ≤ osc)
    (hdet : 2 * (osc + ∑ j ∈ Finset.range L, ε j) ≤ eps) :
    μ.real {ω | eps < (⨆ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        |normalizedWindowSumDiff μ X s t (p.1 : ℝ) (p.2 : ℝ) yv ω|)}
      ≤ ηbudget + ηosc := by
  classical
  set Tsum : ℝ := ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0) with hTsum
  have hTsum0 : 0 ≤ Tsum := by
    rw [hTsum]
    refine tsum_nonneg (fun k => ?_)
    split_ifs with h
    · exact mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _)
    · exact le_rfl
  set edges : ℕ → Finset (ℝ × ℝ) :=
    fun ℓ => (Q (ℓ + 1)).image (fun y => (y, proj ℓ y)) with hedges
  have hmem_edges : ∀ (ℓ : ℕ) (y : ℝ), y ∈ Q (ℓ + 1) → (y, proj ℓ y) ∈ edges ℓ := by
    intro ℓ y hy
    rw [hedges]
    exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
  have hL' : L - 1 + 1 = L := Nat.sub_add_cancel (by omega)
  set Egrid : Set Ω := {ω | ∃ ℓ ≤ L - 1, ∃ i ∈ edges ℓ,
    ε ℓ ≤ |normalizedWindowSumDiff μ X s t i.1 i.2 yv ω|} with hEgrid
  have hmain := measureReal_exists_multiResolution_windowSumDiff_ge_le X hXm s hs t yv (L - 1)
    edges ε (fun ℓ _ => hεpos ℓ) α hα0 hαsum (fun ℓ _ => Δ ℓ)
    (fun ℓ _ i _ => hΔ0 ℓ)
    (fun _ _ i _ a ha b hb => hmix a ha b hb)
    (fun _ _ i _ a ha => hindep1 i.1 a ha)
    (fun _ _ i _ a ha => hindep2 i.2 a ha)
    (fun ℓ _ i hi a ha => by
      rw [hedges] at hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
      exact hcell ℓ y hy a ha)
    (fun _ _ i _ a ha b hb => hWWint i.1 i.2 a ha b hb)
    (fun _ _ i _ a ha => hW2int i.1 i.2 a ha)
  rw [hL'] at hmain
  have hbudget' : ∑ ℓ ∈ Finset.range L,
      (∑ i ∈ edges ℓ, (Δ ℓ + 32 * Real.sqrt (Δ ℓ) * Tsum)) / (ε ℓ) ^ 2 ≤ ηbudget := by
    refine le_trans (Finset.sum_le_sum (fun ℓ _ => ?_)) hbudget
    have hcard : (edges ℓ).card ≤ N (ℓ + 1) := by
      rw [hedges]
      exact Finset.card_image_le.trans (hQcard (ℓ + 1))
    have hraw0 : 0 ≤ Δ ℓ + 32 * Real.sqrt (Δ ℓ) * Tsum := by
      have h1 := hΔ0 ℓ
      have h2 := Real.sqrt_nonneg (Δ ℓ)
      nlinarith
    have hsum_eq : ∑ i ∈ edges ℓ, (Δ ℓ + 32 * Real.sqrt (Δ ℓ) * Tsum)
        = ((edges ℓ).card : ℝ) * (Δ ℓ + 32 * Real.sqrt (Δ ℓ) * Tsum) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    have hVN : ((edges ℓ).card : ℝ) * (Δ ℓ + 32 * Real.sqrt (Δ ℓ) * Tsum)
        ≤ (N (ℓ + 1) : ℝ) * V (Δ ℓ) := by
      have hc : ((edges ℓ).card : ℝ) ≤ (N (ℓ + 1) : ℝ) := by exact_mod_cast hcard
      calc ((edges ℓ).card : ℝ) * (Δ ℓ + 32 * Real.sqrt (Δ ℓ) * Tsum)
          ≤ (N (ℓ + 1) : ℝ) * (Δ ℓ + 32 * Real.sqrt (Δ ℓ) * Tsum) :=
            mul_le_mul_of_nonneg_right hc hraw0
        _ ≤ (N (ℓ + 1) : ℝ) * V (Δ ℓ) :=
            mul_le_mul_of_nonneg_left (hEnv (Δ ℓ) (hΔ0 ℓ)) (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_right hVN (sq_nonneg _)
  have hsub : {ω | eps < (⨆ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        |normalizedWindowSumDiff μ X s t (p.1 : ℝ) (p.2 : ℝ) yv ω|)}
      ⊆ Egrid ∪ E := by
    intro ω hω
    by_contra hnot
    have hgrid : ω ∉ Egrid := fun h => hnot (Or.inl h)
    have hEω : ω ∉ E := fun h => hnot (Or.inr h)
    have hlink : ∀ j, j < L → ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |normalizedWindowSumDiff μ X s t (proj (j + 1) x) (proj j x) yv ω| ≤ ε j := by
      intro j hj x _
      by_contra hlt
      have hmem : (proj (j + 1) x, proj j x) ∈ edges j := by
        have h1 := hmem_edges j (proj (j + 1) x) (hprojmem (j + 1) x)
        rwa [hprojstep j x] at h1
      exact hgrid ⟨j, by omega, (proj (j + 1) x, proj j x), hmem,
        le_of_lt (not_le.mp hlt)⟩
    have hfin : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |normalizedWindowSumDiff μ X s t x (proj L x) yv ω| ≤ osc := hOsc ω hEω
    obtain ⟨x, hx, x', hx', hlt⟩ :=
      (lt_iSup_normalizedWindowSumDiff_iff X hXm s hs t yv ω).mp hω
    have hle := abs_le_of_nested_projection
      (T := fun a b => normalizedWindowSumDiff μ X s t a b yv ω)
      (fun a b c => normalizedWindowSumDiff_add (μ := μ) X s t a b c yv ω)
      (fun a b => normalizedWindowSumDiff_anti (μ := μ) X s t a b yv ω)
      hproj0 hlink hfin hx hx'
    linarith
  have hm1 := measureReal_mono hsub (measure_ne_top μ _)
  have hm2 := measureReal_union_le (μ := μ) Egrid E
  linarith

/-! ## A summable level-threshold schedule from the chaining budget

The modulus assembly needs two consequences of the level schedule: `ε n → 0` and
`N(n+1)·V(2^{-n})/ε_n² → 0`. Both follow from *summability* of `ε` and of the level budgets, and
`SpatialChainingBudget` supplies exactly that: with `b_j = (2^j V(2^{-j}))^{1/3}` and
`ε_j := b_j / Σ_i b_i`, the level budget is `≤ 2·(Σ_i b_i)·b_j`, summable because `b` is. -/

/-- **Summable level thresholds from the chaining budget.** If `V` admits the dyadic cube-root
budget and the level cardinalities obey `N j ≤ 2^j`, there is a positive summable schedule `ε`
making the level budgets `N(j+1)·V(2^{-j})/ε_j²` summable as well. -/
theorem exists_summable_thresholds_of_budget (V : ℝ → ℝ) (hV : SpatialChainingBudget V)
    {N : ℕ → ℕ} (hN : ∀ j, N j ≤ 2 ^ j) :
    ∃ ε : ℕ → ℝ, (∀ j, 0 < ε j) ∧ Summable ε ∧
      Summable (fun j => (N (j + 1) : ℝ) * V ((1 / 2 : ℝ) ^ j) / (ε j) ^ 2) := by
  classical
  set b : ℕ → ℝ := spatialLevelMajorant V with hb
  have hbpos : ∀ j, 0 < b j := fun j => spatialLevelMajorant_pos V hV j
  have hbsum : Summable b := hV.2
  set S : ℝ := ∑' j, b j with hS
  have hSpos : 0 < S := by
    have hle : (∑ j ∈ Finset.range 1, b j) ≤ S :=
      hbsum.sum_le_tsum _ (fun i _ => (hbpos i).le)
    have h1 : (∑ j ∈ Finset.range 1, b j) = b 0 := by simp
    rw [h1] at hle
    linarith [hbpos 0]
  refine ⟨fun j => b j / S, fun j => div_pos (hbpos j) hSpos, hbsum.div_const S, ?_⟩
  have hpt : ∀ j, (N (j + 1) : ℝ) * V ((1 / 2 : ℝ) ^ j) / (b j / S) ^ 2 ≤ 2 * S ^ 2 * b j := by
    intro j
    have hVj : 0 ≤ V ((1 / 2 : ℝ) ^ j) := (hV.1 _ (by positivity)).le
    have hNj : (N (j + 1) : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      have := hN (j + 1)
      exact_mod_cast this
    have hsplit : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by ring
    have hlevel : (2 : ℝ) ^ j * V ((1 / 2 : ℝ) ^ j) = spatialLevelBudget V j := rfl
    have hcube : spatialLevelBudget V j ≤ b j ^ 3 := spatialLevelBudget_le_majorant_cube V hV j
    have hNV : (N (j + 1) : ℝ) * V ((1 / 2 : ℝ) ^ j) ≤ 2 * b j ^ 3 := by
      calc (N (j + 1) : ℝ) * V ((1 / 2 : ℝ) ^ j)
          ≤ (2 : ℝ) ^ (j + 1) * V ((1 / 2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_right hNj hVj
        _ = 2 * ((2 : ℝ) ^ j * V ((1 / 2 : ℝ) ^ j)) := by rw [hsplit]; ring
        _ = 2 * spatialLevelBudget V j := by rw [hlevel]
        _ ≤ 2 * b j ^ 3 := by linarith
    have hsqpos : (0 : ℝ) < b j ^ 2 / S ^ 2 := by
      have h1 := hbpos j
      positivity
    rw [show (b j / S) ^ 2 = b j ^ 2 / S ^ 2 by ring, div_le_iff₀ hsqpos]
    calc (N (j + 1) : ℝ) * V ((1 / 2 : ℝ) ^ j)
        ≤ 2 * b j ^ 3 := hNV
      _ = 2 * S ^ 2 * b j * (b j ^ 2 / S ^ 2) := by
          field_simp
  have hbudsum : Summable (fun j => 2 * S ^ 2 * b j) := hbsum.mul_left (2 * S ^ 2)
  refine Summable.of_nonneg_of_le (fun j => ?_) hpt hbudsum
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hV.1 _ (by positivity)).le) (sq_nonneg _)

/-! ## Tightness at a shrinking mesh

The whole-square supremum does *not* vanish: the coarse levels of any chaining schedule carry an
`O(1)` share of the variance envelope, matching the nondegenerate limit process. What does vanish
is the **modulus at a shrinking mesh** `δ_n = 2^{-n}`, and that is the tightness statement:
for pairs within one mesh cell, the increment is controlled by

* the mesh oscillation input at level `n` (the two endpoints `x ↦ proj n x`, `y ↦ proj n y`),
* one *level-`n` net increment* `T (proj n x) (proj n y)` between net points at distance `≤ 3δ_n`.

The level-`n` net increment costs `#pairs_n · V(2^{-n})/ε_n²` by Chebyshev, and the summable
schedule of `exists_summable_thresholds_of_budget` makes both this term and `ε_n` tend to zero. So
`SpatialChainingBudget` gives the modulus directly — no infinite chaining sum over levels is
needed, only the finiteness of the level budgets, which is exactly what the cube-root budget
supplies. -/

/-- **Tightness of the linearized window sum at a shrinking mesh, from the chaining budget.**
For a mesh-`δ_n` projection family and the level-`n` net-pair families `PN n` (all net pairs at
distance `≤ 3·2^{-n}`, at most `2^{n+1}` of them, with cell mass `≤ 2^{-n}`), the chaining budget
`SpatialChainingBudget V` plus the mesh-`δ_n` oscillation input `SpatialMeshOscillation` give

`μ.real {ε < ⨆ p ∈ [0,1]², |p₁ − p₂| ≤ 2^{-n}, |T_s(p₁,p₂)|} ≤ η`

for all large `n`, for every `ε, η > 0`. The three vanishing quantities are `ε_n → 0` and
`2^{n+1}V(2^{-n})/ε_n² → 0` (both from summability) and the oscillation probability `prob n → 0`. -/
theorem spatial_tightness_of_budget
    [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (s : Finset (ℤ × ℤ))
    (hs : s.Nonempty) (t : ℤ × ℤ) (yv : ℝ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 ≤ α k)
    (hαsum : Summable (fun k : ℕ => (k : ℝ) * Real.sqrt (α k)))
    (hmix : ∀ a ∈ s, ∀ b ∈ s, @alphaMixCoef Ω m0 μ
        (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) (fieldSigma X ({b, b + t} : Set (ℤ × ℤ)))
        ≤ α (distInf a b))
    (hindep1 : ∀ x : ℝ, ∀ a ∈ s, indicatorCov μ {ω | X a ω ≤ x} {ω | X (a + t) ω ≤ yv} = 0)
    (hindep2 : ∀ x : ℝ, ∀ a ∈ s, indicatorCov μ {ω | X a ω ≤ x} {ω | X (a + t) ω ≤ yv} = 0)
    (hWWint : ∀ x x' : ℝ, ∀ a ∈ s, ∀ b ∈ s, Integrable (fun ω =>
        (linearizedTerm μ X a t x yv ω - linearizedTerm μ X a t x' yv ω)
          * (linearizedTerm μ X b t x yv ω - linearizedTerm μ X b t x' yv ω)) μ)
    (hW2int : ∀ x x' : ℝ, ∀ a ∈ s, Integrable
        (fun ω => (linearizedTerm μ X a t x yv ω - linearizedTerm μ X a t x' yv ω) ^ 2) μ)
    (V : ℝ → ℝ) (hV : SpatialChainingBudget V)
    (hEnv : ∀ Δ : ℝ, 0 ≤ Δ →
      Δ + 32 * Real.sqrt Δ
        * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0) ≤ V Δ)
    {Q : ℕ → Finset ℝ}
    {PN : ℕ → Finset (ℝ × ℝ)} (hPNcard : ∀ n, (PN n).card ≤ 2 ^ (n + 1))
    (hPNmass : ∀ (n : ℕ), ∀ i ∈ PN n, ∀ a ∈ s,
      |μ.real {ω | X a ω ≤ i.1} - μ.real {ω | X a ω ≤ i.2}| ≤ (1 / 2 : ℝ) ^ n)
    {proj : ℕ → ℝ → ℝ}
    (hprojmem : ∀ (j : ℕ) (x : ℝ), proj j x ∈ Q j)
    (hprojclose : ∀ (j : ℕ) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 → |x - proj j x| ≤ (1 / 2 : ℝ) ^ j)
    (hPNmem : ∀ (n : ℕ), ∀ u ∈ Q n, ∀ v ∈ Q n,
      |u - v| ≤ 3 * (1 / 2 : ℝ) ^ n → (u, v) ∈ PN n)
    {osc prob : ℕ → ℝ}
    (hOsc : ∀ n, SpatialMeshOscillation (μ := μ) X s t yv ((1 / 2 : ℝ) ^ n) (osc n) (prob n))
    (hoscTend : Filter.Tendsto osc Filter.atTop (nhds 0))
    (hprobTend : Filter.Tendsto prob Filter.atTop (nhds 0))
    {eps eta : ℝ} (heps : 0 < eps) (heta : 0 < eta) :
    ∃ N, ∀ n ≥ N, μ.real {ω | eps < (⨆ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        if |(p.1 : ℝ) - (p.2 : ℝ)| ≤ (1 / 2 : ℝ) ^ n then
          |normalizedWindowSumDiff μ X s t (p.1 : ℝ) (p.2 : ℝ) yv ω| else 0)} ≤ eta := by
  classical
  obtain ⟨ε, hεpos, hεsum, hεbud⟩ :=
    exists_summable_thresholds_of_budget V hV (N := fun j => 2 ^ j) (fun j => le_rfl)
  have hε0 : Filter.Tendsto ε Filter.atTop (nhds 0) := hεsum.tendsto_atTop_zero
  have hbud0 : Filter.Tendsto
      (fun n : ℕ => (2 : ℝ) ^ (n + 1) * V ((1 / 2 : ℝ) ^ n) / (ε n) ^ 2)
      Filter.atTop (nhds 0) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hεbud.tendsto_atTop_zero
  have h1 : ∀ᶠ n in Filter.atTop, ε n < eps / 4 :=
    hε0.eventually (Iio_mem_nhds (by positivity))
  have h2 : ∀ᶠ n in Filter.atTop, osc n < eps / 4 :=
    hoscTend.eventually (Iio_mem_nhds (by positivity))
  have h3 : ∀ᶠ n in Filter.atTop, prob n < eta / 2 :=
    hprobTend.eventually (Iio_mem_nhds (by positivity))
  have h4 : ∀ᶠ n in Filter.atTop,
      (2 : ℝ) ^ (n + 1) * V ((1 / 2 : ℝ) ^ n) / (ε n) ^ 2 < eta / 2 :=
    hbud0.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (((h1.and h2).and h3).and h4)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨⟨hεn, hoscn⟩, hprobn⟩, hbudn⟩ := hN n hn
  obtain ⟨Eosc, hEosc, hOscBound⟩ := hOsc n
  set PNn : Finset (ℝ × ℝ) := PN n with hPNn
  set Epair : Set Ω := {ω | ∃ i ∈ PNn, ε n ≤ |normalizedWindowSumDiff μ X s t i.1 i.2 yv ω|}
    with hEpair
  have hPairBound : μ.real Epair ≤
      (2 : ℝ) ^ (n + 1) * V ((1 / 2 : ℝ) ^ n) / (ε n) ^ 2 := by
    have hcheb := measureReal_exists_windowSumDiff_ge_le X hXm s hs t yv PNn α hα0 hαsum
      (fun _ => (1 / 2 : ℝ) ^ n)
      (fun i _ => by positivity)
      (fun _ _ a ha b hb => hmix a ha b hb)
      (fun i _ a ha => hindep1 i.1 a ha)
      (fun i _ a ha => hindep2 i.2 a ha)
      (fun i hi a ha => hPNmass n i hi a ha)
      (fun i _ a ha b hb => hWWint i.1 i.2 a ha b hb)
      (fun i _ a ha => hW2int i.1 i.2 a ha)
      (hεpos n)
    refine hcheb.trans ?_
    have hraw : ∀ i ∈ PNn, (1 / 2 : ℝ) ^ n + 32 * Real.sqrt ((1 / 2 : ℝ) ^ n)
        * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0)
        ≤ V ((1 / 2 : ℝ) ^ n) := fun i _ => hEnv _ (by positivity)
    have hsum_le : ∑ i ∈ PNn, ((1 / 2 : ℝ) ^ n + 32 * Real.sqrt ((1 / 2 : ℝ) ^ n)
        * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0))
        ≤ (2 : ℝ) ^ (n + 1) * V ((1 / 2 : ℝ) ^ n) := by
      have h1 : ∑ i ∈ PNn, ((1 / 2 : ℝ) ^ n + 32 * Real.sqrt ((1 / 2 : ℝ) ^ n)
          * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0))
          = (PNn.card : ℝ) * ((1 / 2 : ℝ) ^ n + 32 * Real.sqrt ((1 / 2 : ℝ) ^ n)
            * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [h1]
      have hc : (PNn.card : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        have := hPNcard n
        rw [← hPNn] at this
        exact_mod_cast this
      have hraw0 : 0 ≤ (1 / 2 : ℝ) ^ n + 32 * Real.sqrt ((1 / 2 : ℝ) ^ n)
          * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0) := by
        have hT : 0 ≤ ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0) := by
          refine tsum_nonneg (g := fun k : ℕ =>
            (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0)) (fun k => ?_)
          split_ifs with h
          · exact mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _)
          · exact le_rfl
        positivity
      calc (PNn.card : ℝ) * ((1 / 2 : ℝ) ^ n + 32 * Real.sqrt ((1 / 2 : ℝ) ^ n)
            * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0))
          ≤ (2 : ℝ) ^ (n + 1) * ((1 / 2 : ℝ) ^ n + 32 * Real.sqrt ((1 / 2 : ℝ) ^ n)
            * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0)) :=
            mul_le_mul_of_nonneg_right hc hraw0
        _ ≤ (2 : ℝ) ^ (n + 1) * V ((1 / 2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left (hEnv _ (by positivity)) (by positivity)
    calc (∑ i ∈ PNn, ((1 / 2 : ℝ) ^ n + 32 * Real.sqrt ((1 / 2 : ℝ) ^ n)
          * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0))) / (ε n) ^ 2
        ≤ ((2 : ℝ) ^ (n + 1) * V ((1 / 2 : ℝ) ^ n)) / (ε n) ^ 2 :=
          div_le_div_of_nonneg_right hsum_le (sq_nonneg _)
      _ = (2 : ℝ) ^ (n + 1) * V ((1 / 2 : ℝ) ^ n) / (ε n) ^ 2 := rfl
  have hsub : {ω | eps < (⨆ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        if |(p.1 : ℝ) - (p.2 : ℝ)| ≤ (1 / 2 : ℝ) ^ n then
          |normalizedWindowSumDiff μ X s t (p.1 : ℝ) (p.2 : ℝ) yv ω| else 0)}
      ⊆ Epair ∪ Eosc := by
    intro ω hω
    by_contra hnot
    have hpair : ω ∉ Epair := fun h => hnot (Or.inl h)
    have hEω : ω ∉ Eosc := fun h => hnot (Or.inr h)
    haveI : Nonempty (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
      ⟨(⟨0, by norm_num⟩, ⟨0, by norm_num⟩)⟩
    have hbdd : BddAbove (Set.range (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 =>
        if |(p.1 : ℝ) - (p.2 : ℝ)| ≤ (1 / 2 : ℝ) ^ n then
          |normalizedWindowSumDiff μ X s t (p.1 : ℝ) (p.2 : ℝ) yv ω| else 0)) := by
      refine ⟨2 * Real.sqrt (s.card : ℝ), ?_⟩
      rintro _ ⟨p, rfl⟩
      simp only []
      by_cases h : |(p.1 : ℝ) - (p.2 : ℝ)| ≤ (1 / 2 : ℝ) ^ n
      · rw [if_pos h]
        exact abs_normalizedWindowSumDiff_le X hXm s hs t (p.1 : ℝ) (p.2 : ℝ) yv ω
      · rw [if_neg h]
        positivity
    obtain ⟨p, hp⟩ := (lt_ciSup_iff hbdd).mp hω
    by_cases hclose : |(p.1 : ℝ) - (p.2 : ℝ)| ≤ (1 / 2 : ℝ) ^ n
    · rw [if_pos hclose] at hp
      -- the pointwise deterministic bound
      have hx : |normalizedWindowSumDiff μ X s t (p.1 : ℝ) (proj n (p.1 : ℝ)) yv ω| ≤ osc n := by
        refine hOscBound ω hEω _ _ ?_
        exact hprojclose n (p.1 : ℝ) p.1.2
      have hy : |normalizedWindowSumDiff μ X s t (proj n (p.2 : ℝ)) (p.2 : ℝ) yv ω| ≤ osc n := by
        refine hOscBound ω hEω _ _ ?_
        rw [abs_sub_comm]
        exact hprojclose n (p.2 : ℝ) p.2.2
      have hmid : |normalizedWindowSumDiff μ X s t (proj n (p.1 : ℝ)) (proj n (p.2 : ℝ)) yv ω|
          ≤ ε n := by
        have hmem : (proj n (p.1 : ℝ), proj n (p.2 : ℝ)) ∈ PNn := by
          refine hPNmem n _ (hprojmem n _) _ (hprojmem n _) ?_
          calc |proj n (p.1 : ℝ) - proj n (p.2 : ℝ)|
              ≤ |proj n (p.1 : ℝ) - (p.1 : ℝ)| + |(p.1 : ℝ) - (p.2 : ℝ)|
                + |(p.2 : ℝ) - proj n (p.2 : ℝ)| := by
                have h := abs_sub_le (proj n (p.1 : ℝ)) (p.1 : ℝ) (proj n (p.2 : ℝ))
                have h2 := abs_sub_le (p.1 : ℝ) (p.2 : ℝ) (proj n (p.2 : ℝ))
                linarith
            _ ≤ (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n := by
                have ha : |proj n (p.1 : ℝ) - (p.1 : ℝ)| ≤ (1 / 2 : ℝ) ^ n := by
                  rw [abs_sub_comm]; exact hprojclose n (p.1 : ℝ) p.1.2
                have hb := hprojclose n (p.2 : ℝ) p.2.2
                linarith
            _ = 3 * (1 / 2 : ℝ) ^ n := by ring
        by_contra hlt
        exact hpair ⟨_, hmem, le_of_lt (not_le.mp hlt)⟩
      have hsplit : |normalizedWindowSumDiff μ X s t (p.1 : ℝ) (p.2 : ℝ) yv ω|
          ≤ |normalizedWindowSumDiff μ X s t (p.1 : ℝ) (proj n (p.1 : ℝ)) yv ω|
            + |normalizedWindowSumDiff μ X s t (proj n (p.1 : ℝ)) (proj n (p.2 : ℝ)) yv ω|
            + |normalizedWindowSumDiff μ X s t (proj n (p.2 : ℝ)) (p.2 : ℝ) yv ω| := by
        have h1 := normalizedWindowSumDiff_add (μ := μ) X s t (p.1 : ℝ) (proj n (p.1 : ℝ)) (p.2 : ℝ) yv ω
        have h2 := normalizedWindowSumDiff_add (μ := μ) X s t (proj n (p.1 : ℝ)) (proj n (p.2 : ℝ)) (p.2 : ℝ) yv ω
        have h3 : normalizedWindowSumDiff μ X s t (p.1 : ℝ) (p.2 : ℝ) yv ω
            = normalizedWindowSumDiff μ X s t (p.1 : ℝ) (proj n (p.1 : ℝ)) yv ω
              + (normalizedWindowSumDiff μ X s t (proj n (p.1 : ℝ)) (proj n (p.2 : ℝ)) yv ω
              + normalizedWindowSumDiff μ X s t (proj n (p.2 : ℝ)) (p.2 : ℝ) yv ω) := by
          linarith
        rw [h3]
        linarith [abs_add_le (normalizedWindowSumDiff μ X s t (p.1 : ℝ) (proj n (p.1 : ℝ)) yv ω)
          (normalizedWindowSumDiff μ X s t (proj n (p.1 : ℝ)) (proj n (p.2 : ℝ)) yv ω
            + normalizedWindowSumDiff μ X s t (proj n (p.2 : ℝ)) (p.2 : ℝ) yv ω),
          abs_add_le (normalizedWindowSumDiff μ X s t (proj n (p.1 : ℝ)) (proj n (p.2 : ℝ)) yv ω)
          (normalizedWindowSumDiff μ X s t (proj n (p.2 : ℝ)) (p.2 : ℝ) yv ω)]
      linarith
    · rw [if_neg hclose] at hp
      linarith
  have hfin : μ.real {ω | eps < (⨆ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
        if |(p.1 : ℝ) - (p.2 : ℝ)| ≤ (1 / 2 : ℝ) ^ n then
          |normalizedWindowSumDiff μ X s t (p.1 : ℝ) (p.2 : ℝ) yv ω| else 0)}
      ≤ μ.real (Epair ∪ Eosc) := measureReal_mono hsub (measure_ne_top μ _)
  have hunion : μ.real (Epair ∪ Eosc) ≤ μ.real Epair + μ.real Eosc :=
    measureReal_union_le (μ := μ) _ _
  have hEosc' : μ.real Eosc ≤ prob n := hEosc
  linarith

end SteinGate
