/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Certified two-sided sequential-convolution tail bracket (item 12.18)

**Plan-id:** SB-P11-GALERKIN-CONVOLUTION-TAIL

**Purpose.** `Numerics/WeightedChiSquareBoxTail.lean`'s `BoxTailCertificate` enumerates a full
Cartesian grid across `d` dimensions (`m` cells per axis, `m^d` cells total) to bracket
`P(Σᵢ wᵢZᵢ² > q)`. That is fine for `d ≈ 2`–`10`, but the item-12.16/12.17 diagnostic pilot found
that a *small* head rank (`r ≤ 64`, in fact `r ≈ 32` already lands the combined coupling budget
at a workable fraction of the target quantile) is exactly what `CvMGalerkinPracticalCertificate
.lean`'s Laurent–Massart-sharpened composition needs — and a box-tail checker at `d = 32` is
computationally out of reach (`m^32` cells for any useful `m`). This file replaces the
Cartesian-grid mechanism with a **sequential convolution**: build the CDF bracket for
`Σᵢ<ᵣ θᵢZᵢ²` one term at a time. Sequential folding removes the box-tail checker's `m^r`
blowup entirely, but the schoolbook convolution implemented directly below (a plain double
sum per step) still costs `O(N²)` per term, `O(r·N²)` overall — a large win over `O(N^r)`
but not yet the final target. The exact NTT/CRT backend recorded as future work (see below)
is aimed at `O(N log N)` per term, `O(r·N log N)` overall, for the full `N ≈ 24 000`-cell
resolution the r = 32 pilot needs.

**The recursion** (validated numerically against Davies/Imhof and against a direct large-`N`
Python pilot before this file was written). Maintain a running CDF bracket `[Flo, Fhi] : ℕ → ℝ`
over a grid of width `h` up to `x_max = N·h`, representing `Flo k ≤ P(S ≤ k·h) ≤ Fhi k` for the
partial sum `S` accumulated so far. Convolving with a fresh, independent, nonnegative term `Y`
whose *exact* cell probabilities `p : ℕ → ℝ` are known (`p j = P(Y ∈ [j·h, (j+1)·h))`):

```
Flo_new k = Σ_{j : j+1 ≤ k} p j * Flo (k-j-1)      -- rightmost/worst-case sub-cell position
Fhi_new k = Σ_{j : j ≤ k}   p j * Fhi (k-j)          -- leftmost/best-case sub-cell position
```

Mass of `Y` beyond `x_max` is **never renormalized away**: it is proved mathematically irrelevant
to `P(S ≤ z)` for `z < x_max` (a nonnegative partial sum only grows, so once `Y ≥ x_max > z` the
event `S ≤ z` is already excluded), so omitting it from the sums above is not an approximation —
it is the exact contribution of that mass, which is zero (`mu_le_stepHi`/`stepLo_le_mu`'s
`k < N` hypothesis is exactly what makes this rigorous).

**Architecture of this file:**
  ✔ `sumLaw` — the law of `X + Y` for independent `X, Y`, as a pushforward of a product measure
  ✔ `cdf_bracket_convolve` — the **core, generic, two-measure convolution soundness theorem**:
    not tied to chi-square, weighted sums, or any specific application
  ✔ `foldSumLaw` / `foldFlo` / `foldFhi` / `foldl_cdf_bracket_sound` — the `r`-term sequential
    fold, by structural induction reusing `cdf_bracket_convolve` as the inductive step
  ✔ `ConvolutionTailCertificate` — the outer certificate (`verify`, `verify_sound`), pairing each
    term's law directly with its certified rational cell histogram
  ✔ a schoolbook (2-term, hand-checked) correctness fixture

**Explicitly out of scope for this file (follow-up work, not attempted here):**
  - An **exact NTT/CRT backend** for evaluating the recursion at the full `N ≈ 24 000`-cell
    resolution the r = 32 pilot needed to hit a `≤ 0.002` bracket width. The soundness theorems
    above are stated for *any* certified rational histogram/bracket data regardless of how it was
    produced, so they do not depend on this — but the *practical* generation of a 24 000-cell,
    32-term certificate via naive `ℚ` arithmetic is too slow to be a realistic
    `native_decide`/kernel-reduction target. A number-theoretic-transform-based exact-integer
    convolution (with `ℚ` numerators handled by a common denominator plus CRT reconstruction) is
    the natural fix and is recorded here as a separate work package.
  - Correspondingly, **floating-point FFT is never used to produce a soundness-critical numeral**
    inside this file — the schoolbook fixture below uses only exact rational arithmetic. Floating
    FFT (as used in the Python pilot) is a *certificate-generation* tool that lives entirely
    outside Lean; the trust boundary is the `verify` predicate, not the generator.
  - Deriving the chi-square-1 histogram bounds themselves from `Numerics/GaussianIntervalMass.lean`
    (via `χ²₁ = Z²`, so cell masses reduce to Gaussian interval masses at `±√(cell)`) is a
    downstream connecting task; this file's certificate takes histogram bounds as certified input
    data, exactly as `WeightedChiSquareBoxTail.lean`'s `BoxTailCertificate` takes weight brackets
    as certified input rather than deriving them.
-/
import Mathlib
import SteinGate.Compatibility
namespace SteinGate

open MeasureTheory Finset
open scoped ENNReal

/-! ## The core, generic two-measure convolution bracket -/

section CoreConvolution

/-- The law of `X + Y` for independent `X` (law `μ`) and `Y` (law `ν`), as the pushforward of the
product measure under addition. -/
noncomputable def sumLaw (μ ν : Measure ℝ) : Measure ℝ :=
  (μ.prod ν).map (fun p => p.1 + p.2)

theorem measurable_add_fst_snd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop

instance sumLaw.instIsProbabilityMeasure (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (sumLaw μ ν) :=
  Measure.isProbabilityMeasure_map measurable_add_fst_snd.aemeasurable

theorem sumLaw_apply_Iic (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (z : ℝ) :
    sumLaw μ ν (Set.Iic z) = ∫⁻ y, μ (Set.Iic (z - y)) ∂ν := by
  unfold sumLaw
  rw [Measure.map_apply measurable_add_fst_snd measurableSet_Iic,
    Measure.prod_apply_symm (measurableSet_Iic.preimage measurable_add_fst_snd)]
  congr 1
  funext y
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Iic]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- The upper-bound step function for the convolution recursion: on cell `j` (`j < N`), the
value is `Fhi (k - j)` if `j ≤ k`, else `0`. -/
noncomputable def stepHi (Fhi : ℕ → ℝ) (N k : ℕ) (h : ℝ) : ℝ → ℝ≥0∞ :=
  fun y => ∑ j ∈ Finset.range N,
    (Set.Ico ((j : ℝ) * h) (((j : ℕ) + 1 : ℝ) * h)).indicator
      (fun _ => ENNReal.ofReal (if j ≤ k then Fhi (k - j) else 0)) y

/-- The lower-bound step function for the convolution recursion: on cell `j` (`j < N`), the
value is `Flo (k - j - 1)` if `j + 1 ≤ k`, else `0`. -/
noncomputable def stepLo (Flo : ℕ → ℝ) (N k : ℕ) (h : ℝ) : ℝ → ℝ≥0∞ :=
  fun y => ∑ j ∈ Finset.range N,
    (Set.Ico ((j : ℝ) * h) (((j : ℕ) + 1 : ℝ) * h)).indicator
      (fun _ => ENNReal.ofReal (if j + 1 ≤ k then Flo (k - j - 1) else 0)) y

theorem lintegral_stepHi (ν : Measure ℝ) [IsFiniteMeasure ν] (Fhi : ℕ → ℝ) (hFhi_nonneg : ∀ m, 0 ≤ Fhi m)
    (N k : ℕ) (h : ℝ)
    (p : ℕ → ℝ) (hp : ∀ j, p j = ν.real (Set.Ico ((j : ℝ) * h) (((j : ℕ) + 1 : ℝ) * h))) :
    ∫⁻ y, stepHi Fhi N k h y ∂ν
      = ENNReal.ofReal (∑ j ∈ Finset.range N, p j * (if j ≤ k then Fhi (k - j) else 0)) := by
  have hnonneg : ∀ j ∈ Finset.range N, 0 ≤ p j * (if j ≤ k then Fhi (k - j) else 0) := by
    intro j _
    apply mul_nonneg (hp j ▸ measureReal_nonneg (μ := ν))
    split_ifs
    · exact hFhi_nonneg _
    · exact le_refl 0
  unfold stepHi
  rw [lintegral_finsetSum _ (fun j _ => measurable_const.indicator measurableSet_Ico),
    ENNReal.ofReal_sum_of_nonneg hnonneg]
  apply Finset.sum_congr rfl
  intro j _
  rw [lintegral_indicator_const measurableSet_Ico, hp j, ENNReal.ofReal_mul
    (measureReal_nonneg (μ := ν)), ofReal_measureReal (measure_ne_top ν _), mul_comm]

theorem lintegral_stepLo (ν : Measure ℝ) [IsFiniteMeasure ν] (Flo : ℕ → ℝ)
    (hFlo_nonneg : ∀ m, 0 ≤ Flo m) (N k : ℕ) (h : ℝ)
    (p : ℕ → ℝ) (hp : ∀ j, p j = ν.real (Set.Ico ((j : ℝ) * h) (((j : ℕ) + 1 : ℝ) * h))) :
    ∫⁻ y, stepLo Flo N k h y ∂ν
      = ENNReal.ofReal (∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then Flo (k - j - 1) else 0)) := by
  have hnonneg : ∀ j ∈ Finset.range N, 0 ≤ p j * (if j + 1 ≤ k then Flo (k - j - 1) else 0) := by
    intro j _
    apply mul_nonneg (hp j ▸ measureReal_nonneg (μ := ν))
    split_ifs
    · exact hFlo_nonneg _
    · exact le_refl 0
  unfold stepLo
  rw [lintegral_finsetSum _ (fun j _ => measurable_const.indicator measurableSet_Ico),
    ENNReal.ofReal_sum_of_nonneg hnonneg]
  apply Finset.sum_congr rfl
  intro j _
  rw [lintegral_indicator_const measurableSet_Ico, hp j, ENNReal.ofReal_mul
    (measureReal_nonneg (μ := ν)), ofReal_measureReal (measure_ne_top ν _), mul_comm]

/-- Two grid cells that both contain `y` must be the same cell. -/
theorem cells_disjoint_of_ne {h : ℝ} (hh : 0 < h) {j j' : ℕ} {y : ℝ}
    (hyj : y ∈ Set.Ico ((j : ℝ) * h) (((j : ℕ) + 1 : ℝ) * h))
    (hmem : y ∈ Set.Ico ((j' : ℝ) * h) (((j' : ℕ) + 1 : ℝ) * h)) : j' = j := by
  have h1 : (j' : ℝ) * h < ((j : ℕ) + 1 : ℝ) * h := lt_of_le_of_lt hmem.1 hyj.2
  have h2 : (j : ℝ) * h < ((j' : ℕ) + 1 : ℝ) * h := lt_of_le_of_lt hyj.1 hmem.2
  have h1' : j' < j + 1 := by exact_mod_cast (mul_lt_mul_iff_of_pos_right hh).mp h1
  have h2' : j < j' + 1 := by exact_mod_cast (mul_lt_mul_iff_of_pos_right hh).mp h2
  omega

/-- Every nonnegative point below the grid's extent `N·h` lies in one of the `N` tracked cells. -/
theorem exists_cell_of_nonneg_lt (h : ℝ) (hh : 0 < h) (N : ℕ) (y : ℝ) (hy0 : 0 ≤ y)
    (hyN : y < (N : ℝ) * h) :
    ∃ j, j < N ∧ y ∈ Set.Ico ((j : ℝ) * h) (((j : ℕ) + 1 : ℝ) * h) := by
  set j := ⌊y / h⌋₊ with hjdef
  have hydiv0 : 0 ≤ y / h := div_nonneg hy0 hh.le
  have hjle : (j : ℝ) ≤ y / h := Nat.floor_le hydiv0
  have hylt : y / h < N := (div_lt_iff₀ hh).mpr (by linarith)
  have hjN : (j : ℝ) < N := lt_of_le_of_lt hjle hylt
  have hjN' : j < N := by exact_mod_cast hjN
  refine ⟨j, hjN', ?_, ?_⟩
  · calc (j : ℝ) * h ≤ (y / h) * h := by apply mul_le_mul_of_nonneg_right hjle hh.le
      _ = y := by field_simp
  · have hlt1 : y / h < (j : ℝ) + 1 := Nat.lt_floor_add_one (y / h)
    calc y = (y / h) * h := by field_simp
      _ < ((j : ℝ) + 1) * h := by apply mul_lt_mul_of_pos_right hlt1 hh

/-- **Pointwise upper bound (correct direction: `stepHi` dominates `μ`'s value).** For `y ≥ 0`
and `k < N` (so the query point `k·h` lies strictly inside the tracked grid),
`μ (Iic (k·h - y)) ≤ stepHi Fhi N k h y`; integrating over `ν` then gives an upper bound on
`sumLaw μ ν`'s CDF. -/
theorem mu_le_stepHi (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ0 : μ (Set.Iio (0 : ℝ)) = 0)
    (h : ℝ) (hh : 0 < h) (N k : ℕ) (hk : k < N) (Fhi : ℕ → ℝ)
    (hFhi : ∀ m, m < N → μ.real (Set.Iic ((m : ℝ) * h)) ≤ Fhi m) (y : ℝ) (hy0 : 0 ≤ y) :
    μ (Set.Iic ((k : ℝ) * h - y)) ≤ stepHi Fhi N k h y := by
  unfold stepHi
  by_cases hyN : ∃ j ∈ Finset.range N, y ∈ Set.Ico ((j : ℝ) * h) (((j : ℕ) + 1 : ℝ) * h)
  · obtain ⟨j, hjN, hyj⟩ := hyN
    have huniq : ∀ j' ∈ Finset.range N, j' ≠ j →
        y ∉ Set.Ico ((j' : ℝ) * h) (((j' : ℕ) + 1 : ℝ) * h) :=
      fun j' _ hne hmem => hne (cells_disjoint_of_ne hh hyj hmem)
    rw [Finset.sum_eq_single j (fun j' hj' hne => by
      rw [Set.indicator_of_notMem (huniq j' hj' hne)]) (fun hnj => absurd hjN hnj)]
    rw [Set.indicator_of_mem hyj]
    by_cases hjk : j ≤ k
    · simp only [hjk, ite_true]
      have hle : (k : ℝ) * h - y ≤ ((k - j : ℕ) : ℝ) * h := by
        have hcast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := by rw [Nat.cast_sub hjk]
        rw [hcast]; nlinarith [hyj.1]
      calc μ (Set.Iic ((k : ℝ) * h - y))
          ≤ μ (Set.Iic (((k - j : ℕ) : ℝ) * h)) := measure_mono (Set.Iic_subset_Iic.mpr hle)
        _ = ENNReal.ofReal (μ.real (Set.Iic (((k - j : ℕ) : ℝ) * h))) :=
            (ofReal_measureReal (measure_ne_top μ _)).symm
        _ ≤ ENNReal.ofReal (Fhi (k - j)) := by gcongr; exact hFhi (k - j) (by omega)
    · simp only [hjk, ite_false, ENNReal.ofReal_zero]
      have hneg : (k : ℝ) * h - y < 0 := by
        have hjk' : k + 1 ≤ j := by omega
        have : ((k : ℕ) + 1 : ℝ) * h ≤ (j : ℝ) * h := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hh)
          exact_mod_cast hjk'
        nlinarith [hyj.1]
      have hsub : Set.Iic ((k : ℝ) * h - y) ⊆ Set.Iio (0 : ℝ) := fun x hx => lt_of_le_of_lt hx hneg
      calc μ (Set.Iic ((k : ℝ) * h - y)) ≤ μ (Set.Iio (0:ℝ)) := measure_mono hsub
        _ = 0 := hμ0
        _ ≤ 0 := le_refl 0
  · push Not at hyN
    rw [Finset.sum_eq_zero (fun j hj => Set.indicator_of_notMem (hyN j hj) _)]
    have hyge : (N : ℝ) * h ≤ y := by
      by_contra hcon
      push Not at hcon
      obtain ⟨j, hjN', hjmem⟩ := exists_cell_of_nonneg_lt h hh N y hy0 hcon
      exact hyN j (Finset.mem_range.mpr hjN') hjmem
    have hneg : (k : ℝ) * h - y < 0 := by
      have hkN : (k : ℝ) < N := by exact_mod_cast hk
      nlinarith
    have hsub : Set.Iic ((k : ℝ) * h - y) ⊆ Set.Iio (0 : ℝ) := fun x hx => lt_of_le_of_lt hx hneg
    calc μ (Set.Iic ((k : ℝ) * h - y)) ≤ μ (Set.Iio (0:ℝ)) := measure_mono hsub
      _ = 0 := hμ0
      _ ≤ 0 := le_refl 0

/-- **Pointwise lower bound**: `stepLo` is always `≤ μ (Iic (k·h - y))`. -/
theorem stepLo_le_mu (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ) (hh : 0 < h) (N k : ℕ)
    (hk : k < N) (Flo : ℕ → ℝ) (hFlo : ∀ m, m < N → Flo m ≤ μ.real (Set.Iic ((m : ℝ) * h)))
    (y : ℝ) :
    stepLo Flo N k h y ≤ μ (Set.Iic ((k : ℝ) * h - y)) := by
  unfold stepLo
  by_cases hyN : ∃ j ∈ Finset.range N, y ∈ Set.Ico ((j : ℝ) * h) (((j : ℕ) + 1 : ℝ) * h)
  · obtain ⟨j, hjN, hyj⟩ := hyN
    have huniq : ∀ j' ∈ Finset.range N, j' ≠ j →
        y ∉ Set.Ico ((j' : ℝ) * h) (((j' : ℕ) + 1 : ℝ) * h) :=
      fun j' _ hne hmem => hne (cells_disjoint_of_ne hh hyj hmem)
    rw [Finset.sum_eq_single j (fun j' hj' hne => by
      rw [Set.indicator_of_notMem (huniq j' hj' hne)]) (fun hnj => absurd hjN hnj)]
    rw [Set.indicator_of_mem hyj]
    by_cases hjk : j + 1 ≤ k
    · simp only [hjk, ite_true]
      have hle : ((k - j - 1 : ℕ) : ℝ) * h ≤ (k : ℝ) * h - y := by
        have hcast : ((k - j - 1 : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) - 1 := by
          have h2 : (k - j - 1 : ℕ) = k - (j + 1) := by omega
          rw [h2, Nat.cast_sub hjk]
          push_cast
          ring
        rw [hcast]
        nlinarith [hyj.2]
      calc ENNReal.ofReal (Flo (k - j - 1))
          ≤ ENNReal.ofReal (μ.real (Set.Iic (((k - j - 1 : ℕ) : ℝ) * h))) := by
            gcongr; exact hFlo (k - j - 1) (by omega)
        _ = μ (Set.Iic (((k - j - 1 : ℕ) : ℝ) * h)) := ofReal_measureReal (measure_ne_top μ _)
        _ ≤ μ (Set.Iic ((k : ℝ) * h - y)) := by
            apply measure_mono
            exact Set.Iic_subset_Iic.mpr hle
    · simp only [hjk, ite_false, ENNReal.ofReal_zero]
      exact bot_le
  · push Not at hyN
    rw [Finset.sum_eq_zero (fun j hj => Set.indicator_of_notMem (hyN j hj) _)]
    exact bot_le

/-- **The core generic two-sided convolution soundness theorem.** `μ` (the running partial-sum
law) has a certified CDF bracket `[Flo, Fhi]` at grid points `0, h, …, N·h`; `ν` (the fresh,
independent, nonnegative term) has *exact* cell probabilities `p : ℕ → ℝ` on `[0,h), [h,2h), …`.
Both `μ` and `ν` are supported on `[0, ∞)`. For any grid index `k < N`, the convolved-law CDF at
`k·h` is sandwiched between the recursion's lower and upper sums. -/
theorem cdf_bracket_convolve (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ0 : μ (Set.Iio (0 : ℝ)) = 0) (hν0 : ν (Set.Iio (0 : ℝ)) = 0)
    (h : ℝ) (hh : 0 < h) (N : ℕ)
    (p : ℕ → ℝ) (hp : ∀ j, p j = ν.real (Set.Ico ((j : ℝ) * h) (((j : ℕ) + 1 : ℝ) * h)))
    (Flo Fhi : ℕ → ℝ)
    (hFlo : ∀ m, m < N → Flo m ≤ μ.real (Set.Iic ((m : ℝ) * h)))
    (hFhi : ∀ m, m < N → μ.real (Set.Iic ((m : ℝ) * h)) ≤ Fhi m)
    (hFlo_nonneg : ∀ m, 0 ≤ Flo m) (hFhi_nonneg : ∀ m, 0 ≤ Fhi m)
    (k : ℕ) (hk : k < N) :
    (∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then Flo (k - j - 1) else 0))
        ≤ (sumLaw μ ν).real (Set.Iic ((k : ℝ) * h))
      ∧ (sumLaw μ ν).real (Set.Iic ((k : ℝ) * h))
        ≤ ∑ j ∈ Finset.range N, p j * (if j ≤ k then Fhi (k - j) else 0) := by
  have hlin : sumLaw μ ν (Set.Iic ((k : ℝ) * h)) = ∫⁻ y, μ (Set.Iic ((k : ℝ) * h - y)) ∂ν :=
    sumLaw_apply_Iic μ ν _
  have hae0 : ∀ᵐ y ∂ν, 0 ≤ y := by
    rw [ae_iff]
    simpa [Set.Iio] using hν0
  have hlow : ∫⁻ y, stepLo Flo N k h y ∂ν ≤ ∫⁻ y, μ (Set.Iic ((k : ℝ) * h - y)) ∂ν :=
    lintegral_mono (fun y => stepLo_le_mu μ h hh N k hk Flo hFlo y)
  have hup : ∫⁻ y, μ (Set.Iic ((k : ℝ) * h - y)) ∂ν ≤ ∫⁻ y, stepHi Fhi N k h y ∂ν :=
    lintegral_mono_ae (hae0.mono (fun y hy0 => mu_le_stepHi μ hμ0 h hh N k hk Fhi hFhi y hy0))
  rw [lintegral_stepLo ν Flo hFlo_nonneg N k h p hp] at hlow
  rw [lintegral_stepHi ν Fhi hFhi_nonneg N k h p hp] at hup
  constructor
  · have hsumnn : 0 ≤ ∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then Flo (k - j - 1) else 0) := by
      apply Finset.sum_nonneg
      intro j _
      apply mul_nonneg (hp j ▸ measureReal_nonneg (μ := ν))
      split_ifs
      · exact hFlo_nonneg _
      · exact le_refl 0
    have := hlow.trans (le_of_eq hlin.symm)
    calc (∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then Flo (k - j - 1) else 0))
        = ENNReal.toReal (ENNReal.ofReal
            (∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then Flo (k - j - 1) else 0))) :=
          (ENNReal.toReal_ofReal hsumnn).symm
      _ ≤ ENNReal.toReal (sumLaw μ ν (Set.Iic ((k : ℝ) * h))) := by
          apply ENNReal.toReal_mono (measure_ne_top _ _) this
      _ = (sumLaw μ ν).real (Set.Iic ((k : ℝ) * h)) := rfl
  · have hsumnn : 0 ≤ ∑ j ∈ Finset.range N, p j * (if j ≤ k then Fhi (k - j) else 0) := by
      apply Finset.sum_nonneg
      intro j _
      apply mul_nonneg (hp j ▸ measureReal_nonneg (μ := ν))
      split_ifs
      · exact hFhi_nonneg _
      · exact le_refl 0
    have := (le_of_eq hlin).trans hup
    calc (sumLaw μ ν).real (Set.Iic ((k : ℝ) * h))
        = ENNReal.toReal (sumLaw μ ν (Set.Iic ((k : ℝ) * h))) := rfl
      _ ≤ ENNReal.toReal (ENNReal.ofReal
            (∑ j ∈ Finset.range N, p j * (if j ≤ k then Fhi (k - j) else 0))) :=
          ENNReal.toReal_mono (by finiteness) this
      _ = ∑ j ∈ Finset.range N, p j * (if j ≤ k then Fhi (k - j) else 0) :=
          ENNReal.toReal_ofReal hsumnn

end CoreConvolution

/-! ## The `r`-term sequential fold -/

section SequentialFold

/-- The law of the sum of a list of independent, nonnegative real random variables (given as a
list of their laws), built by repeated `sumLaw`, starting from the point mass at `0` (the law of
the empty sum). -/
noncomputable def foldSumLaw (l : List (Measure ℝ)) : Measure ℝ :=
  l.foldl sumLaw (Measure.dirac 0)

theorem foldl_sumLaw_isProbabilityMeasure (l : List (Measure ℝ))
    (hl : ∀ ν ∈ l, IsProbabilityMeasure ν) (μ : Measure ℝ) (hμ : IsProbabilityMeasure μ) :
    IsProbabilityMeasure (l.foldl sumLaw μ) := by
  induction l generalizing μ with
  | nil => simpa using hμ
  | cons ν l ih =>
      have hν : IsProbabilityMeasure ν := hl ν List.mem_cons_self
      have hσ : IsProbabilityMeasure (sumLaw μ ν) := sumLaw.instIsProbabilityMeasure μ ν
      rw [List.foldl_cons]
      exact ih (fun ν' hν' => hl ν' (List.mem_cons_of_mem _ hν')) (sumLaw μ ν) hσ

theorem foldSumLaw.isProbabilityMeasure (l : List (Measure ℝ))
    (hl : ∀ ν ∈ l, IsProbabilityMeasure ν) : IsProbabilityMeasure (foldSumLaw l) :=
  foldl_sumLaw_isProbabilityMeasure l hl (Measure.dirac 0) inferInstance

/-- The list-folded lower/upper CDF-bracket arrays: starting from the exact (constant `1`) CDF
of the point mass at `0`, apply the single-term convolution recursion once per element of `ps`
(each element being the exact cell-probability function `p : ℕ → ℝ` of one term). -/
def foldFlo (N : ℕ) (ps : List (ℕ → ℝ)) : ℕ → ℝ :=
  ps.foldl (fun Flo p k => ∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then Flo (k - j - 1) else 0))
    (fun _ => 1)

def foldFhi (N : ℕ) (ps : List (ℕ → ℝ)) : ℕ → ℝ :=
  ps.foldl (fun Fhi p k => ∑ j ∈ Finset.range N, p j * (if j ≤ k then Fhi (k - j) else 0))
    (fun _ => 1)

/-- The sum of two nonnegative-supported laws is again nonnegative-supported. -/
theorem sumLaw_Iio_zero (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (hμ0 : μ (Set.Iio (0:ℝ)) = 0) (hν0 : ν (Set.Iio (0:ℝ)) = 0) :
    sumLaw μ ν (Set.Iio (0:ℝ)) = 0 := by
  unfold sumLaw
  rw [Measure.map_apply measurable_add_fst_snd measurableSet_Iio]
  have hsub : (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iio (0:ℝ)
      ⊆ (Set.Iio (0:ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iio (0:ℝ)) := by
    intro p hp
    simp only [Set.mem_preimage, Set.mem_Iio] at hp
    by_contra hcon
    simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and,
      Set.mem_Iio, not_or, not_lt] at hcon
    linarith [hcon.1, hcon.2]
  apply le_antisymm _ bot_le
  calc (μ.prod ν) ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iio (0:ℝ))
      ≤ (μ.prod ν) ((Set.Iio (0:ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iio (0:ℝ))) :=
        measure_mono hsub
    _ ≤ (μ.prod ν) (Set.Iio (0:ℝ) ×ˢ Set.univ) + (μ.prod ν) (Set.univ ×ˢ Set.Iio (0:ℝ)) :=
        measure_union_le _ _
    _ = 0 := by rw [Measure.prod_prod, Measure.prod_prod, hμ0, hν0]; simp

/-- **The `r`-term sequential fold soundness theorem.** Generalizes `cdf_bracket_convolve` from
one convolution step to an arbitrary list of independent, nonnegative terms: threading the
starting bracket `[Flo0, Fhi0]` (for a starting law `μ0`) through one convolution step per list
element reproduces `foldFlo`/`foldFhi`, and the result remains a sound CDF bracket, at every
grid index `k < N`, for the total sum's law `(terms.map Prod.fst).foldl sumLaw μ0`. Proved by
structural induction on the term list, generalizing over the starting law/bracket, reusing
`cdf_bracket_convolve` as the inductive step. -/
theorem foldl_cdf_bracket_sound (N : ℕ) (h : ℝ) (hh : 0 < h) (terms : List (Measure ℝ × (ℕ → ℝ)))
    (hterm_prob : ∀ t ∈ terms, IsProbabilityMeasure t.1)
    (hterm_supp : ∀ t ∈ terms, t.1 (Set.Iio (0 : ℝ)) = 0)
    (hterm_hist : ∀ t ∈ terms, ∀ j, t.2 j = t.1.real (Set.Ico ((j : ℝ) * h) (((j:ℕ)+1:ℝ)*h))) :
    ∀ (μ0 : Measure ℝ), IsProbabilityMeasure μ0 → μ0 (Set.Iio (0:ℝ)) = 0 →
    ∀ (Flo0 Fhi0 : ℕ → ℝ),
      (∀ m, m < N → Flo0 m ≤ μ0.real (Set.Iic ((m:ℝ)*h))) →
      (∀ m, m < N → μ0.real (Set.Iic ((m:ℝ)*h)) ≤ Fhi0 m) →
      (∀ m, 0 ≤ Flo0 m) → (∀ m, 0 ≤ Fhi0 m) →
    ∀ k, k < N →
    terms.foldl (fun Flo t k' =>
        ∑ j ∈ Finset.range N, t.2 j * (if j + 1 ≤ k' then Flo (k' - j - 1) else 0)) Flo0 k
      ≤ ((terms.map Prod.fst).foldl sumLaw μ0).real (Set.Iic ((k:ℝ)*h))
      ∧ ((terms.map Prod.fst).foldl sumLaw μ0).real (Set.Iic ((k:ℝ)*h))
        ≤ terms.foldl (fun Fhi t k' =>
            ∑ j ∈ Finset.range N, t.2 j * (if j ≤ k' then Fhi (k' - j) else 0)) Fhi0 k := by
  induction terms with
  | nil =>
      intro μ0 _ _ Flo0 Fhi0 hFlo0 hFhi0 _ _ k hk
      simp only [List.foldl_nil, List.map_nil]
      exact ⟨hFlo0 k hk, hFhi0 k hk⟩
  | cons t rest ih =>
      intro μ0 hμ0prob hμ0supp Flo0 Fhi0 hFlo0 hFhi0 hFlo0nn hFhi0nn k hk
      have htprob : IsProbabilityMeasure t.1 := hterm_prob t List.mem_cons_self
      have htsupp : t.1 (Set.Iio (0:ℝ)) = 0 := hterm_supp t List.mem_cons_self
      have hthist : ∀ j, t.2 j = t.1.real (Set.Ico ((j:ℝ)*h) (((j:ℕ)+1:ℝ)*h)) :=
        hterm_hist t List.mem_cons_self
      set Flo1 : ℕ → ℝ := fun k' =>
        ∑ j ∈ Finset.range N, t.2 j * (if j + 1 ≤ k' then Flo0 (k' - j - 1) else 0) with hFlo1def
      set Fhi1 : ℕ → ℝ := fun k' =>
        ∑ j ∈ Finset.range N, t.2 j * (if j ≤ k' then Fhi0 (k' - j) else 0) with hFhi1def
      have hconv : ∀ k', k' < N →
          Flo1 k' ≤ (sumLaw μ0 t.1).real (Set.Iic ((k':ℝ)*h))
            ∧ (sumLaw μ0 t.1).real (Set.Iic ((k':ℝ)*h)) ≤ Fhi1 k' := by
        intro k' hk'
        exact cdf_bracket_convolve μ0 t.1 hμ0supp htsupp h hh N t.2 hthist Flo0 Fhi0
          hFlo0 hFhi0 hFlo0nn hFhi0nn k' hk'
      have hFlo1nn : ∀ m, 0 ≤ Flo1 m := by
        intro m
        apply Finset.sum_nonneg
        intro j _
        apply mul_nonneg (hthist j ▸ measureReal_nonneg (μ := t.1))
        split_ifs
        · exact hFlo0nn _
        · exact le_refl 0
      have hFhi1nn : ∀ m, 0 ≤ Fhi1 m := by
        intro m
        apply Finset.sum_nonneg
        intro j _
        apply mul_nonneg (hthist j ▸ measureReal_nonneg (μ := t.1))
        split_ifs
        · exact hFhi0nn _
        · exact le_refl 0
      have hstep := ih (fun t' ht' => hterm_prob t' (List.mem_cons_of_mem _ ht'))
        (fun t' ht' => hterm_supp t' (List.mem_cons_of_mem _ ht'))
        (fun t' ht' => hterm_hist t' (List.mem_cons_of_mem _ ht'))
        (sumLaw μ0 t.1) (sumLaw.instIsProbabilityMeasure μ0 t.1)
        (sumLaw_Iio_zero μ0 t.1 hμ0supp htsupp)
        Flo1 Fhi1 (fun m hm => (hconv m hm).1) (fun m hm => (hconv m hm).2) hFlo1nn hFhi1nn k hk
      simpa [List.foldl_cons, hFlo1def, hFhi1def] using hstep

end SequentialFold

/-! ## The outer certificate: `verify` and `verify_sound` -/

section Certificate

/-- The list-folded lower/upper CDF-bracket arrays over `ℚ`, mirroring `foldFlo`/`foldFhi`
exactly but computed in exact rational arithmetic (the form a `native_decide`/`decide` check can
actually run). -/
def foldFloQ (N : ℕ) (ps : List (ℕ → ℚ)) : ℕ → ℚ :=
  ps.foldl (fun Flo p k => ∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then Flo (k - j - 1) else 0))
    (fun _ => 1)

def foldFhiQ (N : ℕ) (ps : List (ℕ → ℚ)) : ℕ → ℚ :=
  ps.foldl (fun Fhi p k => ∑ j ∈ Finset.range N, p j * (if j ≤ k then Fhi (k - j) else 0))
    (fun _ => 1)

theorem foldFloQ_cast_gen (N : ℕ) (ps : List (ℕ → ℚ)) :
    ∀ (Flo : ℕ → ℚ) (k : ℕ),
      ((ps.foldl (fun Flo p k => ∑ j ∈ Finset.range N, p j *
          (if j + 1 ≤ k then Flo (k - j - 1) else 0)) Flo k : ℚ) : ℝ)
        = (ps.map (fun p j => ((p j : ℚ) : ℝ))).foldl (fun Flo p k =>
            ∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then Flo (k - j - 1) else 0))
          (fun j => ((Flo j : ℚ) : ℝ)) k := by
  induction ps with
  | nil => intro Flo k; simp
  | cons p ps ih =>
      intro Flo k
      simp only [List.foldl_cons, List.map_cons]
      have hacc : (fun k' => (((∑ j ∈ Finset.range N,
              p j * (if j + 1 ≤ k' then Flo (k' - j - 1) else 0)) : ℚ) : ℝ))
          = (fun k' => ∑ j ∈ Finset.range N,
              ((p j : ℚ) : ℝ) * (if j + 1 ≤ k' then ((Flo (k' - j - 1) : ℚ) : ℝ) else 0)) := by
        funext k'
        push_cast
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> push_cast <;> ring
      rw [ih (fun k' => ∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k' then Flo (k' - j - 1) else 0))
        k, hacc]

theorem foldFloQ_cast (N : ℕ) (ps : List (ℕ → ℚ)) (k : ℕ) :
    ((foldFloQ N ps k : ℚ) : ℝ)
      = foldFlo N (ps.map (fun p j => ((p j : ℚ) : ℝ))) k := by
  unfold foldFloQ foldFlo
  simpa using foldFloQ_cast_gen N ps (fun _ => 1) k

theorem foldFhiQ_cast_gen (N : ℕ) (ps : List (ℕ → ℚ)) :
    ∀ (Fhi : ℕ → ℚ) (k : ℕ),
      ((ps.foldl (fun Fhi p k => ∑ j ∈ Finset.range N, p j *
          (if j ≤ k then Fhi (k - j) else 0)) Fhi k : ℚ) : ℝ)
        = (ps.map (fun p j => ((p j : ℚ) : ℝ))).foldl (fun Fhi p k =>
            ∑ j ∈ Finset.range N, p j * (if j ≤ k then Fhi (k - j) else 0))
          (fun j => ((Fhi j : ℚ) : ℝ)) k := by
  induction ps with
  | nil => intro Fhi k; simp
  | cons p ps ih =>
      intro Fhi k
      simp only [List.foldl_cons, List.map_cons]
      have hacc : (fun k' => (((∑ j ∈ Finset.range N,
              p j * (if j ≤ k' then Fhi (k' - j) else 0)) : ℚ) : ℝ))
          = (fun k' => ∑ j ∈ Finset.range N,
              ((p j : ℚ) : ℝ) * (if j ≤ k' then ((Fhi (k' - j) : ℚ) : ℝ) else 0)) := by
        funext k'
        push_cast
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> push_cast <;> ring
      rw [ih (fun k' => ∑ j ∈ Finset.range N, p j * (if j ≤ k' then Fhi (k' - j) else 0)) k, hacc]

theorem foldFhiQ_cast (N : ℕ) (ps : List (ℕ → ℚ)) (k : ℕ) :
    ((foldFhiQ N ps k : ℚ) : ℝ)
      = foldFhi N (ps.map (fun p j => ((p j : ℚ) : ℝ))) k := by
  unfold foldFhiQ foldFhi
  simpa using foldFhiQ_cast_gen N ps (fun _ => 1) k

/-- **The outer certificate.** `N` cells of rational width `h` up to `x_max = N·h`; `terms` pairs
each of the (up to `r`) independent, nonnegative terms with its *exact* rational cell-probability
histogram (`ℕ → ℚ`, `p j` giving the mass on `[j·h,(j+1)·h)`); `k` is the target grid index
(`q = k·h`). `verify` is a purely structural/numeric check (`h > 0`, `k < N`, all histogram
entries nonnegative) — it does **not** re-derive that the histograms are the true cell masses of
any particular law (e.g. weighted chi-square-1): that soundness is supplied externally to
`verify_sound`, exactly as `WeightedChiSquareBoxTail.lean`'s `BoxTailCertificate` takes its
weight brackets as certified input rather than deriving them. -/
structure ConvolutionTailCertificate where
  N : ℕ
  h : ℚ
  terms : List (Measure ℝ × (ℕ → ℚ))
  k : ℕ

/-- The certified lower bound on `P(S > q)`, `q = k·h`, i.e. `1 - F_hi(k)`. -/
def ConvolutionTailCertificate.pLo (c : ConvolutionTailCertificate) : ℚ :=
  1 - foldFhiQ c.N (c.terms.map Prod.snd) c.k

/-- The certified upper bound on `P(S > q)`, `q = k·h`, i.e. `1 - F_lo(k)`. -/
def ConvolutionTailCertificate.pHi (c : ConvolutionTailCertificate) : ℚ :=
  1 - foldFloQ c.N (c.terms.map Prod.snd) c.k

/-- Structural/numeric well-formedness only: `h > 0`, `k < N`, and every certified rational
histogram entry is nonnegative. Cannot (and does not) check that a `t.2` histogram is the true
cell distribution of its paired law `t.1` — that soundness is supplied to `verify_sound`. -/
def ConvolutionTailCertificate.verify (c : ConvolutionTailCertificate) : Bool :=
  decide (0 < c.h) && decide (c.k < c.N) &&
    c.terms.all (fun t => (List.range c.N).all (fun j => decide (0 ≤ t.2 j)))

/-- Direct bridge from a `List (Measure ℝ × (ℕ → ℚ))`-folded real accumulator to `foldFloQ`,
generalizing over an arbitrary starting real/rational accumulator pair related by casting
(avoiding any reliance on `List.foldl_map` at the call site). -/
theorem foldl_pair_FloQ_cast_gen (N : ℕ) (terms : List (Measure ℝ × (ℕ → ℚ))) :
    ∀ (Flo : ℕ → ℝ) (FloQ : ℕ → ℚ), (∀ m, Flo m = ((FloQ m : ℚ) : ℝ)) → ∀ k : ℕ,
      terms.foldl (fun Flo t k' => ∑ j ∈ Finset.range N, ((t.2 j : ℚ) : ℝ) *
          (if j + 1 ≤ k' then Flo (k' - j - 1) else 0)) Flo k
        = ((terms.map Prod.snd).foldl (fun FloQ p k' => ∑ j ∈ Finset.range N, p j *
            (if j + 1 ≤ k' then FloQ (k' - j - 1) else 0)) FloQ k : ℚ) := by
  induction terms with
  | nil => intro Flo FloQ hcorr k; simpa using hcorr k
  | cons t ts ih =>
      intro Flo FloQ hcorr k
      simp only [List.foldl_cons, List.map_cons]
      apply ih
      intro m
      push_cast
      apply Finset.sum_congr rfl
      intro j _
      rw [hcorr]
      split_ifs <;> ring

theorem foldl_pair_FhiQ_cast_gen (N : ℕ) (terms : List (Measure ℝ × (ℕ → ℚ))) :
    ∀ (Fhi : ℕ → ℝ) (FhiQ : ℕ → ℚ), (∀ m, Fhi m = ((FhiQ m : ℚ) : ℝ)) → ∀ k : ℕ,
      terms.foldl (fun Fhi t k' => ∑ j ∈ Finset.range N, ((t.2 j : ℚ) : ℝ) *
          (if j ≤ k' then Fhi (k' - j) else 0)) Fhi k
        = ((terms.map Prod.snd).foldl (fun FhiQ p k' => ∑ j ∈ Finset.range N, p j *
            (if j ≤ k' then FhiQ (k' - j) else 0)) FhiQ k : ℚ) := by
  induction terms with
  | nil => intro Fhi FhiQ hcorr k; simpa using hcorr k
  | cons t ts ih =>
      intro Fhi FhiQ hcorr k
      simp only [List.foldl_cons, List.map_cons]
      apply ih
      intro m
      push_cast
      apply Finset.sum_congr rfl
      intro j _
      rw [hcorr]
      split_ifs <;> ring

/-- **Soundness of the outer certificate.** Given that every paired term is an independent,
nonnegative-supported probability law whose exact cell histogram matches the certified rational
one, the certified interval `[pLo, pHi]` brackets the true tail probability `P(S > q)` of the
total sum `S`, `q = c.k · c.h`. -/
theorem ConvolutionTailCertificate.verify_sound (c : ConvolutionTailCertificate)
    (hverify : c.verify = true)
    (hterm_prob : ∀ t ∈ c.terms, IsProbabilityMeasure t.1)
    (hterm_supp : ∀ t ∈ c.terms, t.1 (Set.Iio (0 : ℝ)) = 0)
    (hterm_hist : ∀ t ∈ c.terms, ∀ j,
        ((t.2 j : ℚ) : ℝ) = t.1.real (Set.Ico ((j : ℝ) * (c.h : ℝ)) (((j:ℕ)+1:ℝ)*(c.h : ℝ)))) :
    (c.pLo : ℝ) ≤ (foldSumLaw (c.terms.map Prod.fst)).real {ω : ℝ | (c.k : ℝ) * (c.h : ℝ) < ω}
      ∧ (foldSumLaw (c.terms.map Prod.fst)).real {ω : ℝ | (c.k : ℝ) * (c.h : ℝ) < ω}
        ≤ (c.pHi : ℝ) := by
  simp only [ConvolutionTailCertificate.verify, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hverify
  obtain ⟨⟨hh, hk⟩, hnn⟩ := hverify
  set termsR : List (Measure ℝ × (ℕ → ℝ)) :=
    c.terms.map (fun t => (t.1, fun j => ((t.2 j : ℚ) : ℝ))) with htermsRdef
  have hfst : termsR.map Prod.fst = c.terms.map Prod.fst := by
    rw [htermsRdef, List.map_map]; rfl
  have hsnd : termsR.map Prod.snd = (c.terms.map Prod.snd).map (fun p j => ((p j : ℚ) : ℝ)) := by
    rw [htermsRdef, List.map_map, List.map_map]; rfl
  have hRterm_prob : ∀ t ∈ termsR, IsProbabilityMeasure t.1 := by
    intro t ht
    rw [htermsRdef, List.mem_map] at ht
    obtain ⟨p, hp, heq⟩ := ht
    rw [← heq]
    exact hterm_prob p hp
  have hRterm_supp : ∀ t ∈ termsR, t.1 (Set.Iio (0:ℝ)) = 0 := by
    intro t ht
    rw [htermsRdef, List.mem_map] at ht
    obtain ⟨p, hp, heq⟩ := ht
    rw [← heq]
    exact hterm_supp p hp
  have hRterm_hist : ∀ t ∈ termsR, ∀ j,
      t.2 j = t.1.real (Set.Ico ((j:ℝ)*(c.h:ℝ)) (((j:ℕ)+1:ℝ)*(c.h:ℝ))) := by
    intro t ht j
    rw [htermsRdef, List.mem_map] at ht
    obtain ⟨p, hp, heq⟩ := ht
    rw [← heq]
    exact hterm_hist p hp j
  have hdirac0 : (Measure.dirac (0:ℝ)) (Set.Iio (0:ℝ)) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio]
    simp
  have hdirac_eq : ∀ m : ℕ, (Measure.dirac (0:ℝ)).real (Set.Iic ((m:ℝ)*(c.h:ℝ))) = 1 := by
    intro m
    have h0mem : (0:ℝ) ∈ Set.Iic ((m:ℝ)*(c.h:ℝ)) := Set.mem_Iic.mpr (by positivity)
    rw [Measure.real, Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem h0mem]
    simp
  have hbracket := foldl_cdf_bracket_sound c.N (c.h : ℝ) (by exact_mod_cast hh) termsR
    hRterm_prob hRterm_supp hRterm_hist (Measure.dirac (0:ℝ)) inferInstance hdirac0
    (fun _ => 1) (fun _ => 1) (fun m _ => le_of_eq (hdirac_eq m).symm)
    (fun m _ => le_of_eq (hdirac_eq m))
    (by intro m; norm_num) (by intro m; norm_num) c.k (by exact_mod_cast hk)
  rw [hfst] at hbracket
  have hFlo_eq : termsR.foldl (fun Flo t k' =>
      ∑ j ∈ Finset.range c.N, t.2 j * (if j + 1 ≤ k' then Flo (k' - j - 1) else 0))
      (fun _ => (1:ℝ)) c.k = ((foldFloQ c.N (c.terms.map Prod.snd) c.k : ℚ) : ℝ) := by
    rw [htermsRdef, List.foldl_map]
    exact foldl_pair_FloQ_cast_gen c.N c.terms (fun _ => 1) (fun _ => 1)
      (fun m => by norm_num) c.k
  have hFhi_eq : termsR.foldl (fun Fhi t k' =>
      ∑ j ∈ Finset.range c.N, t.2 j * (if j ≤ k' then Fhi (k' - j) else 0))
      (fun _ => (1:ℝ)) c.k = ((foldFhiQ c.N (c.terms.map Prod.snd) c.k : ℚ) : ℝ) := by
    rw [htermsRdef, List.foldl_map]
    exact foldl_pair_FhiQ_cast_gen c.N c.terms (fun _ => 1) (fun _ => 1)
      (fun m => by norm_num) c.k
  rw [hFlo_eq] at hbracket
  rw [hFhi_eq] at hbracket
  obtain ⟨hbLo, hbHi⟩ := hbracket
  have hprobFold : IsProbabilityMeasure (foldSumLaw (c.terms.map Prod.fst)) :=
    foldSumLaw.isProbabilityMeasure (c.terms.map Prod.fst)
      (fun ν hν => let ⟨t, ht, he⟩ := List.mem_map.mp hν; he ▸ hterm_prob t ht)
  have hcompl : ((c.terms.map Prod.fst).foldl sumLaw (Measure.dirac 0)).real
        (Set.Iic ((c.k:ℝ)*(c.h:ℝ)))
      + ((c.terms.map Prod.fst).foldl sumLaw (Measure.dirac 0)).real
        (Set.Ioi ((c.k:ℝ)*(c.h:ℝ))) = 1 := by
    show (foldSumLaw (c.terms.map Prod.fst)).real (Set.Iic ((c.k:ℝ)*(c.h:ℝ)))
      + (foldSumLaw (c.terms.map Prod.fst)).real (Set.Ioi ((c.k:ℝ)*(c.h:ℝ))) = 1
    rw [← measureReal_union' (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Iic
      (measure_ne_top _ _) (measure_ne_top _ _), Set.Iic_union_Ioi]
    simp [Measure.real, measure_univ]
  have hIoiEq : Set.Ioi ((c.k:ℝ)*(c.h:ℝ)) = {ω : ℝ | (c.k:ℝ)*(c.h:ℝ) < ω} := rfl
  rw [hIoiEq] at hcompl
  unfold ConvolutionTailCertificate.pLo ConvolutionTailCertificate.pHi
  unfold foldSumLaw at ⊢
  push_cast
  constructor
  · linarith [hcompl, hbHi]
  · linarith [hcompl, hbLo]

end Certificate

/-! ## Schoolbook correctness fixture

A tiny, exact, hand-checkable regression: two independent "fair coin" terms, each with the
rational cell histogram `p(0) = p(1) = 1/2` on a two-cell grid (`N = 2`, `h = 1`). Hand
computation of the recursion at `k = 1` (target `q = 1`) gives `F_hi = 3/4` (hence
`pLo = 1/4`) and `F_lo = 0` (hence `pHi = 1`); `decide` confirms both `verify` and the exact
rational values, checking only that the certified *arithmetic* (the recursion, not any
particular law) is correct — no soundness claim about a specific probability law is made here.
The paired law field is left as a universally-quantified placeholder `μ : Measure ℝ` (never
inspected by `verify`/`pLo`/`pHi`, which only ever touch the rational `.2` component) rather
than a concrete value such as `Measure.dirac 0`: any *concrete* `Measure ℝ` term is
noncomputable (built via `Classical.choice`) and would block kernel reduction outright, even
though the certificate's checks never actually evaluate it. -/

section SchoolbookFixture

def schoolbookCert (μ : Measure ℝ) : ConvolutionTailCertificate where
  N := 2
  h := 1
  terms := [(μ, fun j => if j = 0 then (1/2 : ℚ) else if j = 1 then (1/2 : ℚ) else 0),
            (μ, fun j => if j = 0 then (1/2 : ℚ) else if j = 1 then (1/2 : ℚ) else 0)]
  k := 1

theorem schoolbookCert_verify (μ : Measure ℝ) : (schoolbookCert μ).verify = true := by
  unfold ConvolutionTailCertificate.verify schoolbookCert
  norm_num
  intro x hx
  interval_cases x <;> norm_num

theorem schoolbookCert_pLo (μ : Measure ℝ) : (schoolbookCert μ).pLo = 1/4 := by
  unfold ConvolutionTailCertificate.pLo schoolbookCert foldFhiQ
  norm_num [Finset.sum_range_succ]

theorem schoolbookCert_pHi (μ : Measure ℝ) : (schoolbookCert μ).pHi = 1 := by
  unfold ConvolutionTailCertificate.pHi schoolbookCert foldFloQ
  norm_num [Finset.sum_range_succ]

end SchoolbookFixture

end SteinGate
