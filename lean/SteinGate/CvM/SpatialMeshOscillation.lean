/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The mesh-oscillation finite reduction and the uniform dyadic nets

`CvM/SpatialTightnessAssembly.lean` closes the spatial tightness assembly *conditional* on one
analytic input, `SpatialMeshOscillation`: off an event of `μ`-probability at most `prob`, every
normalized window-sum increment over a threshold pair at distance at most `δ` is at most `osc`.
That file's own roadmap names the residue: an uncountable threshold-pair supremum has to be
reduced to a finite family before any union bound can touch it, and the nets `Q n` / `PN n`
that the assembly consumes have to be built. This module supplies both reductions.

## The `ω`-dependence is finitely generated

For fixed `ω`, every window indicator average is a finite sum of indicators
`1{X_{a+shift} ≤ z}` (`windowStepSum`). Such a sum is a **step function** of the threshold `z`
whose jumps sit exactly at the observed data values `X_{a+shift}(ω)`; the finite set carrying
every jump in `[0,1]` is `windowThresholdValues` (the data values in `[0,1]`, plus `0`). Hence

* `windowStepSum_eq_of_no_jump` — the step identity: no data value in `(z, z']` forces equality;
* `iSup_eq_sup'_of_step` / `iSup_iSup_abs_sub_eq_sup'_of_step` — a step function's supremum,
  and the supremum of its absolute pairwise increments over `[0,1]` (as a `ciSup` over the
  subtype `Set.Icc 0 1`, the shape the assembly itself uses), are **finite maxima** over the
  threshold values;
* instances for `windowIndicatorMean` and `windowJointIndicatorMean`, including the pair-sup
  form (`…_iSup_iSup_abs_sub_eq_sup'`) that the mesh reduction consumes.

`normalizedWindowSumDiff` is **not** a step function of its thresholds: `linearizedTerm` carries
the population CDF `μ.real {X_a ≤ x}`, which is monotone with arbitrary jumps. What survives is
recorded exactly:

* `normalizedWindowSumDiff_eq_empirical_sub_population` — the exact split into an empirical
  (step) part and a population part;
* `abs_normalizedWindowSumDiff_le_finiteMax_add` — the finite-max reduction **up to** the
  population remainder `2√|s|·Δ`.

## The mesh-oscillation input, two ways

* `spatialMeshOscillation_of_occupancy` — **deterministic route (the finite reduction).** A
  local-occupancy bound on the data values (`≤ m` observations in any window of length `δ`) plus
  a uniform CDF-modulus bound `Δ` at scale `δ` give `SpatialMeshOscillation` with
  `osc = m/√|s| + √|s|·Δ` and `prob = 0`. The empirical part is controlled by *counting* the
  observed values in the `δ`-window (the step part can only move across a data value), the
  population part by the marginal modulus.
* `spatialMeshOscillation_of_finiteNet` — **Chebyshev/Boole route.** A finite pair family `PN`,
  per-pair second-moment bounds, and a covering hypothesis give `SpatialMeshOscillation` with
  `prob` the summed Chebyshev budget `Σ_{i∈PN} (∫ T_i²)/ε²` over the finite family, and `osc` the
  level threshold plus a deterministic remainder; `spatialMeshOscillation_of_finiteNet_budget`
  is the cardinality-bounded instantiation, and `exists_spatialMeshOscillation_tendsto` packages
  the level-`n` schedule with `osc n → 0`, `prob n → 0`.

## The uniform dyadic nets

`dyadicGrid n` (the `2^n + 1` points `k·2^{-n}`), `dyadicProj n` (ceiling rounding, hence
`|x − proj n x| ≤ 2^{-n}` on `[0,1]`), `dyadicPairNet n` (grid pairs at distance at most
`3·2^{-n}`), with `dyadicPairNet_mem` (exactly the assembly's `hPNmem` membership condition) and
the cardinality bound `dyadicPairNet_card_le : #PN n ≤ 7·(2^n + 1)`, hence `≤ 2^{n+4}`
(`dyadicPairNet_card_le_pow`) and `≤ 2^{n+3}` for `n ≥ 3` (`dyadicPairNet_card_le_pow_three`).
This construction does **not** meet the `2^{n+1}` stated in `spatial_tightness_of_budget`'s
`hPNcard`: it carries one partner per grid point for each integer offset `-3,…,3`, i.e. seven,
whereas `2^{n+1}` allows only two. The discrepancy is a constant factor (a different `Q n` might
do better; nothing here rules that out), and it has no rate consequence: `(N V)^{1/3}` still
scales like `2^{n/3}`, so the chaining-budget no-go and every `→ 0` conclusion are unaffected.
Instantiating the assembly with this family means using `N n = 2^{n+4}` (or `2^{n+3}`).

## Roadmap

- ✔ `windowStepSum`, `windowThresholdValues`, the step identity.
- ✔ the finite-max identities (scalar and pair-increment forms) and their window-mean instances.
- ✔ the empirical/population split of `normalizedWindowSumDiff` and its finite-max-plus-remainder
      bound.
- ✔ `SpatialMeshOscillation` from occupancy + CDF modulus (deterministic, `prob = 0`).
- ✔ `SpatialMeshOscillation` from a finite net + per-pair Chebyshev (finite-family Boole bound).
- ✔ `dyadicGrid` / `dyadicProj` / `dyadicPairNet`: membership and cardinality.
- ✗ a *purely* step-theoretic discharge of the Chebyshev route's covering hypothesis: the
      covering family produced by the step structure is `ω`-dependent (it is the data-value set),
      so it cannot be the fixed net `PN`; the deterministic route is the honest substitute.
- ⏳ the final Prokhorov assembly (separate files).
-/
import Mathlib
import SteinGate.CvM.GapAWindowSum
import SteinGate.CvM.SpatialTightnessAssembly

namespace SteinGate

open MeasureTheory Set Finset

variable {Ω : Type*}

/-! ## The threshold step sum

Every window indicator average is the same object with different coefficients: a finite sum of
indicators `1{X_{a+shift} ≤ z}`. For fixed `ω` this is a step function of `z`. -/

/-- **The threshold step sum.** `Σ_{a∈s} c a · 1{X_{a+shift} ≤ z}(ω)` — the shape shared by
`windowIndicatorMean` (`c ≡ 1`, up to the `1/|s|` factor) and, in its first threshold, by
`windowJointIndicatorMean` (`c a = 1{X_{a+t} ≤ y}(ω)`). For fixed `ω` it is a step function of
`z` whose jumps sit at the observed values `X_{a+shift}(ω)`. -/
noncomputable def windowStepSum (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (shift : ℤ × ℤ)
    (c : (ℤ × ℤ) → ℝ) (z : ℝ) (ω : Ω) : ℝ :=
  ∑ a ∈ s, c a * ({ω' | X (a + shift) ω' ≤ z}.indicator (1 : Ω → ℝ) ω)

/-- The step indicator as an `if`. -/
theorem indicator_Iic_apply (X : (ℤ × ℤ) → Ω → ℝ) (a shift : ℤ × ℤ) (z : ℝ) (ω : Ω) :
    ({ω' | X (a + shift) ω' ≤ z}.indicator (1 : Ω → ℝ) ω)
      = if X (a + shift) ω ≤ z then 1 else 0 :=
  rfl

/-- The `if` form of a left-leg indicator at shift `0`. -/
theorem indicator_Iic_zero_apply (X : (ℤ × ℤ) → Ω → ℝ) (a : ℤ × ℤ) (z : ℝ) (ω : Ω) :
    ({ω' | X a ω' ≤ z}.indicator (1 : Ω → ℝ) ω) = if X a ω ≤ z then 1 else 0 := by
  simpa using indicator_Iic_apply X a 0 z ω

/-- **The step identity.** If `z ≤ z'` and no observed value `X_{a+shift}(ω)` lies in `(z, z']`,
the threshold step sum does not move. -/
theorem windowStepSum_eq_of_no_jump {X : (ℤ × ℤ) → Ω → ℝ} {s : Finset (ℤ × ℤ)}
    {shift : ℤ × ℤ} {c : (ℤ × ℤ) → ℝ} {z z' : ℝ} {ω : Ω} (hzz : z ≤ z')
    (h : ∀ a ∈ s, X (a + shift) ω ≤ z ∨ z' < X (a + shift) ω) :
    windowStepSum X s shift c z ω = windowStepSum X s shift c z' ω := by
  unfold windowStepSum
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have hiff : (X (a + shift) ω ≤ z) ↔ (X (a + shift) ω ≤ z') := by
    refine ⟨fun h1 => h1.trans hzz, fun h1 => ?_⟩
    by_contra h2
    have h2' : z < X (a + shift) ω := not_le.mp h2
    rcases h a ha with h3 | h3
    · linarith
    · linarith
  rw [indicator_Iic_apply, indicator_Iic_apply]
  by_cases h1 : X (a + shift) ω ≤ z
  · have h2 : X (a + shift) ω ≤ z' := hiff.mp h1
    simp [h1, h2]
  · have h2 : ¬ X (a + shift) ω ≤ z' := fun hh => h1 (hiff.mpr hh)
    simp [h1, h2]

/-! ## The jump set -/

/-- **The finite jump set of the threshold step sums.** The observed values `X_{a+shift}(ω)` that
lie in `[0,1]`, together with `0`. Every step sum in the threshold is constant between
consecutive elements of this set; in particular its value at any `z ∈ [0,1]` is repeated at the
largest element of the set that is `≤ z`. -/
noncomputable def windowThresholdValues (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (shift : ℤ × ℤ) (ω : Ω) : Finset ℝ :=
  insert 0 ((s.image (fun a => X (a + shift) ω)).filter (fun v => v ∈ Set.Icc (0 : ℝ) 1))

theorem zero_mem_windowThresholdValues (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (shift : ℤ × ℤ) (ω : Ω) : 0 ∈ windowThresholdValues X s shift ω :=
  Finset.mem_insert_self _ _

theorem windowThresholdValues_nonempty (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (shift : ℤ × ℤ) (ω : Ω) : (windowThresholdValues X s shift ω).Nonempty :=
  ⟨0, zero_mem_windowThresholdValues X s shift ω⟩

theorem windowThresholdValues_subset_Icc {X : (ℤ × ℤ) → Ω → ℝ} {s : Finset (ℤ × ℤ)}
    {shift : ℤ × ℤ} {ω : Ω} {v : ℝ} (hv : v ∈ windowThresholdValues X s shift ω) :
    v ∈ Set.Icc (0 : ℝ) 1 := by
  unfold windowThresholdValues at hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact ⟨le_refl 0, zero_le_one⟩
  · exact (Finset.mem_filter.mp hv).2

theorem mem_windowThresholdValues_of_data {X : (ℤ × ℤ) → Ω → ℝ} {s : Finset (ℤ × ℤ)}
    {shift : ℤ × ℤ} {ω : Ω} {a : ℤ × ℤ} (ha : a ∈ s)
    (h0 : 0 ≤ X (a + shift) ω) (h1 : X (a + shift) ω ≤ 1) :
    X (a + shift) ω ∈ windowThresholdValues X s shift ω :=
  Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, rfl⟩, ⟨h0, h1⟩⟩)

/-- **Every threshold in `[0,1]` has a jump-set representative.** For `z ∈ [0,1]` there is `v` in
the jump set with `v ≤ z` at which the threshold step sum takes the same value. This is the
finite reduction that turns a supremum over the continuum into a maximum over data values. -/
theorem exists_windowThresholdValues_eq_of_step {X : (ℤ × ℤ) → Ω → ℝ} {s : Finset (ℤ × ℤ)}
    {shift : ℤ × ℤ} {c : (ℤ × ℤ) → ℝ} {ω : Ω} {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ v ∈ windowThresholdValues X s shift ω, v ≤ z ∧
      windowStepSum X s shift c z ω = windowStepSum X s shift c v ω := by
  classical
  set V := windowThresholdValues X s shift ω with hV
  set T := V.filter (fun v => v ≤ z) with hT
  have hTne : T.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨zero_mem_windowThresholdValues X s shift ω, hz.1⟩⟩
  have hmaxmem : T.max' hTne ∈ T := T.max'_mem hTne
  obtain ⟨hVmem, hmaxle⟩ := Finset.mem_filter.mp hmaxmem
  refine ⟨T.max' hTne, hVmem, hmaxle, ?_⟩
  refine (windowStepSum_eq_of_no_jump (c := c) hmaxle ?_).symm
  intro a ha
  by_contra hcon
  have hcon' : ¬ X (a + shift) ω ≤ T.max' hTne ∧ ¬ z < X (a + shift) ω := not_or.mp hcon
  obtain ⟨h1, h2⟩ := hcon'
  have h1' : T.max' hTne < X (a + shift) ω := not_le.mp h1
  have h2' : X (a + shift) ω ≤ z := not_lt.mp h2
  have h0 : 0 ≤ X (a + shift) ω :=
    (windowThresholdValues_subset_Icc hVmem).1.trans_lt h1' |>.le
  have hmemT : X (a + shift) ω ∈ T :=
    Finset.mem_filter.mpr
      ⟨mem_windowThresholdValues_of_data ha h0 (h2'.trans hz.2), h2'⟩
  exact absurd (Finset.le_max' T _ hmemT) (not_le.mpr h1')

/-! ## Step functions have finite maxima over `[0,1]` -/

/-- **A step function's supremum is a finite maximum.** If every `x ∈ [0,1]` has a
representative `v ∈ V` with `v ≤ x` and `f v = f x`, then the supremum of `f` over `[0,1]` is the
maximum of `f` over the finite set `V`. -/
theorem iSup_eq_sup'_of_step {f : ℝ → ℝ} {V : Finset ℝ} (hV : V.Nonempty)
    (hsub : ∀ v ∈ V, v ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ V, v ≤ x ∧ f x = f v) :
    (⨆ x : Set.Icc (0 : ℝ) 1, f (x : ℝ)) = V.sup' hV f := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_refl 0, zero_le_one⟩⟩
  have hle : ∀ x : Set.Icc (0 : ℝ) 1, f (x : ℝ) ≤ V.sup' hV f := by
    intro x
    obtain ⟨v, hvV, _, hfx⟩ := hstep (x : ℝ) x.2
    rw [hfx]
    exact Finset.le_sup' f hvV
  have hbdd : BddAbove (Set.range (fun x : Set.Icc (0 : ℝ) 1 => f (x : ℝ))) :=
    ⟨V.sup' hV f, by rintro _ ⟨x, rfl⟩; exact hle x⟩
  exact le_antisymm (ciSup_le hle)
    (Finset.sup'_le hV f fun v hv => le_ciSup hbdd ⟨v, hsub v hv⟩)

/-- **The pair-increment supremum of a step function is a finite maximum.** -/
theorem iSup_iSup_abs_sub_eq_sup'_of_step {f : ℝ → ℝ} {V : Finset ℝ} (hV : V.Nonempty)
    (hsub : ∀ v ∈ V, v ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ V, v ≤ x ∧ f x = f v) :
    (⨆ x : Set.Icc (0 : ℝ) 1, ⨆ x' : Set.Icc (0 : ℝ) 1, |f (x : ℝ) - f (x' : ℝ)|)
      = V.sup' hV (fun u => V.sup' hV (fun v => |f u - f v|)) := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_refl 0, zero_le_one⟩⟩
  have hinner : ∀ x : Set.Icc (0 : ℝ) 1, ∀ x' : Set.Icc (0 : ℝ) 1,
      |f (x : ℝ) - f (x' : ℝ)| ≤ V.sup' hV (fun u => V.sup' hV (fun v => |f u - f v|)) := by
    intro x x'
    obtain ⟨u, huV, _, hfu⟩ := hstep (x : ℝ) x.2
    obtain ⟨v, hvV, _, hfv⟩ := hstep (x' : ℝ) x'.2
    rw [hfu, hfv]
    calc |f u - f v| ≤ V.sup' hV (fun v => |f u - f v|) := Finset.le_sup' (fun v => |f u - f v|) hvV
      _ ≤ V.sup' hV (fun u => V.sup' hV (fun v => |f u - f v|)) :=
          Finset.le_sup' (fun u => V.sup' hV (fun v => |f u - f v|)) huV
  have hbddInner : ∀ x : Set.Icc (0 : ℝ) 1,
      BddAbove (Set.range (fun x' : Set.Icc (0 : ℝ) 1 => |f (x : ℝ) - f (x' : ℝ)|)) :=
    fun x => ⟨_, by rintro _ ⟨y, rfl⟩; exact hinner x y⟩
  have hbddOuter : BddAbove (Set.range (fun x : Set.Icc (0 : ℝ) 1 =>
      ⨆ x' : Set.Icc (0 : ℝ) 1, |f (x : ℝ) - f (x' : ℝ)|)) :=
    ⟨_, by rintro _ ⟨x, rfl⟩; exact ciSup_le (hinner x)⟩
  refine le_antisymm (ciSup_le fun x => ciSup_le (hinner x)) ?_
  refine Finset.sup'_le hV _ fun u hu => Finset.sup'_le hV _ fun v hv => ?_
  exact (le_ciSup (hbddInner ⟨u, hsub u hu⟩) ⟨v, hsub v hv⟩).trans
    (le_ciSup hbddOuter ⟨u, hsub u hu⟩)

/-! ## Instances: the window means are step functions of their thresholds -/

/-- **`windowIndicatorMean` as a threshold step sum.** -/
theorem windowIndicatorMean_eq_windowStepSum (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (shift : ℤ × ℤ) (z : ℝ) (ω : Ω) :
    windowIndicatorMean X s shift z ω
      = (s.card : ℝ)⁻¹ * windowStepSum X s shift (fun _ => 1) z ω := by
  unfold windowIndicatorMean windowStepSum
  congr 1
  exact Finset.sum_congr rfl (fun a _ => by ring)

/-- **`windowJointIndicatorMean` as a threshold step sum** in its first threshold, with the
`y`-indicator as the coefficient vector. -/
theorem windowJointIndicatorMean_eq_windowStepSum (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (t : ℤ × ℤ) (x y : ℝ) (ω : Ω) :
    windowJointIndicatorMean X s t x y ω
      = (s.card : ℝ)⁻¹
        * windowStepSum X s 0
            (fun a => {ω' | X (a + t) ω' ≤ y}.indicator (1 : Ω → ℝ) ω) x ω := by
  unfold windowJointIndicatorMean windowStepSum
  congr 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [add_zero]
  ring

/-- **The window marginal average is constant between consecutive data values.** -/
theorem windowIndicatorMean_eq_of_no_jump (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (shift : ℤ × ℤ) {z z' : ℝ} (ω : Ω) (hzz : z ≤ z')
    (h : ∀ a ∈ s, X (a + shift) ω ≤ z ∨ z' < X (a + shift) ω) :
    windowIndicatorMean X s shift z ω = windowIndicatorMean X s shift z' ω := by
  rw [windowIndicatorMean_eq_windowStepSum, windowIndicatorMean_eq_windowStepSum,
    windowStepSum_eq_of_no_jump hzz h]

/-- **The window joint average is constant between consecutive data values** in its first
threshold (uniformly in the second). -/
theorem windowJointIndicatorMean_eq_of_no_jump (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (t : ℤ × ℤ) (y : ℝ) {z z' : ℝ} (ω : Ω) (hzz : z ≤ z')
    (h : ∀ a ∈ s, X a ω ≤ z ∨ z' < X a ω) :
    windowJointIndicatorMean X s t z y ω = windowJointIndicatorMean X s t z' y ω := by
  rw [windowJointIndicatorMean_eq_windowStepSum, windowJointIndicatorMean_eq_windowStepSum,
    windowStepSum_eq_of_no_jump (shift := 0) hzz]
  simpa using h

/-- **The finite-maximum identity for the window marginal average.** -/
theorem windowIndicatorMean_iSup_eq_sup' (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (shift : ℤ × ℤ) (ω : Ω) :
    (⨆ z : Set.Icc (0 : ℝ) 1, windowIndicatorMean X s shift (z : ℝ) ω)
      = (windowThresholdValues X s shift ω).sup' (windowThresholdValues_nonempty X s shift ω)
          (fun v => windowIndicatorMean X s shift v ω) := by
  refine iSup_eq_sup'_of_step (f := fun z => windowIndicatorMean X s shift z ω)
    (windowThresholdValues_nonempty X s shift ω)
    (fun v hv => windowThresholdValues_subset_Icc hv) (fun z hz => ?_)
  obtain ⟨v, hvV, hvz, heq⟩ :=
    exists_windowThresholdValues_eq_of_step (c := fun _ => 1) (X := X) (s := s)
      (shift := shift) (ω := ω) hz
  refine ⟨v, hvV, hvz, ?_⟩
  calc windowIndicatorMean X s shift z ω
      = (s.card : ℝ)⁻¹ * windowStepSum X s shift (fun _ => 1) z ω :=
        windowIndicatorMean_eq_windowStepSum X s shift z ω
    _ = (s.card : ℝ)⁻¹ * windowStepSum X s shift (fun _ => 1) v ω := by rw [heq]
    _ = windowIndicatorMean X s shift v ω :=
        (windowIndicatorMean_eq_windowStepSum X s shift v ω).symm

/-- **The finite-maximum identity for the pair increments of the window marginal average.** -/
theorem windowIndicatorMean_iSup_iSup_abs_sub_eq_sup' (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (shift : ℤ × ℤ) (ω : Ω) :
    (⨆ z : Set.Icc (0 : ℝ) 1, ⨆ z' : Set.Icc (0 : ℝ) 1,
        |windowIndicatorMean X s shift (z : ℝ) ω
          - windowIndicatorMean X s shift (z' : ℝ) ω|)
      = (windowThresholdValues X s shift ω).sup' (windowThresholdValues_nonempty X s shift ω)
          (fun u => (windowThresholdValues X s shift ω).sup'
            (windowThresholdValues_nonempty X s shift ω)
            (fun v => |windowIndicatorMean X s shift u ω
              - windowIndicatorMean X s shift v ω|)) := by
  refine iSup_iSup_abs_sub_eq_sup'_of_step (f := fun z => windowIndicatorMean X s shift z ω)
    (windowThresholdValues_nonempty X s shift ω)
    (fun v hv => windowThresholdValues_subset_Icc hv) (fun z hz => ?_)
  obtain ⟨v, hvV, hvz, heq⟩ :=
    exists_windowThresholdValues_eq_of_step (c := fun _ => 1) (X := X) (s := s)
      (shift := shift) (ω := ω) hz
  refine ⟨v, hvV, hvz, ?_⟩
  calc windowIndicatorMean X s shift z ω
      = (s.card : ℝ)⁻¹ * windowStepSum X s shift (fun _ => 1) z ω :=
        windowIndicatorMean_eq_windowStepSum X s shift z ω
    _ = (s.card : ℝ)⁻¹ * windowStepSum X s shift (fun _ => 1) v ω := by rw [heq]
    _ = windowIndicatorMean X s shift v ω :=
        (windowIndicatorMean_eq_windowStepSum X s shift v ω).symm

/-- **The finite-maximum identity for the window joint average** in its first threshold. -/
theorem windowJointIndicatorMean_iSup_eq_sup' (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ))
    (t : ℤ × ℤ) (y : ℝ) (ω : Ω) :
    (⨆ x : Set.Icc (0 : ℝ) 1, windowJointIndicatorMean X s t (x : ℝ) y ω)
      = (windowThresholdValues X s 0 ω).sup' (windowThresholdValues_nonempty X s 0 ω)
          (fun v => windowJointIndicatorMean X s t v y ω) := by
  refine iSup_eq_sup'_of_step (f := fun z => windowJointIndicatorMean X s t z y ω)
    (windowThresholdValues_nonempty X s 0 ω)
    (fun v hv => windowThresholdValues_subset_Icc hv) (fun z hz => ?_)
  obtain ⟨v, hvV, hvz, heq⟩ :=
    exists_windowThresholdValues_eq_of_step (c := fun a =>
      {ω' | X (a + t) ω' ≤ y}.indicator (1 : Ω → ℝ) ω) (shift := 0) hz
  refine ⟨v, hvV, hvz, ?_⟩
  calc windowJointIndicatorMean X s t z y ω
      = (s.card : ℝ)⁻¹ * windowStepSum X s 0 (fun a =>
          {ω' | X (a + t) ω' ≤ y}.indicator (1 : Ω → ℝ) ω) z ω :=
        windowJointIndicatorMean_eq_windowStepSum X s t z y ω
    _ = (s.card : ℝ)⁻¹ * windowStepSum X s 0 (fun a =>
          {ω' | X (a + t) ω' ≤ y}.indicator (1 : Ω → ℝ) ω) v ω := by rw [heq]
    _ = windowJointIndicatorMean X s t v y ω :=
        (windowJointIndicatorMean_eq_windowStepSum X s t v y ω).symm

/-- **The finite-maximum identity for the pair increments of the window joint average.** -/
theorem windowJointIndicatorMean_iSup_iSup_abs_sub_eq_sup' (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (y : ℝ) (ω : Ω) :
    (⨆ x : Set.Icc (0 : ℝ) 1, ⨆ x' : Set.Icc (0 : ℝ) 1,
        |windowJointIndicatorMean X s t (x : ℝ) y ω
          - windowJointIndicatorMean X s t (x' : ℝ) y ω|)
      = (windowThresholdValues X s 0 ω).sup' (windowThresholdValues_nonempty X s 0 ω)
          (fun u => (windowThresholdValues X s 0 ω).sup'
            (windowThresholdValues_nonempty X s 0 ω)
            (fun v => |windowJointIndicatorMean X s t u y ω
              - windowJointIndicatorMean X s t v y ω|)) := by
  refine iSup_iSup_abs_sub_eq_sup'_of_step (f := fun z => windowJointIndicatorMean X s t z y ω)
    (windowThresholdValues_nonempty X s 0 ω)
    (fun v hv => windowThresholdValues_subset_Icc hv) (fun z hz => ?_)
  obtain ⟨v, hvV, hvz, heq⟩ :=
    exists_windowThresholdValues_eq_of_step (c := fun a =>
      {ω' | X (a + t) ω' ≤ y}.indicator (1 : Ω → ℝ) ω) (shift := 0) hz
  refine ⟨v, hvV, hvz, ?_⟩
  calc windowJointIndicatorMean X s t z y ω
      = (s.card : ℝ)⁻¹ * windowStepSum X s 0 (fun a =>
          {ω' | X (a + t) ω' ≤ y}.indicator (1 : Ω → ℝ) ω) z ω :=
        windowJointIndicatorMean_eq_windowStepSum X s t z y ω
    _ = (s.card : ℝ)⁻¹ * windowStepSum X s 0 (fun a =>
          {ω' | X (a + t) ω' ≤ y}.indicator (1 : Ω → ℝ) ω) v ω := by rw [heq]
    _ = windowJointIndicatorMean X s t v y ω :=
        (windowJointIndicatorMean_eq_windowStepSum X s t v y ω).symm

section Measure

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-! ## The empirical/population split of the normalized window increment

`normalizedWindowSumDiff` is not a step function of its thresholds, because `linearizedTerm`
carries the population marginal `μ.real {X_a ≤ x}`. The `ω`-dependence is still finitely
generated: the only `ω`-dependent factor of each summand is the centred right-leg
coefficient `windowRightCoef`.

**Why the finite-maximum identity cannot be stated for `T_s` itself.** On an interval between
consecutive data values, `x ↦ (1{X_a ≤ x} − μ{X_a ≤ x})` equals `−μ{X_a ≤ x}`, an arbitrary
monotone function rather than a constant; and because `1{X_a ≤ x}` jumps *up* at `X_a` while
`x ↦ μ{X_a ≤ x}` is right-continuous, the value just below a data value is a genuine one-sided
limit. Concretely, for a single site with atomless marginal the supremum of `|T_s(x,x',y)|` over
`[0,1]²` is approached as `x' ↑ X_a(ω)` and is *not* attained at a data value. Hence the sharp
statement available is `abs_normalizedWindowSumDiff_le_finiteMax_add`: the finite maximum over the
jump set, plus the population oscillation `2√|s|·Δ` — and that population term is not removable
by step-function reasoning. -/

/-- **The centred right-leg coefficient.** `c_a(ω) = 1{X_{a+t} ≤ y}(ω) − μ{X_{a+t} ≤ y}`, the
`ω`-dependent factor multiplying the left-leg increment in `linearizedTerm`. -/
noncomputable def windowRightCoef (X : (ℤ × ℤ) → Ω → ℝ) (t : ℤ × ℤ) (y : ℝ) (ω : Ω)
    (a : ℤ × ℤ) : ℝ :=
  ({ω' | X (a + t) ω' ≤ y}.indicator (1 : Ω → ℝ) ω) - μ.real {ω' | X (a + t) ω' ≤ y}

/-- **The centred right-leg coefficient is bounded by `1`.** -/
theorem abs_windowRightCoef_le_one [IsProbabilityMeasure μ] (X : (ℤ × ℤ) → Ω → ℝ)
    (t : ℤ × ℤ) (y : ℝ) (ω : Ω) (a : ℤ × ℤ) :
    |windowRightCoef (μ := μ) X t y ω a| ≤ 1 := by
  unfold windowRightCoef
  have h1 : μ.real {ω' | X (a + t) ω' ≤ y} ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [indicator_Iic_apply]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [h1.1, h1.2]

/-- **The per-site split.** The threshold increment of `linearizedTerm` is the centred right-leg
coefficient times the left-leg indicator increment, minus the same increment against the
population marginal. -/
theorem linearizedTerm_sub_eq (X : (ℤ × ℤ) → Ω → ℝ) (a t : ℤ × ℤ) (x x' y : ℝ) (ω : Ω) :
    linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω
      = windowRightCoef (μ := μ) X t y ω a
          * (({ω' | X a ω' ≤ x}.indicator (1 : Ω → ℝ) ω
              - {ω' | X a ω' ≤ x'}.indicator (1 : Ω → ℝ) ω)
            - (μ.real {ω' | X a ω' ≤ x} - μ.real {ω' | X a ω' ≤ x'})) := by
  unfold linearizedTerm windowRightCoef
  ring

/-- **The exact empirical/population split of the normalized window increment.**
`T_s(x,x',y) = |s|^{-1/2}·(empirical step part − population part)`, where the empirical part is a
`windowStepSum` (a step function of the thresholds) and the population part is the sum of marginal
CDF increments against the centred right-leg coefficients. -/
theorem normalizedWindowSumDiff_eq_empirical_sub_population
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (x x' y : ℝ) (ω : Ω) :
    normalizedWindowSumDiff μ X s t x x' y ω
      = (Real.sqrt (s.card : ℝ))⁻¹ *
        ((windowStepSum X s 0 (fun a => windowRightCoef (μ := μ) X t y ω a) x ω
            - windowStepSum X s 0 (fun a => windowRightCoef (μ := μ) X t y ω a) x' ω)
          - ∑ a ∈ s, windowRightCoef (μ := μ) X t y ω a
              * (μ.real {ω' | X a ω' ≤ x} - μ.real {ω' | X a ω' ≤ x'})) := by
  unfold normalizedWindowSumDiff windowStepSum
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [linearizedTerm_sub_eq]
  ring_nf

/-- **The population remainder is bounded by the marginal CDF increments.** -/
theorem abs_populationPart_le {X : (ℤ × ℤ) → Ω → ℝ} {s : Finset (ℤ × ℤ)} {t : ℤ × ℤ}
    {y : ℝ} {ω : Ω} {x x' Δ : ℝ}
    (hcoef : ∀ a ∈ s, |windowRightCoef (μ := μ) X t y ω a| ≤ 1)
    (hcell : ∀ a ∈ s, |μ.real {ω' | X a ω' ≤ x} - μ.real {ω' | X a ω' ≤ x'}| ≤ Δ) :
    |∑ a ∈ s, windowRightCoef (μ := μ) X t y ω a
        * (μ.real {ω' | X a ω' ≤ x} - μ.real {ω' | X a ω' ≤ x'})| ≤ s.card * Δ := by
  calc |∑ a ∈ s, windowRightCoef (μ := μ) X t y ω a
        * (μ.real {ω' | X a ω' ≤ x} - μ.real {ω' | X a ω' ≤ x'})|
      ≤ ∑ a ∈ s, |windowRightCoef (μ := μ) X t y ω a
          * (μ.real {ω' | X a ω' ≤ x} - μ.real {ω' | X a ω' ≤ x'})| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ s, Δ := by
        refine Finset.sum_le_sum (fun a ha => ?_)
        rw [abs_mul]
        calc |windowRightCoef (μ := μ) X t y ω a|
              * |μ.real {ω' | X a ω' ≤ x} - μ.real {ω' | X a ω' ≤ x'}| ≤ 1 * Δ :=
              mul_le_mul (hcoef a ha) (hcell a ha) (abs_nonneg _) zero_le_one
          _ = Δ := one_mul Δ
    _ = s.card * Δ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **The finite-max reduction of the normalized window increment.** Every threshold pair in
`[0,1]²` is dominated, **up to the population remainder** `2√|s|·Δ`, by its value at a pair
`(u,v)` of threshold values drawn from the finite jump set. The population remainder is exactly
what the step structure cannot remove. -/
theorem abs_normalizedWindowSumDiff_le_finiteMax_add [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty) (t : ℤ × ℤ) (y : ℝ)
    (ω : Ω) {Δ : ℝ}
    (hcdf : ∀ a ∈ s, ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ z' ∈ Set.Icc (0 : ℝ) 1,
      |μ.real {ω' | X a ω' ≤ z} - μ.real {ω' | X a ω' ≤ z'}| ≤ Δ)
    {x x' : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx' : x' ∈ Set.Icc (0 : ℝ) 1) :
    |normalizedWindowSumDiff μ X s t x x' y ω|
      ≤ (windowThresholdValues X s 0 ω).sup' (windowThresholdValues_nonempty X s 0 ω)
          (fun u => (windowThresholdValues X s 0 ω).sup'
            (windowThresholdValues_nonempty X s 0 ω)
            (fun v => |normalizedWindowSumDiff μ X s t u v y ω|))
        + 2 * Real.sqrt (s.card : ℝ) * Δ := by
  classical
  have hsqrt_pos : 0 < Real.sqrt (s.card : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Finset.card_pos.mpr hs)
  have hcard_eq : (Real.sqrt (s.card : ℝ))⁻¹ * (s.card : ℝ) = Real.sqrt (s.card : ℝ) := by
    have hsq : Real.sqrt (s.card : ℝ) * Real.sqrt (s.card : ℝ) = (s.card : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    calc (Real.sqrt (s.card : ℝ))⁻¹ * (s.card : ℝ)
        = (Real.sqrt (s.card : ℝ))⁻¹
            * (Real.sqrt (s.card : ℝ) * Real.sqrt (s.card : ℝ)) := by rw [hsq]
      _ = ((Real.sqrt (s.card : ℝ))⁻¹ * Real.sqrt (s.card : ℝ))
            * Real.sqrt (s.card : ℝ) := by ring
      _ = Real.sqrt (s.card : ℝ) := by rw [inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  have hc0 : (0 : ℝ) ≤ (Real.sqrt (s.card : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  set V := windowThresholdValues X s 0 ω with hV
  have hVne : V.Nonempty := windowThresholdValues_nonempty X s 0 ω
  set c : (ℤ × ℤ) → ℝ := fun a => windowRightCoef (μ := μ) X t y ω a with hc
  obtain ⟨u, huV, _, hux⟩ :=
    exists_windowThresholdValues_eq_of_step (c := c) (shift := 0) (X := X) (s := s) (ω := ω) hx
  obtain ⟨v, hvV, _, hvx⟩ :=
    exists_windowThresholdValues_eq_of_step (c := c) (shift := 0) (X := X) (s := s) (ω := ω) hx'
  have hemp : windowStepSum X s 0 c x ω - windowStepSum X s 0 c x' ω
      = windowStepSum X s 0 c u ω - windowStepSum X s 0 c v ω := by rw [hux, hvx]
  have hcoef : ∀ a ∈ s, |c a| ≤ 1 := fun a _ => abs_windowRightCoef_le_one X t y ω a
  have hPx : |∑ a ∈ s, c a * (μ.real {ω' | X a ω' ≤ x} - μ.real {ω' | X a ω' ≤ x'})|
      ≤ s.card * Δ :=
    abs_populationPart_le hcoef (fun a ha => hcdf a ha x hx x' hx')
  have hPuv : |∑ a ∈ s, c a * (μ.real {ω' | X a ω' ≤ u} - μ.real {ω' | X a ω' ≤ v})|
      ≤ s.card * Δ :=
    abs_populationPart_le hcoef
      (fun a ha => hcdf a ha u ((windowThresholdValues_subset_Icc huV))
        v (windowThresholdValues_subset_Icc hvV))
  have hdiff : |normalizedWindowSumDiff μ X s t x x' y ω
      - normalizedWindowSumDiff μ X s t u v y ω| ≤ 2 * Real.sqrt (s.card : ℝ) * Δ := by
    rw [normalizedWindowSumDiff_eq_empirical_sub_population,
      normalizedWindowSumDiff_eq_empirical_sub_population, hemp]
    set E := windowStepSum X s 0 c u ω - windowStepSum X s 0 c v ω with hE
    set Px := ∑ a ∈ s, c a * (μ.real {ω' | X a ω' ≤ x} - μ.real {ω' | X a ω' ≤ x'}) with hPxdef
    set Puv := ∑ a ∈ s, c a * (μ.real {ω' | X a ω' ≤ u} - μ.real {ω' | X a ω' ≤ v}) with hPuvdef
    have hPx' : |Px| ≤ s.card * Δ := hPx
    have hPuv' : |Puv| ≤ s.card * Δ := hPuv
    have hkey : (Real.sqrt (s.card : ℝ))⁻¹ * (E - Px) - (Real.sqrt (s.card : ℝ))⁻¹ * (E - Puv)
        = (Real.sqrt (s.card : ℝ))⁻¹ * (Puv - Px) := by ring
    rw [hkey, abs_mul, abs_of_nonneg hc0]
    have htri : |Puv - Px| ≤ s.card * Δ + s.card * Δ := by
      have hstep : |Puv - Px| ≤ |Puv| + |Px| := by
        simpa [sub_eq_add_neg] using abs_add_le Puv (-Px)
      exact hstep.trans (add_le_add hPuv' hPx')
    calc (Real.sqrt (s.card : ℝ))⁻¹ * |Puv - Px|
        ≤ (Real.sqrt (s.card : ℝ))⁻¹ * (s.card * Δ + s.card * Δ) :=
          mul_le_mul_of_nonneg_left htri hc0
      _ = 2 * Real.sqrt (s.card : ℝ) * Δ := by
          rw [show (s.card : ℝ) * Δ + (s.card : ℝ) * Δ = 2 * (s.card : ℝ) * Δ by ring]
          rw [show (Real.sqrt (s.card : ℝ))⁻¹ * (2 * (s.card : ℝ) * Δ)
              = 2 * ((Real.sqrt (s.card : ℝ))⁻¹ * (s.card : ℝ)) * Δ by ring]
          rw [hcard_eq]
  have hmax : |normalizedWindowSumDiff μ X s t u v y ω|
      ≤ V.sup' hVne (fun u => V.sup' hVne (fun v => |normalizedWindowSumDiff μ X s t u v y ω|)) :=
    calc |normalizedWindowSumDiff μ X s t u v y ω|
        ≤ V.sup' hVne (fun v => |normalizedWindowSumDiff μ X s t u v y ω|) :=
          Finset.le_sup' (fun v => |normalizedWindowSumDiff μ X s t u v y ω|) hvV
      _ ≤ V.sup' hVne (fun u => V.sup' hVne (fun v => |normalizedWindowSumDiff μ X s t u v y ω|)) :=
          Finset.le_sup' (fun u => V.sup' hVne (fun v => |normalizedWindowSumDiff μ X s t u v y ω|)) huV
  have htri : |normalizedWindowSumDiff μ X s t x x' y ω|
      ≤ |normalizedWindowSumDiff μ X s t u v y ω|
        + |normalizedWindowSumDiff μ X s t x x' y ω - normalizedWindowSumDiff μ X s t u v y ω| := by
    have := abs_add_le (normalizedWindowSumDiff μ X s t u v y ω)
      (normalizedWindowSumDiff μ X s t x x' y ω - normalizedWindowSumDiff μ X s t u v y ω)
    rw [add_sub_cancel] at this
    simpa [add_comm] using this
  linarith

/-! ## The deterministic mesh reduction: step part by occupancy, population part by modulus -/

/-- **The empirical part only moves across observed values.** For `x ≤ x' ≤ x + δ`, the
`δ`-window increment of the threshold step sum is bounded by the number of observed values in
`(x, x + δ]` — the step part can only change when a data value is crossed. -/
theorem abs_stepPart_le_of_occupancy [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (y : ℝ) (ω : Ω)
    {δ : ℝ} (hδ : 0 ≤ δ) {x x' : ℝ} (hxx' : x ≤ x') (hclose : x' ≤ x + δ) :
    |∑ a ∈ s, windowRightCoef (μ := μ) X t y ω a
        * ({ω' | X a ω' ≤ x}.indicator (1 : Ω → ℝ) ω
          - {ω' | X a ω' ≤ x'}.indicator (1 : Ω → ℝ) ω)|
      ≤ ((s.filter (fun a => X a ω ∈ Set.Ioc x (x + δ))).card : ℝ) := by
  classical
  set D := s.filter (fun a => X a ω ∈ Set.Ioc x (x + δ)) with hD
  have hDsub : D ⊆ s := Finset.filter_subset _ _
  have hzero : ∀ a ∈ s, a ∉ D →
      windowRightCoef (μ := μ) X t y ω a
        * ({ω' | X a ω' ≤ x}.indicator (1 : Ω → ℝ) ω
          - {ω' | X a ω' ≤ x'}.indicator (1 : Ω → ℝ) ω) = 0 := by
    intro a ha haD
    have hnot : X a ω ≤ x ∨ x + δ < X a ω := by
      by_contra hcon
      have hcon' : ¬ (X a ω ≤ x) ∧ ¬ (x + δ < X a ω) := not_or.mp hcon
      exact haD (Finset.mem_filter.mpr ⟨ha, ⟨not_le.mp hcon'.1, not_lt.mp hcon'.2⟩⟩)
    have hI : ({ω' | X a ω' ≤ x}.indicator (1 : Ω → ℝ) ω
        - {ω' | X a ω' ≤ x'}.indicator (1 : Ω → ℝ) ω) = 0 := by
      rw [indicator_Iic_zero_apply, indicator_Iic_zero_apply]
      rcases hnot with h | h
      · have h2 : X a ω ≤ x' := h.trans hxx'
        simp [h, h2]
      · have h1 : ¬ X a ω ≤ x := by linarith
        have h2 : ¬ X a ω ≤ x' := by linarith
        simp [h1, h2]
    rw [hI, mul_zero]
  rw [← Finset.sum_subset hDsub hzero]
  calc |∑ a ∈ D, windowRightCoef (μ := μ) X t y ω a
        * ({ω' | X a ω' ≤ x}.indicator (1 : Ω → ℝ) ω
          - {ω' | X a ω' ≤ x'}.indicator (1 : Ω → ℝ) ω)|
      ≤ ∑ a ∈ D, |windowRightCoef (μ := μ) X t y ω a
          * ({ω' | X a ω' ≤ x}.indicator (1 : Ω → ℝ) ω
            - {ω' | X a ω' ≤ x'}.indicator (1 : Ω → ℝ) ω)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ D, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun a _ => ?_)
        rw [abs_mul]
        have hI : |({ω' | X a ω' ≤ x}.indicator (1 : Ω → ℝ) ω
            - {ω' | X a ω' ≤ x'}.indicator (1 : Ω → ℝ) ω)| ≤ 1 := by
          rw [indicator_Iic_zero_apply, indicator_Iic_zero_apply]
          split_ifs <;> norm_num
        calc |windowRightCoef (μ := μ) X t y ω a|
              * |({ω' | X a ω' ≤ x}.indicator (1 : Ω → ℝ) ω
                - {ω' | X a ω' ≤ x'}.indicator (1 : Ω → ℝ) ω)| ≤ 1 * 1 :=
              mul_le_mul (abs_windowRightCoef_le_one X t y ω a) hI (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = (D.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **The mesh-`δ` oscillation bound, deterministically.** If at most `m` observed values lie in
any window of length `δ` and the marginal CDF moves by at most `Δ` over distances `≤ δ`, then
every `δ`-separated threshold pair carries a normalized window increment of size at most
`m/√|s| + √|s|·Δ`. -/
theorem abs_normalizedWindowSumDiff_le_of_occupancy [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty) (t : ℤ × ℤ) (y : ℝ)
    (ω : Ω) {δ Δ : ℝ} (hδ : 0 ≤ δ) {m : ℕ}
    (hocc : ∀ z : ℝ, (s.filter (fun a => X a ω ∈ Set.Ioc z (z + δ))).card ≤ m)
    (hcdf : ∀ a ∈ s, ∀ z z' : ℝ, |z - z'| ≤ δ →
      |μ.real {ω' | X a ω' ≤ z} - μ.real {ω' | X a ω' ≤ z'}| ≤ Δ)
    {x x' : ℝ} (hclose : |x - x'| ≤ δ) :
    |normalizedWindowSumDiff μ X s t x x' y ω|
      ≤ (m : ℝ) / Real.sqrt (s.card : ℝ) + Real.sqrt (s.card : ℝ) * Δ := by
  classical
  have hsqrt_pos : 0 < Real.sqrt (s.card : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Finset.card_pos.mpr hs)
  have hcard_eq : (Real.sqrt (s.card : ℝ))⁻¹ * (s.card : ℝ) = Real.sqrt (s.card : ℝ) := by
    have hsq : Real.sqrt (s.card : ℝ) * Real.sqrt (s.card : ℝ) = (s.card : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    calc (Real.sqrt (s.card : ℝ))⁻¹ * (s.card : ℝ)
        = (Real.sqrt (s.card : ℝ))⁻¹
            * (Real.sqrt (s.card : ℝ) * Real.sqrt (s.card : ℝ)) := by rw [hsq]
      _ = ((Real.sqrt (s.card : ℝ))⁻¹ * Real.sqrt (s.card : ℝ))
            * Real.sqrt (s.card : ℝ) := by ring
      _ = Real.sqrt (s.card : ℝ) := by rw [inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  have hc0 : (0 : ℝ) ≤ (Real.sqrt (s.card : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  set c : (ℤ × ℤ) → ℝ := fun a => windowRightCoef (μ := μ) X t y ω a with hc
  have hmain : ∀ {z z' : ℝ}, z ≤ z' → z' ≤ z + δ →
      |normalizedWindowSumDiff μ X s t z z' y ω|
        ≤ (m : ℝ) / Real.sqrt (s.card : ℝ) + Real.sqrt (s.card : ℝ) * Δ := by
    intro z z' hzz hzz'
    have hE := abs_stepPart_le_of_occupancy (μ := μ) X s t y ω hδ hzz hzz'
    have hP : |∑ a ∈ s, c a * (μ.real {ω' | X a ω' ≤ z} - μ.real {ω' | X a ω' ≤ z'})|
        ≤ s.card * Δ :=
      abs_populationPart_le (fun a _ => abs_windowRightCoef_le_one (μ := μ) X t y ω a)
        (fun a ha => hcdf a ha z z' (by rw [abs_of_nonpos (by linarith)]; linarith))
    rw [normalizedWindowSumDiff_eq_empirical_sub_population]
    have hsplit : (Real.sqrt (s.card : ℝ))⁻¹
        * ((windowStepSum X s 0 c z ω - windowStepSum X s 0 c z' ω)
          - ∑ a ∈ s, c a * (μ.real {ω' | X a ω' ≤ z} - μ.real {ω' | X a ω' ≤ z'}))
        = (Real.sqrt (s.card : ℝ))⁻¹ *
          ((∑ a ∈ s, c a * ({ω' | X a ω' ≤ z}.indicator (1 : Ω → ℝ) ω
              - {ω' | X a ω' ≤ z'}.indicator (1 : Ω → ℝ) ω))
            - ∑ a ∈ s, c a * (μ.real {ω' | X a ω' ≤ z} - μ.real {ω' | X a ω' ≤ z'})) := by
      have h1 : windowStepSum X s 0 c z ω - windowStepSum X s 0 c z' ω
          = ∑ a ∈ s, c a * ({ω' | X a ω' ≤ z}.indicator (1 : Ω → ℝ) ω
              - {ω' | X a ω' ≤ z'}.indicator (1 : Ω → ℝ) ω) := by
        unfold windowStepSum
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun a _ => by ring_nf)
      rw [h1]
    rw [hsplit, abs_mul, abs_of_nonneg hc0]
    have htri : |(∑ a ∈ s, c a * ({ω' | X a ω' ≤ z}.indicator (1 : Ω → ℝ) ω
          - {ω' | X a ω' ≤ z'}.indicator (1 : Ω → ℝ) ω))
        - ∑ a ∈ s, c a * (μ.real {ω' | X a ω' ≤ z} - μ.real {ω' | X a ω' ≤ z'})|
        ≤ (m : ℝ) + s.card * Δ := by
      have hE' : |∑ a ∈ s, c a * ({ω' | X a ω' ≤ z}.indicator (1 : Ω → ℝ) ω
          - {ω' | X a ω' ≤ z'}.indicator (1 : Ω → ℝ) ω)| ≤ (m : ℝ) :=
        hE.trans (by exact_mod_cast hocc z)
      have hstep : |(∑ a ∈ s, c a * ({ω' | X a ω' ≤ z}.indicator (1 : Ω → ℝ) ω
            - {ω' | X a ω' ≤ z'}.indicator (1 : Ω → ℝ) ω))
          - ∑ a ∈ s, c a * (μ.real {ω' | X a ω' ≤ z} - μ.real {ω' | X a ω' ≤ z'})|
          ≤ |∑ a ∈ s, c a * ({ω' | X a ω' ≤ z}.indicator (1 : Ω → ℝ) ω
              - {ω' | X a ω' ≤ z'}.indicator (1 : Ω → ℝ) ω)|
            + |∑ a ∈ s, c a * (μ.real {ω' | X a ω' ≤ z} - μ.real {ω' | X a ω' ≤ z'})| := by
        simpa [sub_eq_add_neg] using abs_add_le
          (∑ a ∈ s, c a * ({ω' | X a ω' ≤ z}.indicator (1 : Ω → ℝ) ω
            - {ω' | X a ω' ≤ z'}.indicator (1 : Ω → ℝ) ω))
          (-∑ a ∈ s, c a * (μ.real {ω' | X a ω' ≤ z} - μ.real {ω' | X a ω' ≤ z'}))
      exact hstep.trans (add_le_add hE' hP)
    calc (Real.sqrt (s.card : ℝ))⁻¹
          * |(∑ a ∈ s, c a * ({ω' | X a ω' ≤ z}.indicator (1 : Ω → ℝ) ω
              - {ω' | X a ω' ≤ z'}.indicator (1 : Ω → ℝ) ω))
            - ∑ a ∈ s, c a * (μ.real {ω' | X a ω' ≤ z} - μ.real {ω' | X a ω' ≤ z'})|
        ≤ (Real.sqrt (s.card : ℝ))⁻¹ * ((m : ℝ) + s.card * Δ) :=
          mul_le_mul_of_nonneg_left htri hc0
      _ = (m : ℝ) / Real.sqrt (s.card : ℝ) + Real.sqrt (s.card : ℝ) * Δ := by
          have h1 : (Real.sqrt (s.card : ℝ))⁻¹ * ((m : ℝ) + (s.card : ℝ) * Δ)
              = (Real.sqrt (s.card : ℝ))⁻¹ * (m : ℝ) + Real.sqrt (s.card : ℝ) * Δ := by
            rw [mul_add, ← mul_assoc, hcard_eq]
          rw [h1, div_eq_inv_mul]
  rcases le_total x x' with hle | hle
  · have h1 : |x' - x| ≤ δ := by rw [abs_sub_comm]; exact hclose
    have h2 : x' - x ≤ δ := (abs_le.mp h1).2
    exact hmain hle (by linarith)
  · have h2 : x - x' ≤ δ := (abs_le.mp hclose).2
    rw [normalizedWindowSumDiff_anti]
    simpa using hmain hle (by linarith)

/-- **The mesh-oscillation input from a local-occupancy bound and a CDF modulus.** This is the
deterministic finite reduction: off the (null) event that more than `m` observations fall in some
`δ`-window, every `δ`-separated threshold pair carries an increment of size at most
`m/√|s| + √|s|·Δ`. -/
theorem spatialMeshOscillation_of_occupancy [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty) (t : ℤ × ℤ) (y : ℝ)
    {δ Δ : ℝ} (hδ : 0 ≤ δ) {m : ℕ}
    (hocc : ∀ᵐ ω ∂μ, ∀ z : ℝ, (s.filter (fun a => X a ω ∈ Set.Ioc z (z + δ))).card ≤ m)
    (hcdf : ∀ a ∈ s, ∀ z z' : ℝ, |z - z'| ≤ δ →
      |μ.real {ω' | X a ω' ≤ z} - μ.real {ω' | X a ω' ≤ z'}| ≤ Δ) :
    SpatialMeshOscillation (μ := μ) X s t y δ
      ((m : ℝ) / Real.sqrt (s.card : ℝ) + Real.sqrt (s.card : ℝ) * Δ) 0 := by
  classical
  refine ⟨{ω | ¬ ∀ z : ℝ, (s.filter (fun a => X a ω ∈ Set.Ioc z (z + δ))).card ≤ m}, ?_, ?_⟩
  · have hnull : μ {ω | ¬ ∀ z : ℝ, (s.filter (fun a => X a ω ∈ Set.Ioc z (z + δ))).card ≤ m}
        = 0 := ae_iff.mp hocc
    have hz : μ.real {ω | ¬ ∀ z : ℝ,
        (s.filter (fun a => X a ω ∈ Set.Ioc z (z + δ))).card ≤ m} = 0 := by
      rw [measureReal_eq_zero_iff (measure_ne_top μ _)]
      exact hnull
    rw [hz]
  · intro ω hω x x' hclose
    exact abs_normalizedWindowSumDiff_le_of_occupancy X s hs t y ω hδ (not_not.mp hω) hcdf hclose

/-! ## The Chebyshev/Boole route over a finite pair family -/

/-- **Mesh oscillation from a finite net: Chebyshev/Boole over the finite family.** If a finite
pair family `PN` covers every `δ`-separated threshold pair up to a deterministic remainder
`oscDet`, then off the union-bound event `{∃ i ∈ PN, ε ≤ |T_s(i)|}` (probability at most the
summed Chebyshev budget `Σ_{i∈PN} (∫ T_s(i)²)/ε²`) every `δ`-pair carries an increment of size at
most `ε + oscDet`. -/
theorem spatialMeshOscillation_of_finiteNet [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (y : ℝ)
    {PN : Finset (ℝ × ℝ)} {δ ε oscDet : ℝ} (hε : 0 < ε)
    (hInt : ∀ i ∈ PN, Integrable (fun ω => (normalizedWindowSumDiff μ X s t i.1 i.2 y ω) ^ 2) μ)
    (hcover : ∀ ω, ∀ x x' : ℝ, |x - x'| ≤ δ →
      ∃ i ∈ PN, |normalizedWindowSumDiff μ X s t x x' y ω|
        ≤ |normalizedWindowSumDiff μ X s t i.1 i.2 y ω| + oscDet) :
    SpatialMeshOscillation (μ := μ) X s t y δ (ε + oscDet)
      (∑ i ∈ PN, (∫ ω, (normalizedWindowSumDiff μ X s t i.1 i.2 y ω) ^ 2 ∂μ) / ε ^ 2) := by
  classical
  refine ⟨{ω | ∃ i ∈ PN, ε ≤ |normalizedWindowSumDiff μ X s t i.1 i.2 y ω|}, ?_, ?_⟩
  · exact measureReal_exists_ge_le_sum_div_sq (fun _ _ => hε) hInt
  · intro ω hω x x' hclose
    obtain ⟨i, hi, hbound⟩ := hcover ω x x' hclose
    have hiε : |normalizedWindowSumDiff μ X s t i.1 i.2 y ω| ≤ ε := by
      by_contra hcon
      exact hω ⟨i, hi, le_of_lt (not_le.mp hcon)⟩
    linarith

/-- **The cardinality-bounded finite-net instance.** With a uniform per-pair second-moment bound
`V` and a cardinality bound `#PN ≤ N`, the Chebyshev budget collapses to `N·V/ε²`. -/
theorem spatialMeshOscillation_of_finiteNet_budget [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (y : ℝ)
    {PN : Finset (ℝ × ℝ)} {δ ε oscDet N V : ℝ} (hε : 0 < ε)
    (hInt : ∀ i ∈ PN, Integrable (fun ω => (normalizedWindowSumDiff μ X s t i.1 i.2 y ω) ^ 2) μ)
    (hVar : ∀ i ∈ PN, ∫ ω, (normalizedWindowSumDiff μ X s t i.1 i.2 y ω) ^ 2 ∂μ ≤ V)
    (hV0 : 0 ≤ V) (hcard : (PN.card : ℝ) ≤ N)
    (hcover : ∀ ω, ∀ x x' : ℝ, |x - x'| ≤ δ →
      ∃ i ∈ PN, |normalizedWindowSumDiff μ X s t x x' y ω|
        ≤ |normalizedWindowSumDiff μ X s t i.1 i.2 y ω| + oscDet) :
    SpatialMeshOscillation (μ := μ) X s t y δ (ε + oscDet) (N * V / ε ^ 2) := by
  classical
  obtain ⟨E, hE, hbound⟩ := spatialMeshOscillation_of_finiteNet X s t y hε hInt hcover
  have hsum : ∑ i ∈ PN, (∫ ω, (normalizedWindowSumDiff μ X s t i.1 i.2 y ω) ^ 2 ∂μ) / ε ^ 2
      ≤ PN.card * (V / ε ^ 2) := by
    calc ∑ i ∈ PN, (∫ ω, (normalizedWindowSumDiff μ X s t i.1 i.2 y ω) ^ 2 ∂μ) / ε ^ 2
        ≤ ∑ _i ∈ PN, V / ε ^ 2 :=
          Finset.sum_le_sum (fun i hi => div_le_div_of_nonneg_right (hVar i hi) (sq_nonneg ε))
      _ = PN.card * (V / ε ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hVdiv : (0 : ℝ) ≤ V / ε ^ 2 := div_nonneg hV0 (sq_nonneg ε)
  have hcard' : (PN.card : ℝ) * (V / ε ^ 2) ≤ N * V / ε ^ 2 := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hcard hVdiv
  refine ⟨E, hE.trans (hsum.trans hcard'),
    fun ω hω x x' hclose => hbound ω hω x x' hclose⟩

/-- **The level-`n` mesh-oscillation schedule.** A pair family sequence `PN n` with uniform
cardinality `N n`, uniform second moment `V n`, level threshold `ε n` and deterministic remainder
`oscDet n` produces `SpatialMeshOscillation` at mesh `2^{-n}` with `osc n = ε n + oscDet n` and
`prob n = N n·V n/ε n²`, both tending to zero whenever the summed budget and the deterministic
scale do. -/
theorem exists_spatialMeshOscillation_tendsto [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (y : ℝ)
    (PN : ℕ → Finset (ℝ × ℝ)) (N V ε oscDet : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hV0 : ∀ n, 0 ≤ V n)
    (hInt : ∀ n, ∀ i ∈ PN n,
      Integrable (fun ω => (normalizedWindowSumDiff μ X s t i.1 i.2 y ω) ^ 2) μ)
    (hVar : ∀ n, ∀ i ∈ PN n,
      ∫ ω, (normalizedWindowSumDiff μ X s t i.1 i.2 y ω) ^ 2 ∂μ ≤ V n)
    (hcard : ∀ n, ((PN n).card : ℝ) ≤ N n)
    (hcover : ∀ n (ω : Ω), ∀ x x' : ℝ, |x - x'| ≤ (1 / 2 : ℝ) ^ n →
      ∃ i ∈ PN n, |normalizedWindowSumDiff μ X s t x x' y ω|
        ≤ |normalizedWindowSumDiff μ X s t i.1 i.2 y ω| + oscDet n)
    (hbud : Filter.Tendsto (fun n => N n * V n / (ε n) ^ 2) Filter.atTop (nhds 0))
    (hosc : Filter.Tendsto (fun n => ε n + oscDet n) Filter.atTop (nhds 0)) :
    ∃ osc prob : ℕ → ℝ,
      (∀ n, SpatialMeshOscillation (μ := μ) X s t y ((1 / 2 : ℝ) ^ n) (osc n) (prob n)) ∧
        Filter.Tendsto osc Filter.atTop (nhds 0) ∧
        Filter.Tendsto prob Filter.atTop (nhds 0) :=
  ⟨fun n => ε n + oscDet n, fun n => N n * V n / (ε n) ^ 2,
    fun n => spatialMeshOscillation_of_finiteNet_budget X s t y (hε n) (hInt n) (hVar n)
      (hV0 n) (hcard n) (hcover n), hosc, hbud⟩

end Measure

/-! ## The uniform dyadic nets -/

/-- **The level-`n` dyadic grid**: the `2^n + 1` points `k·2^{-n}` in `[0,1]`. -/
noncomputable def dyadicGrid (n : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ n + 1)).image (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ n)

theorem mem_dyadicGrid {n : ℕ} {x : ℝ} :
    x ∈ dyadicGrid n ↔ ∃ k : ℕ, k < 2 ^ n + 1 ∧ (k : ℝ) * (1 / 2 : ℝ) ^ n = x := by
  unfold dyadicGrid
  rw [Finset.mem_image]
  exact ⟨fun ⟨k, hk, h⟩ => ⟨k, Finset.mem_range.mp hk, h⟩,
    fun ⟨k, hk, h⟩ => ⟨k, Finset.mem_range.mpr hk, h⟩⟩

theorem dyadicGrid_card_le (n : ℕ) : (dyadicGrid n).card ≤ 2 ^ n + 1 := by
  unfold dyadicGrid
  calc ((Finset.range (2 ^ n + 1)).image (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ n)).card
      ≤ (Finset.range (2 ^ n + 1)).card := Finset.card_image_le
    _ = 2 ^ n + 1 := Finset.card_range _

theorem dyadicGrid_subset_Icc (n : ℕ) {x : ℝ} (hx : x ∈ dyadicGrid n) :
    x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨k, hk, rfl⟩ := mem_dyadicGrid.mp hx
  have hδ : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  constructor
  · positivity
  · have hk1 : (k : ℝ) ≤ (2 : ℝ) ^ n := by
      have hk' : k ≤ 2 ^ n := by omega
      exact_mod_cast hk'
    calc (k : ℝ) * (1 / 2 : ℝ) ^ n ≤ (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hk1 hδ
      _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ n := (mul_pow _ _ _).symm
      _ = 1 := by norm_num

/-- **Ceiling rounding to the level-`n` dyadic grid.** -/
noncomputable def dyadicProj (n : ℕ) (x : ℝ) : ℝ :=
  (⌈x * (2 : ℝ) ^ n⌉₊ : ℝ) * (1 / 2 : ℝ) ^ n

/-- **The rounding lands in the grid.** -/
theorem dyadicProj_mem_dyadicGrid {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    dyadicProj n x ∈ dyadicGrid n := by
  refine mem_dyadicGrid.mpr ⟨⌈x * (2 : ℝ) ^ n⌉₊, ?_, rfl⟩
  have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  have h1 : x * (2 : ℝ) ^ n ≤ ((2 ^ n : ℕ) : ℝ) := by
    rw [hcast]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    nlinarith [hx.2]
  have h3 : ⌈x * (2 : ℝ) ^ n⌉₊ ≤ 2 ^ n := Nat.ceil_le.mpr h1
  omega

/-- **The rounding error**: `|x − proj n x| ≤ 2^{-n}` on `[0,1]`. -/
theorem abs_dyadicProj_sub_le {n : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |x - dyadicProj n x| ≤ (1 / 2 : ℝ) ^ n := by
  set δ := (1 / 2 : ℝ) ^ n with hδdef
  have hδ : 0 < δ := by positivity
  have hmul : (2 : ℝ) ^ n * δ = 1 := by rw [← mul_pow]; norm_num
  set A : ℝ := (⌈x * (2 : ℝ) ^ n⌉₊ : ℝ) with hA
  have hle : x * (2 : ℝ) ^ n ≤ A := Nat.le_ceil _
  have hlt : A < x * (2 : ℝ) ^ n + 1 := Nat.ceil_lt_add_one (mul_nonneg hx.1 (by positivity))
  have habs : |x * (2 : ℝ) ^ n - A| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hxe : x * (2 : ℝ) ^ n * δ = x := by rw [mul_assoc, hmul, mul_one]
  have hdiff : x - dyadicProj n x = (x * (2 : ℝ) ^ n - A) * δ := by
    show x - A * δ = (x * (2 : ℝ) ^ n - A) * δ
    rw [sub_mul, hxe]
  rw [hdiff, abs_mul, abs_of_pos hδ]
  calc |x * (2 : ℝ) ^ n - A| * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right habs hδ.le
    _ = δ := one_mul δ

/-- **The level-`n` pair net**: all grid pairs at distance at most `3·2^{-n}`. -/
noncomputable def dyadicPairNet (n : ℕ) : Finset (ℝ × ℝ) :=
  ((dyadicGrid n).product (dyadicGrid n)).filter
    (fun p => |p.1 - p.2| ≤ 3 * (1 / 2 : ℝ) ^ n)

/-- **The assembly's membership condition.** Every pair of grid points at distance at most
`3·2^{-n}` is in the pair net — exactly `spatial_tightness_of_budget`'s `hPNmem`. -/
theorem dyadicPairNet_mem {n : ℕ} {u v : ℝ} (hu : u ∈ dyadicGrid n) (hv : v ∈ dyadicGrid n)
    (h : |u - v| ≤ 3 * (1 / 2 : ℝ) ^ n) : (u, v) ∈ dyadicPairNet n :=
  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, h⟩

/-- **At most seven grid points lie within `3·2^{-n}` of a grid point.** The grid is
`2^{-n}`-separated, so the admissible partners inject into the seven integer offsets
`{-3,…,3}`. -/
theorem card_filter_dyadicGrid_le_seven {n : ℕ} {b : ℝ} (hb : b ∈ dyadicGrid n) :
    ((dyadicGrid n).filter (fun v => |b - v| ≤ 3 * (1 / 2 : ℝ) ^ n)).card ≤ 7 := by
  classical
  have hδ : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  obtain ⟨m, hm, hb_eq⟩ := mem_dyadicGrid.mp hb
  have hsub : (dyadicGrid n).filter (fun v => |b - v| ≤ 3 * (1 / 2 : ℝ) ^ n) ⊆
      (Finset.Icc (-3 : ℤ) 3).image
        (fun t : ℤ => ((m : ℤ) + t : ℝ) * (1 / 2 : ℝ) ^ n) := by
    intro v hv
    obtain ⟨hvQ, hvball⟩ := Finset.mem_filter.mp hv
    obtain ⟨k, hk, rfl⟩ := mem_dyadicGrid.mp hvQ
    rw [← hb_eq] at hvball
    have h3 : |(m : ℝ) - (k : ℝ)| ≤ 3 := by
      have h4 : |((m : ℝ) - (k : ℝ)) * (1 / 2 : ℝ) ^ n| ≤ 3 * (1 / 2 : ℝ) ^ n := by
        rw [sub_mul]
        exact hvball
      rw [abs_mul, abs_of_pos hδ] at h4
      exact (mul_le_mul_iff_of_pos_right hδ).mp h4
    have hk_le : k ≤ m + 3 := by
      rw [← Nat.cast_le (α := ℝ)]
      push_cast
      linarith [(abs_le.mp h3).1]
    have hm_le : m ≤ k + 3 := by
      rw [← Nat.cast_le (α := ℝ)]
      push_cast
      linarith [(abs_le.mp h3).2]
    have hlow : (-3 : ℤ) ≤ (k : ℤ) - (m : ℤ) := by omega
    have hhigh : (k : ℤ) - (m : ℤ) ≤ 3 := by omega
    refine Finset.mem_image.mpr ⟨(k : ℤ) - (m : ℤ), ?_, ?_⟩
    · rw [Finset.mem_Icc]
      exact ⟨hlow, hhigh⟩
    · push_cast
      ring
  calc ((dyadicGrid n).filter (fun v => |b - v| ≤ 3 * (1 / 2 : ℝ) ^ n)).card
      ≤ ((Finset.Icc (-3 : ℤ) 3).image
          (fun t : ℤ => ((m : ℤ) + t : ℝ) * (1 / 2 : ℝ) ^ n)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Icc (-3 : ℤ) 3).card := Finset.card_image_le
    _ = 7 := by rw [Int.card_Icc]; norm_num

/-- **The pair net's cardinality**: at most seven partners per grid point. -/
theorem dyadicPairNet_card_le (n : ℕ) :
    (dyadicPairNet n).card ≤ 7 * (2 ^ n + 1) := by
  classical
  have hfiber : ∀ b ∈ dyadicGrid n,
      ((dyadicPairNet n).filter (fun p => p.1 = b)).card ≤ 7 := by
    intro b hb
    have hsub : ((dyadicPairNet n).filter (fun p => p.1 = b)).image Prod.snd ⊆
        (dyadicGrid n).filter (fun v => |b - v| ≤ 3 * (1 / 2 : ℝ) ^ n) := by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hpPN, hp1⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpQ, hpball⟩ := Finset.mem_filter.mp hpPN
      obtain ⟨_, hpQ2⟩ := Finset.mem_product.mp hpQ
      refine Finset.mem_filter.mpr ⟨hpQ2, ?_⟩
      rw [← hp1]
      exact hpball
    have hcard : ((dyadicPairNet n).filter (fun p => p.1 = b)).card
        = (((dyadicPairNet n).filter (fun p => p.1 = b)).image Prod.snd).card := by
      rw [Finset.card_image_of_injOn]
      intro p hp q hq hpq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) hpq
    rw [hcard]
    exact (Finset.card_le_card hsub).trans (card_filter_dyadicGrid_le_seven hb)
  have hmaps : ∀ p ∈ dyadicPairNet n, Prod.fst p ∈ dyadicGrid n := fun p hp =>
    (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  calc (dyadicPairNet n).card ≤ 7 * (dyadicGrid n).card :=
        Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst) hmaps 7 hfiber
    _ ≤ 7 * (2 ^ n + 1) := Nat.mul_le_mul_left 7 (dyadicGrid_card_le n)

/-- **The pair net's cardinality, dyadic form**: `#PN n ≤ 2^{n+4}` (and `≤ 2^{n+3}` for `n ≥ 3`,
since `7·(2^n + 1) ≤ 8·2^n` there). This is the count for the natural `2^{-n}`-dense grid: at
most seven partners per grid point. It exceeds the `2^{n+1}` of `spatial_tightness_of_budget`'s
`hPNcard`, so instantiating that theorem with this family requires `N n = 2^{n+4}`; the rate is
unaffected. -/
theorem dyadicPairNet_card_le_pow (n : ℕ) :
    (dyadicPairNet n).card ≤ 2 ^ (n + 4) := by
  refine (dyadicPairNet_card_le n).trans ?_
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 7 * (2 ^ n + 1) ≤ 16 * 2 ^ n := by nlinarith
  calc 7 * (2 ^ n + 1) ≤ 16 * 2 ^ n := h2
    _ = 2 ^ (n + 4) := by rw [pow_add]; norm_num; ring

/-- **The sharper dyadic count** (`n ≥ 3`): `#PN n ≤ 2^{n+3}`. -/
theorem dyadicPairNet_card_le_pow_three {n : ℕ} (hn : 3 ≤ n) :
    (dyadicPairNet n).card ≤ 2 ^ (n + 3) := by
  refine (dyadicPairNet_card_le n).trans ?_
  have h2n : 8 ≤ 2 ^ n := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hle : 7 * (2 ^ n + 1) ≤ 8 * 2 ^ n := by nlinarith
  calc 7 * (2 ^ n + 1) ≤ 8 * 2 ^ n := hle
    _ = 2 ^ (n + 3) := by rw [pow_add]; norm_num; ring

/-- **The dyadic pair-net instance of the Chebyshev/Boole route.** With the assembly's own net
`dyadicPairNet n` at mesh `2^{-n}`, a uniform second moment `V` and a covering hypothesis, the
mesh-oscillation input holds with `prob = 2^{n+4}·V/ε²` (the cardinality bound
`dyadicPairNet_card_le_pow`). -/
theorem spatialMeshOscillation_of_dyadicPairNet [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (X : (ℤ × ℤ) → Ω → ℝ) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (y : ℝ) (n : ℕ)
    {ε oscDet V : ℝ} (hε : 0 < ε) (hV0 : 0 ≤ V)
    (hInt : ∀ i ∈ dyadicPairNet n,
      Integrable (fun ω => (normalizedWindowSumDiff μ X s t i.1 i.2 y ω) ^ 2) μ)
    (hVar : ∀ i ∈ dyadicPairNet n,
      ∫ ω, (normalizedWindowSumDiff μ X s t i.1 i.2 y ω) ^ 2 ∂μ ≤ V)
    (hcover : ∀ ω, ∀ x x' : ℝ, |x - x'| ≤ (1 / 2 : ℝ) ^ n →
      ∃ i ∈ dyadicPairNet n, |normalizedWindowSumDiff μ X s t x x' y ω|
        ≤ |normalizedWindowSumDiff μ X s t i.1 i.2 y ω| + oscDet) :
    SpatialMeshOscillation (μ := μ) X s t y ((1 / 2 : ℝ) ^ n) (ε + oscDet)
      ((2 : ℝ) ^ (n + 4) * V / ε ^ 2) := by
  have hcard : ((dyadicPairNet n).card : ℝ) ≤ (2 : ℝ) ^ (n + 4) := by
    have := dyadicPairNet_card_le_pow n
    exact_mod_cast this
  refine spatialMeshOscillation_of_finiteNet_budget X s t y hε hInt hVar hV0 hcard hcover

/-- **The pair net's mass condition** from a CDF modulus at the pair-net scale: this is exactly
the assembly's `hPNmass` hypothesis. -/
theorem dyadicPairNet_cdfModulus {n : ℕ} {F : ℝ → ℝ}
    (hcdf : ∀ z z' : ℝ, |z - z'| ≤ 3 * (1 / 2 : ℝ) ^ n → |F z - F z'| ≤ (1 / 2 : ℝ) ^ n) :
    ∀ i ∈ dyadicPairNet n, |F i.1 - F i.2| ≤ (1 / 2 : ℝ) ^ n :=
  fun i hi => hcdf i.1 i.2 (Finset.mem_filter.mp hi).2

end SteinGate
