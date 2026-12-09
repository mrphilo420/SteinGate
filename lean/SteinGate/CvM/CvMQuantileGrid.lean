/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Quantile-grid bracketing for the corner-CDF class (paper #11, Proposition 12)

**Plan-id:** SB-P11-CONS-GRID

**Purpose.** This file supplies the bracketing half of the unconditional
Glivenko–Cantelli argument for the corner-CDF class
`{a ↦ 1[cornerLe c a x] : x ∈ unitCube d}` (consumed by
`CvMConsistencyFull.lean`). The Blum–DeHardt bracketing Glivenko–Cantelli
theorem (`glivenkoCantelli_of_bracketing` in
`lean/SteinGate/EmpiricalProcess/Entropy.lean`) requires, for every `ε > 0`, a
finite cover of the class by brackets with measurable integrable endpoints
and `L¹(P)`-width `≤ ε`. For each 1-dimensional marginal `ν` of the sampling
law the function class `{t ↦ 1[t ≤ y] : y ∈ [0,1]}` admits the quantile-grid
brackets

```
  [0, 1[t < q₀]],
  [1[t ≤ q_{j-1}], 1[t < q_j]]   (j = 1, …, M−2),
  [1[t ≤ q_{M-2}], 1]
```

where `q_j` is the level `(j+1)/M` quantile of `ν`. Each bracket has
`L¹(ν)`-width `≤ 1/M`, and the family covers every `y ∈ [0,1]`.

**Why this works with atoms.** The width of the slab bracket is
`ν((q_{j-1}, q_j))` — an *open* interval — so atoms of `ν` sitting at the
grid points are never included in a slab's width; the point `y = q_j` itself
is covered by the *left-closed* bracket `[1[t ≤ q_j], 1[t < q_{j+1}]]`, whose
width still bounds cleanly because the cdf values at the two quantile levels
are pinned between `j/M` and `(j+1)/M` (level-set closedness from below, the
`sInf`-property from above). The only continuity input is the level-set
closedness of the quantile (right-continuity of the cdf, part of the
`StieltjesFunction` bundle) and the from-below bound `ν(−∞, q(u)) ≤ u` on
the open left tail, proved here via continuity of the measure from below.

**Roadmap:**
  ✔ levelSet_nonempty / levelSet_bddBelow — the quantile's `sInf` is meaningful
  ✔ quantile_cdf_ge — level-set closedness via cdf right-continuity
  ✔ cdf_lt_of_lt_quantile — the `sInf` half of the quantile property
  ✔ quantile_mono — monotonicity in the level
  ✔ measureReal_Iio_quantile_le — the from-below bound on the open left tail
  ✔ gridPoint — the level `(j+1)/M` quantile of a marginal
  ✔ bracketLow / bracketUp — the per-coordinate bracket family
  ✔ bracket_covers — every `y ∈ [0,1]` is covered by some bracket
  ✔ bracket_width — every bracket has `L¹(ν)`-width `≤ 1/M`
-/
import Mathlib
import SteinGate.CvM.GeneralDCvM

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace SteinGate

open ProbabilityTheory

/-- The level-`u` quantile of a probability measure on `ℝ`: the least `x` with
    `u ≤ cdf ν x`. For `0 < u < 1` the level set is nonempty (the cdf tends
    to `1` at `+∞`) and bounded below (the cdf tends to `0` at `−∞`), so the
    `sInf` is meaningful; `sInf` is total on `ℝ`, so no side conditions are
    baked into the definition. (The level `u = 1` is excluded: a cdf may
    approach `1` without ever reaching it.) -/
noncomputable def quantile (ν : Measure ℝ) [IsProbabilityMeasure ν] (u : ℝ) : ℝ :=
  sInf {x : ℝ | u ≤ cdf ν x}

/-- The level set of a quantile is nonempty for levels in `(0,1)`: the cdf
    tends to `1` at `+∞`. -/
lemma levelSet_nonempty {ν : Measure ℝ} [IsProbabilityMeasure ν] {u : ℝ}
    (_hu : 0 < u) (hu1 : u < 1) : ({x : ℝ | u ≤ cdf ν x} : Set ℝ).Nonempty := by
  rw [Set.nonempty_def]
  have htop : Tendsto (cdf ν) atTop (𝓝 1) := tendsto_cdf_atTop ν
  have hmem : (cdf ν) ⁻¹' (Set.Ioi u) ∈ atTop :=
    (Filter.tendsto_def.mp htop) (Set.Ioi u) (isOpen_Ioi.mem_nhds hu1)
  rcases (Filter.mem_atTop_sets.mp hmem) with ⟨x₀, hx₀⟩
  refine ⟨x₀ + 1, ?_⟩
  exact le_of_lt (by simpa using (hx₀ (x₀ + 1) (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))))

/-- The level set of a quantile is bounded below for levels in `(0,1]`: the
    cdf tends to `0` at `−∞`. -/
lemma levelSet_bddBelow {ν : Measure ℝ} [IsProbabilityMeasure ν] {u : ℝ}
    (hu : 0 < u) : BddBelow ({x : ℝ | u ≤ cdf ν x} : Set ℝ) := by
  rw [BddBelow, lowerBounds]
  have hbot : Tendsto (cdf ν) atBot (𝓝 0) := tendsto_cdf_atBot ν
  have hmem : (cdf ν) ⁻¹' (Set.Iio u) ∈ atBot :=
    (Filter.tendsto_def.mp hbot) (Set.Iio u) (isOpen_Iio.mem_nhds hu)
  rcases (Filter.mem_atBot_sets (α := ℝ)).mp hmem with ⟨x₀, hx₀⟩
  refine ⟨x₀, ?_⟩
  intro x hx
  by_contra hlt
  have hle : x ≤ x₀ := le_of_lt (lt_of_not_ge hlt)
  have hc : cdf ν x < u := hx₀ x hle
  exact (not_lt_of_ge hx) hc

/-- **Level-set closedness.** The quantile lies in its level set:
    `u ≤ cdf ν (quantile ν u)` for `0 < u ≤ 1`. This is where the
    right-continuity of the cdf (part of the `StieltjesFunction` bundle) is
    used: if the level set had a gap above its `sInf`, the right-continuity
    at the `sInf` would exhibit a larger lower bound, contradicting
    `sInf`-minimality. -/
lemma quantile_cdf_ge {ν : Measure ℝ} [IsProbabilityMeasure ν] {u : ℝ}
    (hu : 0 < u) (hu1 : u < 1) : u ≤ cdf ν (quantile ν u) := by
  unfold quantile
  let S : Set ℝ := {x : ℝ | u ≤ cdf ν x}
  have hne : S.Nonempty := levelSet_nonempty (ν := ν) hu hu1
  have hbdd : BddBelow S := levelSet_bddBelow (ν := ν) hu
  by_contra h
  have hlt : cdf ν (sInf S) < u := lt_of_not_ge h
  have hrc : ContinuousWithinAt (cdf ν) (Ici (sInf S)) (sInf S) :=
    (cdf ν).right_continuous (sInf S)
  have hδprop : ∀ᶠ y in 𝓝[Ici (sInf S)] (sInf S), cdf ν y < u := by
    exact (Filter.tendsto_def.mp hrc) (Set.Iio u) (isOpen_Iio.mem_nhds hlt)
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ y : ℝ, y ∈ Ici (sInf S) →
      |y - sInf S| < δ → cdf ν y < u := by
    have h' := (Metric.nhds_basis_ball.eventually_iff).mp (eventually_nhdsWithin_iff.mp hδprop)
    rcases h' with ⟨δ, hδ0, hδ⟩
    refine ⟨δ, hδ0, ?_⟩
    intro y hyIci hydist
    exact hδ (by simpa [Metric.ball, Real.dist_eq] using hydist) hyIci
  rcases hδ with ⟨δ, hδ0, hδprop⟩
  let y₀ : ℝ := sInf S + δ / 2
  have hy₀Ici : y₀ ∈ Ici (sInf S) := by
    dsimp [y₀]
    exact le_add_of_nonneg_right (div_nonneg (le_of_lt hδ0) (by norm_num))
  have hy₀dist : |y₀ - sInf S| < δ := by
    have hle2 : y₀ - sInf S = δ / 2 := by
      dsimp [y₀]
      ring
    rw [hle2, abs_of_nonneg (div_nonneg (le_of_lt hδ0) (by norm_num))]
    linarith
  have hcy₀ : cdf ν y₀ < u := hδprop y₀ hy₀Ici hy₀dist
  have hy₀not : y₀ ∉ S := by
    intro hy₀S
    exact not_lt_of_ge hy₀S hcy₀
  have hy₀lb : y₀ ∈ lowerBounds S := by
    rw [lowerBounds]
    intro y hy
    by_contra hle
    have hyIci : y ∈ Ici (sInf S) := csInf_le hbdd hy
    have hydist : |y - sInf S| < δ := by
      have hlt0 : y - sInf S < δ := by
        dsimp [y₀] at hle
        linarith
      have hnonneg : 0 ≤ y - sInf S := sub_nonneg.mpr hyIci
      rw [abs_of_nonneg hnonneg]
      exact hlt0
    have hcy : cdf ν y < u := hδprop y hyIci hydist
    exact (not_lt.mpr hy) hcy
  have hy₀le : y₀ ≤ sInf S := (le_csInf_iff hbdd hne).mpr hy₀lb
  have hy₀gt : sInf S < y₀ := by
    dsimp [y₀]
    exact lt_add_of_pos_right (sInf S) (div_pos hδ0 (by norm_num))
  exact (not_lt_of_ge hy₀le) hy₀gt

/-- The `sInf` half of the quantile property: every point below the quantile
    has cdf value strictly below the level. -/
lemma cdf_lt_of_lt_quantile {ν : Measure ℝ} [IsProbabilityMeasure ν] {u y : ℝ}
    (hu : 0 < u) (hy : y < quantile ν u) : cdf ν y < u := by
  unfold quantile at hy
  by_contra hnot
  have huq : u ≤ cdf ν y := not_lt.mp hnot
  have hmem : y ∈ {x : ℝ | u ≤ cdf ν x} := huq
  have hle : sInf ({x : ℝ | u ≤ cdf ν x} : Set ℝ) ≤ y :=
    csInf_le (levelSet_bddBelow (ν := ν) hu) hmem
  exact (not_lt_of_ge hle) hy

/-- The quantile is monotone in the level: `u ≤ u'` implies
    `quantile ν u ≤ quantile ν u'`. -/
lemma quantile_mono {ν : Measure ℝ} [IsProbabilityMeasure ν] {u u' : ℝ}
    (hu : 0 < u) (hu1 : u' < 1) (h : u ≤ u') : quantile ν u ≤ quantile ν u' := by
  unfold quantile
  apply csInf_le_csInf
  · exact levelSet_bddBelow (ν := ν) hu
  · exact levelSet_nonempty (ν := ν) (lt_of_lt_of_le hu h) hu1
  intro x hx
  exact le_trans h hx

/-- **From-below bound on the open left tail.** If `q = quantile ν u`, then
    `ν(−∞, q) ≤ u`. Proof: the half-open intervals `(−∞, q − 1/(n+1)]` sweep
    up to `(−∞, q)`, so by continuity of the measure from below their
    measures (the cdf values, each `< u` by `cdf_lt_of_lt_quantile`) tend to
    `ν(−∞, q)`. -/
lemma measureReal_Iio_quantile_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {u : ℝ}
    (hu : 0 < u) (hu1 : u < 1) : ν.real (Set.Iio (quantile ν u)) ≤ u := by
  let q : ℝ := quantile ν u
  let s : ℕ → Set ℝ := fun n => Set.Iic (q - 1 / ((n + 1 : ℕ) : ℝ))
  have hmono : Monotone s := by
    intro n m hnm
    unfold s
    exact Set.Iic_subset_Iic.mpr (by
      have hfrac : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
        exact one_div_le_one_div_of_le (by exact_mod_cast (Nat.succ_pos n))
          (by exact_mod_cast (Nat.succ_le_succ hnm))
      linarith)
  have hunion : ⋃ n : ℕ, s n = Set.Iio q := by
    ext y
    constructor
    · intro hy
      rw [Set.mem_iUnion] at hy
      rcases hy with ⟨n, hn⟩
      unfold s at hn
      rw [Set.mem_Iic] at hn
      have hpos : 0 < 1 / ((n + 1 : ℕ) : ℝ) := by
        exact div_pos (by norm_num) (by exact_mod_cast (Nat.succ_pos n))
      change y < q
      linarith
    · intro hy
      rw [Set.mem_iUnion]
      have hpos : 0 < q - y := sub_pos.mpr hy
      rcases exists_nat_ge (1 / (q - y)) with ⟨n, hn⟩
      refine ⟨n, ?_⟩
      unfold s
      have hfrac : 1 / ((n + 1 : ℕ) : ℝ) ≤ q - y := by
        have hn1 : 1 / (q - y) < (n : ℝ) + 1 := by linarith
        have hmain : (1 : ℝ) / ((n : ℝ) + 1) < q - y := by
          simpa [one_div] using
            one_div_lt_one_div_of_lt (div_pos (by norm_num) hpos) hn1
        exact le_of_lt (by simpa [one_div] using hmain)
      simpa [Set.mem_Iic] using
        (le_sub_iff_add_le.mpr (by simpa [add_comm] using (le_sub_iff_add_le.mp hfrac)))
  have hlim : Tendsto (ν ∘ s) atTop (𝓝 (ν (Set.Iio q))) := by
    simpa [hunion] using (tendsto_measure_iUnion_atTop (μ := ν) hmono)
  have hlimReal : Tendsto (fun n : ℕ => ν.real (s n)) atTop (𝓝 (ν.real (Set.Iio q))) := by
    have hν : ν (Set.Iio q) ≠ ∞ := ne_top_of_lt (measure_lt_top ν (Set.Iio q))
    have h := (ENNReal.tendsto_toReal hν).comp hlim
    simpa [Measure.real, Function.comp_def] using h
  have hterms : ∀ n : ℕ, ν.real (s n) ≤ u := by
    intro n
    unfold s
    have hqsub : q - 1 / ((n + 1 : ℕ) : ℝ) < q := by
      have hpos : 0 < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      linarith
    have hc : cdf ν (q - 1 / ((n + 1 : ℕ) : ℝ)) < u := by
      have hq : q - 1 / ((n + 1 : ℕ) : ℝ) < quantile ν u := by simpa [q] using hqsub
      exact cdf_lt_of_lt_quantile (ν := ν) hu hq
    rw [← ProbabilityTheory.cdf_eq_real ν (q - 1 / ((n + 1 : ℕ) : ℝ))]
    exact le_of_lt hc
  exact le_of_tendsto hlimReal (Eventually.of_forall hterms)

/-- The grid points of the per-coordinate grid with `M` levels: `gridPoint ν M j`
    is the level `(j+1)/M` quantile of `ν`, for `j : Fin (M-1)`. -/
noncomputable def gridPoint (ν : Measure ℝ) [IsProbabilityMeasure ν] (M : ℕ)
    (j : Fin (M - 1)) : ℝ :=
  quantile ν (((j.val + 1 : ℕ) : ℝ) / (M : ℝ))

/-- The level `(j+1)/M` of the grid is positive for `2 ≤ M`. -/
lemma gridLevel_pos {M : ℕ} (hM : 2 ≤ M) (j : Fin (M - 1)) :
    (0 : ℝ) < (((j.val + 1 : ℕ) : ℝ) / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  positivity

/-- The level `(j+1)/M` of the grid is at most `1` (in fact strictly less
    than `1`, since `j.val + 1 < M`). -/
lemma gridLevel_le_one {M : ℕ} (hM : 2 ≤ M) (j : Fin (M - 1)) :
    (((j.val + 1 : ℕ) : ℝ) / (M : ℝ)) ≤ 1 := by
  have hj : j.val + 1 ≤ M := by
    have hjlt : j.val < M - 1 := j.isLt
    omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  rw [div_le_one hMpos]
  exact_mod_cast hj

/-- The level `(j+1)/M` of the grid is strictly less than `1` (since
    `j.val + 1 < M`): the strict form needed by the quantile lemmas. -/
lemma gridLevel_lt_one {M : ℕ} (hM : 2 ≤ M) (j : Fin (M - 1)) :
    (((j.val + 1 : ℕ) : ℝ) / (M : ℝ)) < 1 := by
  have hj : j.val + 1 < M := by
    have hjlt : j.val < M - 1 := j.isLt
    omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  rw [div_lt_one hMpos]
  exact_mod_cast hj

/-- The left grid point of slab `j`, for `j : Fin (M-2)` with `2 ≤ M`. -/
def slabLeft (M : ℕ) (j : Fin (M - 2)) : Fin (M - 1) :=
  ⟨j.val, by omega⟩

/-- The right grid point of slab `j`, for `j : Fin (M-2)` with `2 ≤ M`. -/
def slabRight (M : ℕ) (j : Fin (M - 2)) : Fin (M - 1) :=
  ⟨j.val + 1, by omega⟩

/-- The lower endpoint of the `j`-th bracket of the per-coordinate family
    (`j : Fin M`, `2 ≤ M`): the constant `0` for the left-tail bracket
    (`j = 0`), `t ↦ 1[t ≤ q_{j-1}]` for the slab brackets, and
    `t ↦ 1[t ≤ q_{M-2}]` for the right-tail bracket. -/
noncomputable def bracketLow (ν : Measure ℝ) [IsProbabilityMeasure ν] (M : ℕ)
    (hM : 2 ≤ M) : Fin M → ℝ → ℝ :=
  fun j =>
    if h0 : j.val = 0 then fun _ => 0
    else if hlast : j.val = M - 1 then
      fun t => if t ≤ gridPoint ν M ⟨M - 2, by omega⟩ then (1 : ℝ) else 0
    else
      fun t => if t ≤ gridPoint ν M ⟨j.val - 1, by omega⟩ then (1 : ℝ) else 0

/-- The upper endpoint of the `j`-th bracket of the per-coordinate family
    (`j : Fin M`, `2 ≤ M`): `t ↦ 1[t < q_0]` for the left-tail bracket,
    `t ↦ 1[t < q_j]` for the slab brackets, and the constant `1` for the
    right-tail bracket. -/
noncomputable def bracketUp (ν : Measure ℝ) [IsProbabilityMeasure ν] (M : ℕ)
    (hM : 2 ≤ M) : Fin M → ℝ → ℝ :=
  fun j =>
    if h0 : j.val = 0 then
      fun t => if t < gridPoint ν M ⟨0, by omega⟩ then (1 : ℝ) else 0
    else if hlast : j.val = M - 1 then fun _ => 1
    else
      fun t => if t < gridPoint ν M ⟨j.val, by omega⟩ then (1 : ℝ) else 0

/-- **Coverage of the parameter interval.** Every `y ∈ [0,1]` is covered by
    some bracket of the per-coordinate family: if `y` lies below `q₀` the
    left-tail bracket covers it, if it lies at or above `q_{M-2}` the
    right-tail bracket covers it, and otherwise an induction on the grid
    points (using that `y` is not below any grid point once it is at or
    above the previous one) finds the unique slab containing `y`. -/
lemma bracket_covers (ν : Measure ℝ) [IsProbabilityMeasure ν] (M : ℕ) (hM : 2 ≤ M)
    (y : ℝ) (_hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j : Fin M, ∀ t : ℝ,
      bracketLow ν M hM j t ≤ (if t ≤ y then (1 : ℝ) else 0) ∧
        (if t ≤ y then (1 : ℝ) else 0) ≤ bracketUp ν M hM j t := by
  by_cases h1 : y < gridPoint ν M (⟨0, by omega⟩ : Fin (M - 1))
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro t
    simp [bracketLow, bracketUp]
    constructor
    · by_cases hty : t ≤ y <;> simp [hty]
    · by_cases hty : t ≤ y
      · have htl : t < gridPoint ν M (⟨0, by omega⟩ : Fin (M - 1)) := lt_of_le_of_lt hty h1
        simp [hty, htl]
      · by_cases ht : t < gridPoint ν M (⟨0, by omega⟩ : Fin (M - 1)) <;> simp [hty, ht]
  · have hge : gridPoint ν M (⟨0, by omega⟩ : Fin (M - 1)) ≤ y := le_of_not_gt h1
    by_cases h2 : y < gridPoint ν M (⟨M - 2, by omega⟩ : Fin (M - 1))
    · have hslab : ∃ j : Fin (M - 2),
          gridPoint ν M (slabLeft M j) ≤ y ∧ y < gridPoint ν M (slabRight M j) := by
        by_contra hnone
        have hkM : ∀ k : ℕ, k ≤ M - 2 → k < M - 1 := by
          intro k hk
          omega
        have hind : ∀ (k : ℕ) (hk : k ≤ M - 2), gridPoint ν M ⟨k, hkM k hk⟩ ≤ y := by
          intro k hk
          induction k with
          | zero => simpa using hge
          | succ k ih =>
              have hklt : k < M - 2 := by omega
              have hn : ¬ (gridPoint ν M ⟨k, by omega⟩ ≤ y ∧
                  y < gridPoint ν M ⟨k + 1, by omega⟩) :=
                fun hpk => hnone ⟨⟨k, hklt⟩, hpk⟩
              have hprev : gridPoint ν M (⟨k, by omega⟩ : Fin (M - 1)) ≤ y := ih (by omega)
              have hnot : ¬ y < gridPoint ν M (⟨k + 1, by omega⟩ : Fin (M - 1)) := by
                intro hyq
                exact hn ⟨hprev, hyq⟩
              exact le_of_not_gt hnot
        have hlast : gridPoint ν M (⟨M - 2, by omega⟩ : Fin (M - 1)) ≤ y :=
          hind (M - 2) (by omega)
        exact (not_lt_of_ge hlast) h2
      rcases hslab with ⟨j, hjle, hjlt⟩
      refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
      intro t
      have hjval : (j.val + 1) - 1 = j.val := by omega
      have hnotlast : j.val + 1 ≠ M - 1 := by
        have hjlt' : j.val < M - 2 := j.isLt
        omega
      have hlow : bracketLow ν M hM ⟨j.val + 1, by omega⟩ t =
          if t ≤ gridPoint ν M ⟨j.val, by omega⟩ then (1 : ℝ) else 0 := by
        simp [bracketLow, hnotlast, hjval]
      have hup : bracketUp ν M hM ⟨j.val + 1, by omega⟩ t =
          if t < gridPoint ν M ⟨j.val + 1, by omega⟩ then (1 : ℝ) else 0 := by
        simp [bracketUp, hnotlast]
      rw [hlow, hup]
      constructor
      · by_cases hty : t ≤ y
        · by_cases ht : t ≤ gridPoint ν M ⟨j.val, by omega⟩ <;> simp [hty, ht]
        · have hnotle : ¬ t ≤ gridPoint ν M ⟨j.val, by omega⟩ := by
            intro ht
            have : t ≤ y := le_trans ht hjle
            exact hty this
          simp [hty, hnotle]
      · by_cases hty : t ≤ y
        · have hlt : t < gridPoint ν M ⟨j.val + 1, by omega⟩ := lt_of_le_of_lt hty hjlt
          simp [hty, hlt]
        · by_cases ht : t < gridPoint ν M ⟨j.val + 1, by omega⟩ <;> simp [hty, ht]
    · refine ⟨⟨M - 1, by omega⟩, ?_⟩
      intro t
      have hnot0 : M - 1 ≠ 0 := by omega
      simp [bracketLow, bracketUp, hnot0]
      constructor
      · by_cases hty : t ≤ y
        · by_cases ht : t ≤ gridPoint ν M ⟨M - 2, by omega⟩ <;> simp [hty, ht]
        · have hnotle : ¬ t ≤ gridPoint ν M ⟨M - 2, by omega⟩ := by
            intro ht
            have hge2 : gridPoint ν M ⟨M - 2, by omega⟩ ≤ y := le_of_not_gt h2
            have : t ≤ y := le_trans ht hge2
            exact hty this
          simp [hty, hnotle]
      · by_cases hty : t ≤ y <;> simp [hty]

/-- The level-set closedness of the quantile, phrased in measure terms:
    `u ≤ ν(Iic (quantile ν u))` for `0 < u ≤ 1`. -/
lemma measureReal_Ici_quantile_ge {ν : Measure ℝ} [IsProbabilityMeasure ν] {u : ℝ}
    (hu : 0 < u) (hu1 : u < 1) : u ≤ ν.real (Set.Iic (quantile ν u)) := by
  rw [← ProbabilityTheory.cdf_eq_real ν (quantile ν u)]
  exact quantile_cdf_ge (ν := ν) hu hu1

/-- **Width of the left-tail bracket.** `ν(−∞, q₀) ≤ 1/M`: the open left
    tail below the level-`1/M` quantile has measure at most `1/M` (the
    from-below bound of `measureReal_Iio_quantile_le`). -/
lemma leftBracket_width {ν : Measure ℝ} [IsProbabilityMeasure ν] (M : ℕ) (hM : 2 ≤ M) :
    ν.real {t : ℝ | t < gridPoint ν M (⟨0, by omega⟩ : Fin (M - 1))} ≤ 1 / (M : ℝ) := by
  simpa [gridPoint, Set.Iio] using
    measureReal_Iio_quantile_le (ν := ν) (gridLevel_pos hM (⟨0, by omega⟩ : Fin (M - 1)))
      (gridLevel_lt_one hM (⟨0, by omega⟩ : Fin (M - 1)))

/-- **Width of a slab bracket.** The slab bracket `[1[t ≤ q_{j-1}], 1[t < q_j]]`
    differs only on the *open* interval `(q_{j-1}, q_j)`, so its `L¹(ν)`-width
    is `ν((q_{j-1}, q_j))` — atoms at the grid points contribute nothing. The
    bound `ν((q_{j-1}, q_j)) = ν(Iio q_j) − ν(Iic q_{j-1}) ≤ (j+2)/M − (j+1)/M
    = 1/M` combines the from-below bound on the open left tail of `q_j` with
    the from-below bound on the closed left tail of `q_{j-1}`. -/
lemma slab_width {ν : Measure ℝ} [IsProbabilityMeasure ν] (M : ℕ) (hM : 2 ≤ M)
    (j : Fin (M - 2)) :
    ν.real {t : ℝ | gridPoint ν M (slabLeft M j) < t ∧ t < gridPoint ν M (slabRight M j)} ≤
      1 / (M : ℝ) := by
  let ql := gridPoint ν M (slabLeft M j)
  let qr := gridPoint ν M (slabRight M j)
  have hle : ql ≤ qr := by
    unfold ql qr slabLeft slabRight gridPoint
    exact quantile_mono (ν := ν) (gridLevel_pos hM (⟨j.val, by omega⟩ : Fin (M - 1)))
      (gridLevel_lt_one hM (⟨j.val + 1, by omega⟩ : Fin (M - 1))) (by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ)) (by positivity : (0 : ℝ) < (M : ℝ))]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_succ (Nat.le_succ j.val)))
          (le_of_lt (by positivity : (0 : ℝ) < (M : ℝ))))
  by_cases h : ql < qr
  · have hdecomp : Set.Iio qr = Set.Iic ql ∪ {t : ℝ | ql < t ∧ t < qr} := by
      ext t
      by_cases ht : t ≤ ql
      · simp [ht]
        exact lt_of_le_of_lt ht h -- t ≤ ql < qr
      · simp [ht]
        exact fun _ => lt_of_not_ge ht -- ¬ t ≤ ql ⟹ ql < t
    have hsub : Set.Iic ql ⊆ Set.Iio qr := by
      intro t ht
      exact lt_of_le_of_lt ht h
    have hν : ν (Set.Iio qr \ Set.Iic ql) = ν (Set.Iio qr) - ν (Set.Iic ql) :=
      measure_sdiff hsub (by exact measurableSet_Iic.nullMeasurableSet)
        (ne_top_of_lt (measure_lt_top ν (Set.Iic ql)))
    have hreal : ν.real (Set.Iio qr \ Set.Iic ql) =
        ν.real (Set.Iio qr) - ν.real (Set.Iic ql) := by
      simpa [Measure.real, ← hν] using
        (ENNReal.toReal_sub_of_le (measure_mono hsub) (ne_top_of_lt (measure_lt_top ν (Set.Iio qr))))
    have hset : {t : ℝ | ql < t ∧ t < qr} = Set.Iio qr \ Set.Iic ql := by
      ext t
      simp [ql]
    rw [hset, hreal]
    calc
      ν.real (Set.Iio qr) - ν.real (Set.Iic ql) ≤
          (((j.val + 2 : ℕ) : ℝ) / (M : ℝ)) - (((j.val + 1 : ℕ) : ℝ) / (M : ℝ)) := by
        apply sub_le_sub
        · simpa [qr, slabRight, gridPoint, Nat.add_assoc] using
            measureReal_Iio_quantile_le (ν := ν) (gridLevel_pos hM (slabRight M j))
              (gridLevel_lt_one hM (slabRight M j))
        · simpa [ql, slabLeft, gridPoint, Nat.add_assoc] using
            measureReal_Ici_quantile_ge (ν := ν) (gridLevel_pos hM (slabLeft M j))
              (gridLevel_lt_one hM (slabLeft M j))
      _ = 1 / (M : ℝ) := by
        have hnum : ((j.val + 2 : ℕ) : ℝ) - ((j.val + 1 : ℕ) : ℝ) = 1 := by norm_num
        rw [← sub_div, hnum]
  · have heq : ql = qr := le_antisymm hle (le_of_not_gt h)
    have hset : {t : ℝ | ql < t ∧ t < qr} = ∅ := by
      ext t
      simp [heq]
      exact le_of_lt
    rw [hset]
    simp

/-- **Width of the right-tail bracket.** `ν(q_{M-2}, ∞) ≤ 1/M`: complement
    of the closed left tail below the level-`(M-1)/M` quantile, whose measure
    is at least `(M-1)/M`. -/
lemma rightBracket_width {ν : Measure ℝ} [IsProbabilityMeasure ν] (M : ℕ) (hM : 2 ≤ M) :
    ν.real {t : ℝ | gridPoint ν M (⟨M - 2, by omega⟩ : Fin (M - 1)) < t} ≤
      1 / (M : ℝ) := by
  let q := gridPoint ν M (⟨M - 2, by omega⟩ : Fin (M - 1))
  have hge : ((M - 1 : ℕ) : ℝ) / (M : ℝ) ≤ ν.real (Set.Iic q) := by
    have hcast : ((M - 2 : ℕ) : ℝ) + 1 = ((M - 1 : ℕ) : ℝ) := by
      have h : ((M - 2 + 1 : ℕ) : ℝ) = ((M - 1 : ℕ) : ℝ) := by
        congr 1
        omega
      simpa using h
    simpa [q, gridPoint, hcast] using
      measureReal_Ici_quantile_ge (ν := ν) (gridLevel_pos hM (⟨M - 2, by omega⟩ : Fin (M - 1)))
        (gridLevel_lt_one hM (⟨M - 2, by omega⟩ : Fin (M - 1)))
  have hset : {t : ℝ | q < t} = (Set.Iic q)ᶜ := by
    ext t
    simp
  have hν : ν {t : ℝ | q < t} = ν (Set.univ) - ν (Set.Iic q) := by
    rw [hset]
    exact measure_compl (by exact measurableSet_Iic) (ne_top_of_lt (measure_lt_top ν (Set.Iic q)))
  have hreal : ν.real {t : ℝ | q < t} = ν.real (Set.univ) - ν.real (Set.Iic q) := by
    simpa [Measure.real, hν] using
      (ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ (Set.Iic q)))
        (ne_top_of_lt (measure_lt_top ν (Set.univ))))
  have huniv : ν.real (Set.univ) = 1 := by
    simp [Measure.real]
  rw [hreal, huniv]
  have hstep : 1 - ((M - 1 : ℕ) : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
    have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (zero_lt_two.trans_le hM))
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ M)]
      norm_num
    rw [hcast]
    field_simp [hMne]
    ring
  linarith [hge, hstep]

/-! ### Measurability, boundedness, and the combined `L¹` width bound

Packages the three case-specific width lemmas above (`leftBracket_width`, `slab_width`,
`rightBracket_width`) into the single integral bound `glivenkoCantelli_of_bracketing`'s
`hbrack` hypothesis actually needs: `∫ t, (bracketUp j t - bracketLow j t) ∂ν ≤ 1/M`. No
claim that `bracketLow ≤ bracketUp` pointwise everywhere is needed (it can fail by `1` at a
single degenerate point when two consecutive grid points coincide, i.e. `ν` has an atom
exactly at a slab boundary) — only the pointwise bound against the relevant width-lemma
indicator set, which allows a possible *negative* contribution at such a point and hence
only strengthens the final inequality. -/


private lemma ite_one_zero_eq_zero_or_one {p : Prop} [Decidable p] :
    (if p then (1 : ℝ) else 0) = 0 ∨ (if p then (1 : ℝ) else 0) = 1 := by
  split_ifs <;> simp

lemma bracketLow_eq_zero_or_one (ν : Measure ℝ) [IsProbabilityMeasure ν] (M : ℕ) (hM : 2 ≤ M)
    (j : Fin M) (t : ℝ) : bracketLow ν M hM j t = 0 ∨ bracketLow ν M hM j t = 1 := by
  unfold bracketLow
  split_ifs with h1 h2
  · left; rfl
  · exact ite_one_zero_eq_zero_or_one
  · exact ite_one_zero_eq_zero_or_one

lemma bracketUp_eq_zero_or_one (ν : Measure ℝ) [IsProbabilityMeasure ν] (M : ℕ) (hM : 2 ≤ M)
    (j : Fin M) (t : ℝ) : bracketUp ν M hM j t = 0 ∨ bracketUp ν M hM j t = 1 := by
  unfold bracketUp
  split_ifs with h1 h2
  · exact ite_one_zero_eq_zero_or_one
  · right; rfl
  · exact ite_one_zero_eq_zero_or_one

private lemma measurable_ite_le (c : ℝ) : Measurable (fun t : ℝ => if t ≤ c then (1 : ℝ) else 0) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

private lemma measurable_ite_lt (c : ℝ) : Measurable (fun t : ℝ => if t < c then (1 : ℝ) else 0) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

lemma measurable_bracketLow (ν : Measure ℝ) [IsProbabilityMeasure ν] (M : ℕ) (hM : 2 ≤ M)
    (j : Fin M) : Measurable (bracketLow ν M hM j) := by
  unfold bracketLow
  split_ifs
  · fun_prop
  · exact measurable_ite_le _
  · exact measurable_ite_le _

lemma measurable_bracketUp (ν : Measure ℝ) [IsProbabilityMeasure ν] (M : ℕ) (hM : 2 ≤ M)
    (j : Fin M) : Measurable (bracketUp ν M hM j) := by
  unfold bracketUp
  split_ifs
  · exact measurable_ite_lt _
  · fun_prop
  · exact measurable_ite_lt _

lemma integrable_bracketLow (ν : Measure ℝ) [IsProbabilityMeasure ν] (M : ℕ) (hM : 2 ≤ M)
    (j : Fin M) : Integrable (bracketLow ν M hM j) ν := by
  apply Integrable.of_bound (measurable_bracketLow ν M hM j).aestronglyMeasurable 1
  filter_upwards with t
  rcases bracketLow_eq_zero_or_one ν M hM j t with h | h <;> simp [h]

lemma integrable_bracketUp (ν : Measure ℝ) [IsProbabilityMeasure ν] (M : ℕ) (hM : 2 ≤ M)
    (j : Fin M) : Integrable (bracketUp ν M hM j) ν := by
  apply Integrable.of_bound (measurable_bracketUp ν M hM j).aestronglyMeasurable 1
  filter_upwards with t
  rcases bracketUp_eq_zero_or_one ν M hM j t with h | h <;> simp [h]

/-- **The bracket difference, sandwiched by an explicit measurable indicator with `L¹(ν)`-mass
`≤ 1/M`.** Packages the case analysis (left tail / slab / right tail) once, reused both by
`bracket_integral_width` (the scalar `L¹` bound `glivenkoCantelli_of_bracketing` needs
directly) and by the tensor-product construction (`CvMCornerBracketing.lean`), which needs
the *pointwise* bound against a genuine `{0,1}`-valued indicator rather than a bare integral
inequality. -/
theorem exists_bracket_diff_indicator (ν : Measure ℝ) [IsProbabilityMeasure ν] (M : ℕ)
    (hM : 2 ≤ M) (j : Fin M) :
    ∃ S : Set ℝ, MeasurableSet S ∧ ν.real S ≤ 1 / (M : ℝ) ∧
      ∀ t, bracketUp ν M hM j t - bracketLow ν M hM j t ≤ S.indicator (fun _ => (1:ℝ)) t := by
  by_cases h0 : j.val = 0
  · have hbL : bracketLow ν M hM j = fun _ => (0 : ℝ) := by unfold bracketLow; rw [dite_eq_left h0]
    have hbU : bracketUp ν M hM j
        = fun t => if t < gridPoint ν M (⟨0, by omega⟩ : Fin (M - 1)) then (1 : ℝ) else 0 := by
      unfold bracketUp; rw [dite_eq_left h0]
    refine ⟨Set.Iio (gridPoint ν M (⟨0, by omega⟩ : Fin (M - 1))), measurableSet_Iio,
      leftBracket_width (ν := ν) M hM, fun t => ?_⟩
    rw [hbL, hbU]
    by_cases ht : t < gridPoint ν M (⟨0, by omega⟩ : Fin (M - 1)) <;> simp [ht]
  · by_cases hlast : j.val = M - 1
    · have hbL : bracketLow ν M hM j
          = fun t => if t ≤ gridPoint ν M (⟨M - 2, by omega⟩ : Fin (M - 1)) then (1 : ℝ) else 0 := by
        unfold bracketLow; rw [dite_eq_right h0, dite_eq_left hlast]
      have hbU : bracketUp ν M hM j = fun _ => (1 : ℝ) := by
        unfold bracketUp; rw [dite_eq_right h0, dite_eq_left hlast]
      refine ⟨Set.Ioi (gridPoint ν M (⟨M - 2, by omega⟩ : Fin (M - 1))), measurableSet_Ioi,
        rightBracket_width (ν := ν) M hM, fun t => ?_⟩
      rw [hbL, hbU]
      by_cases ht : t ≤ gridPoint ν M (⟨M - 2, by omega⟩ : Fin (M - 1))
      · simp [ht, not_lt.mpr ht]
      · have ht' : gridPoint ν M (⟨M - 2, by omega⟩ : Fin (M - 1)) < t := not_le.mp ht
        simp [ht, ht']
    · set j0 : Fin (M - 2) := ⟨j.val - 1, by omega⟩ with hj0def
      have hjval : j.val - 1 + 1 = j.val := by omega
      have hlow_eq : gridPoint ν M (⟨j.val - 1, by omega⟩ : Fin (M - 1))
          = gridPoint ν M (slabLeft M j0) := by unfold slabLeft; congr 1
      have hup_eq : gridPoint ν M (⟨j.val, by omega⟩ : Fin (M - 1))
          = gridPoint ν M (slabRight M j0) := by
        unfold slabRight; congr 1; simp [hj0def, hjval]
      have hbL : bracketLow ν M hM j
          = fun t => if t ≤ gridPoint ν M (slabLeft M j0) then (1 : ℝ) else 0 := by
        unfold bracketLow; rw [dite_eq_right h0, dite_eq_right hlast, hlow_eq]
      have hbU : bracketUp ν M hM j
          = fun t => if t < gridPoint ν M (slabRight M j0) then (1 : ℝ) else 0 := by
        unfold bracketUp; rw [dite_eq_right h0, dite_eq_right hlast, hup_eq]
      refine ⟨{t : ℝ | gridPoint ν M (slabLeft M j0) < t ∧ t < gridPoint ν M (slabRight M j0)},
        measurableSet_Ioo, slab_width (ν := ν) M hM j0, fun t => ?_⟩
      rw [hbL, hbU, Set.indicator_apply]
      simp only [Set.mem_ofPred_eq]
      split_ifs with h1 h2 h3 <;> simp_all

/-- **Combined `L¹(ν)`-width bound.** Every bracket of the per-coordinate family has
`∫(g_j - f_j) dν ≤ 1/M`, matching `glivenkoCantelli_of_bracketing`'s `hbrack` hypothesis
directly. -/
theorem bracket_integral_width (ν : Measure ℝ) [IsProbabilityMeasure ν] (M : ℕ) (hM : 2 ≤ M)
    (j : Fin M) :
    ∫ t, (bracketUp ν M hM j t - bracketLow ν M hM j t) ∂ν ≤ 1 / (M : ℝ) := by
  obtain ⟨S, hSmeas, hSwidth, hSpt⟩ := exists_bracket_diff_indicator ν M hM j
  have hintegrable : Integrable (fun t => bracketUp ν M hM j t - bracketLow ν M hM j t) ν :=
    (integrable_bracketUp ν M hM j).sub (integrable_bracketLow ν M hM j)
  have hind_int : Integrable (S.indicator (fun _ => (1:ℝ))) ν :=
    (integrable_const 1).indicator hSmeas
  calc ∫ t, (bracketUp ν M hM j t - bracketLow ν M hM j t) ∂ν
      ≤ ∫ t, S.indicator (fun _ => (1:ℝ)) t ∂ν := integral_mono hintegrable hind_int hSpt
    _ = ν.real S := integral_indicator_one hSmeas
    _ ≤ 1 / (M : ℝ) := hSwidth
