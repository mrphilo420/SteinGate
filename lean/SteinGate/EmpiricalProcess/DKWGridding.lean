/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Sup-norm DKW via quantile gridding — the sup-norm extension, kernel-proved

`Bretagnolle.lean` closed the **pointwise** iid Hoeffding/DKW step and left the
sup-norm extension `P(‖F_n − F‖∞ > λ) ≤ C exp(−cλ²)` as "the external residual
(Hungarian construction or dyadic gridding argument, neither in Mathlib)".
This file kernel-proves the **gridding half** of that residual: a genuine
sup-norm exponential DKW bound obtained from the pointwise two-sided Hoeffding
bound by a quantile grid and a union bound.

## The chain

1. `abs_sub_lt_of_grid` — **deterministic sandwich**: if `F, G` are monotone
   `[0,1]`-valued functions, the grid `q 1, …, q m` has `F`-mesh `≤ δ`
   (including the two end cells), and every grid deviation satisfies
   `|G (q k) − F (q k)| < D`, then `|G x − F x| < D + δ` for EVERY `x ∈ ℝ`.
   Monotonicity localizes the supremum to the grid; no measurability, no
   probability.
2. `measureReal_exists_abs_ecdf_sub_cdf_ge_le` — **union bound**: for an iid
   sample with CDF `F` and any grid with `F`-mesh `≤ δ < ε`,
   `P(∃ x, ε ≤ |F_n(x) − F(x)|) ≤ m · 2 exp(−2n(ε − δ)²)`.
   Each grid point is one instance of the two-sided Hoeffding bound
   `measure_abs_sum_range_ge_le_of_iIndepFun_bounded` (range-length `1`
   indicators); the event is an arbitrary (possibly non-measurable) set,
   handled by outer-measure monotonicity — no measurable-selection argument
   is needed.
3. `measureReal_exists_abs_ecdf_sub_cdf_ge_le_of_continuous` — **quantile
   grid**: for continuous `F` the grid `F (q k) = k/(m+1)` exists by the
   intermediate value theorem (the tail limits of the CDF are
   `tendsto_measure_Iic_atBot/atTop`), giving mesh `δ = 1/(m+1)` and the
   self-contained bound `P(∃ x, ε ≤ |F_n(x) − F(x)|) ≤ 2m exp(−2n(ε − 1/(m+1))²)`.
4. `measureReal_exists_abs_ecdf_sub_cdf_ge_le_of_continuous'` — **headline
   form**: choosing the grid fine enough (`2 ≤ ε(m+1)`, i.e. mesh `≤ ε/2`)
   gives `P(∃ x, ε ≤ |F_n(x) − F(x)|) ≤ 2m exp(−nε²/2)` — the classical
   pre-Massart sup-norm DKW shape (Dvoretzky–Kiefer–Wolfowitz 1956 up to the
   ε-dependent constant `2m ≈ 4/ε`).

## Honest scope boundary (single-scale gridding, NOT the sharp constant)

This is the **single-scale gridding argument** (Shorack–Wellner 1986 Ch. 26;
Sen 2022, *A Gentle Introduction to Empirical Process Theory*, §finite-class
bounds; Dehling–Mikosch–Sørensen 2002 for the dependent-data analogues).  It
yields `C(ε) exp(−nε²/2)` with `C(ε) = 2⌈2/ε⌉`-ish — an honest sup-norm
exponential bound, sufficient for Glivenko–Cantelli rates, Borel–Cantelli
summability, and every `InfoSchedule` consumer that tolerates an ε-dependent
constant.  It is **not** the sharp `2 exp(−2nε²)` of Massart (1990): that
requires the Bretagnolle–Massart (1989) Hungarian construction or the full
dyadic/chaining refinement with scale-dependent levels, which remain the
(now strictly smaller) external residual.  The `BretagnolleConstant`
interface of `InfoWeightedDKW.lean` is unchanged: users who need the sharp
constant still discharge it externally; users who only need *a* sup-norm
exponential bound can now cite this file instead of any external source.

**References.** Dvoretzky–Kiefer–Wolfowitz (1956), Ann. Math. Statist. 27,
642–669; Massart (1990), Ann. Probab. 18, 1269–1283; Shorack & Wellner
(1986), *Empirical Processes with Applications to Statistics*, Ch. 26;
B. Sen (2022), lecture notes; Dehling, Mikosch & Sørensen (2002),
*Empirical Process Techniques for Dependent Data*, Birkhäuser.
-/
import Mathlib
import SteinGate.Compatibility
import SteinGate.EmpiricalProcess.Bretagnolle

namespace SteinGate

open Real Filter Topology MeasureTheory Finset ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ## Step 1: the deterministic grid sandwich -/

/-- **Deterministic grid sandwich.**  *Let `F, G : ℝ → ℝ` be monotone with
values in `[0, 1]`, let `q 1, …, q m` (`m ≥ 1`) be grid points whose `F`-mesh
is at most `δ` — `F (q 1) ≤ δ`, `1 − F (q m) ≤ δ`, and
`F (q (k+1)) − F (q k) ≤ δ` inside — and suppose every grid deviation is
strictly below `D`: `|G (q k) − F (q k)| < D`.  Then `|G x − F x| < D + δ`
for every `x : ℝ`.*

No ordering hypothesis on `q` is needed: locating `x` uses only the
comparisons `q k ≤ x` themselves.  The strict form is what the union bound
in Step 2 consumes (the complement of the grid event gives strict pointwise
bounds). -/
lemma abs_sub_lt_of_grid {F G : ℝ → ℝ} (hFmono : Monotone F) (hGmono : Monotone G)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1)
    (hG0 : ∀ x, 0 ≤ G x) (hG1 : ∀ x, G x ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) (q : ℕ → ℝ) {δ D : ℝ}
    (h_first : F (q 1) ≤ δ) (h_last : 1 - F (q m) ≤ δ)
    (h_mesh : ∀ k, 1 ≤ k → k < m → F (q (k + 1)) - F (q k) ≤ δ)
    (hD : ∀ k, 1 ≤ k → k ≤ m → |G (q k) - F (q k)| < D) (x : ℝ) :
    |G x - F x| < D + δ := by
  have hD0 : 0 < D := lt_of_le_of_lt (abs_nonneg _) (hD 1 le_rfl hm)
  rw [abs_sub_lt_iff]
  by_cases hx1 : x < q 1
  · -- Left tail: `x` below the whole grid.
    have hGx : G x ≤ G (q 1) := hGmono hx1.le
    have hFx : F x ≤ F (q 1) := hFmono hx1.le
    have h1 : G (q 1) - F (q 1) < D := (abs_sub_lt_iff.mp (hD 1 le_rfl hm)).1
    constructor
    · -- `G x − F x ≤ (G(q 1) − F(q 1)) + F(q 1) < D + δ`
      have := hF0 x
      linarith
    · -- `F x − G x ≤ F(q 1) − 0 ≤ δ < D + δ`
      have := hG0 x
      linarith
  · push Not at hx1
    by_cases hxm : q m ≤ x
    · -- Right tail: `x` above the whole grid.
      have hGx : G (q m) ≤ G x := hGmono hxm
      have hFx : F (q m) ≤ F x := hFmono hxm
      have h1 : F (q m) - G (q m) < D := (abs_sub_lt_iff.mp (hD m hm le_rfl)).2
      constructor
      · -- `G x − F x ≤ 1 − F(q m) ≤ δ < D + δ`
        have := hG1 x
        linarith
      · -- `F x − G x ≤ (1 − F(q m)) + (F(q m) − G(q m)) < δ + D`
        have := hF1 x
        linarith
    · -- Interior: locate the cell `q k ≤ x < q (k+1)`.
      push Not at hxm
      set K := (Finset.Icc 1 m).filter (fun k => q k ≤ x) with hK
      have hKne : K.Nonempty :=
        ⟨1, by simp [hK, Finset.mem_filter, Finset.mem_Icc, hm, hx1]⟩
      set k := K.max' hKne with hk
      have hkmem : k ∈ K := K.max'_mem hKne
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkmem).1).1
      have hkm : k ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkmem).1).2
      have hqkx : q k ≤ x := (Finset.mem_filter.mp hkmem).2
      have hklt : k < m := by
        rcases lt_or_eq_of_le hkm with h | h
        · exact h
        · exact absurd (h ▸ hqkx) (not_le.mpr hxm)
      have hxk1 : x < q (k + 1) := by
        by_contra h
        push Not at h
        have hmem : k + 1 ∈ K := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h⟩
        have := K.le_max' _ hmem
        omega
      have hGx₁ : G x ≤ G (q (k + 1)) := hGmono hxk1.le
      have hGx₂ : G (q k) ≤ G x := hGmono hqkx
      have hFx₁ : F x ≤ F (q (k + 1)) := hFmono hxk1.le
      have hFx₂ : F (q k) ≤ F x := hFmono hqkx
      have hmesh := h_mesh k hk1 hklt
      constructor
      · -- `G x − F x ≤ (G(q(k+1)) − F(q(k+1))) + (F(q(k+1)) − F(q k)) < D + δ`
        have h1 : G (q (k + 1)) - F (q (k + 1)) < D :=
          (abs_sub_lt_iff.mp (hD (k + 1) (by omega) (by omega))).1
        linarith
      · -- `F x − G x ≤ (F(q(k+1)) − F(q k)) + (F(q k) − G(q k)) < δ + D`
        have h1 : F (q k) - G (q k) < D :=
          (abs_sub_lt_iff.mp (hD k hk1 hkm)).2
        linarith

/-! ## Step 2: the union bound over the grid -/

/-- The empirical CDF of the sample `X 0, …, X (n-1)` at `x`. -/
noncomputable def ecdf (X : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, if X i ω ≤ x then (1 : ℝ) else 0

omit [MeasurableSpace Ω] in
lemma ecdf_nonneg (X : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) : 0 ≤ ecdf X n x ω :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity)

omit [MeasurableSpace Ω] in
lemma ecdf_le_one (X : ℕ → Ω → ℝ) (n : ℕ) (x : ℝ) (ω : Ω) : ecdf X n x ω ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [ecdf, h]
  · have hsum : ∑ i ∈ Finset.range n, (if X i ω ≤ x then (1 : ℝ) else 0) ≤ n := by
      calc ∑ i ∈ Finset.range n, (if X i ω ≤ x then (1 : ℝ) else 0)
          ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => by split <;> norm_num
        _ = n := by simp
    have hn : (0 : ℝ) < n := by exact_mod_cast h
    calc ecdf X n x ω ≤ (n : ℝ)⁻¹ * n :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ hn.ne'

omit [MeasurableSpace Ω] in
lemma ecdf_monotone (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Monotone fun x => ecdf X n x ω := by
  intro x y hxy
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  by_cases h : X i ω ≤ x
  · simp [h, h.trans hxy]
  · simp only [h, ite_false]
    positivity

omit [MeasurableSpace Ω] in
/-- **Event inclusion for the grid reduction.**  *The (possibly
non-measurable) sup-deviation event is contained in the finite union of
grid-deviation events at threshold `ε − δ`.*  On the complement of the
union every grid deviation is `< ε − δ`, so the deterministic sandwich
`abs_sub_lt_of_grid` forces `|F_n(x) − F(x)| < ε` for all `x`.  This is
the probabilistic-input-agnostic half of the gridding argument: both the
iid Hoeffding route (this file) and the mixing Chebyshev route
(`MixingGC.lean`) consume it. -/
lemma exists_dev_subset_biUnion_grid
    {X : ℕ → Ω → ℝ} {F : ℝ → ℝ} (hFmono : Monotone F)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) (q : ℕ → ℝ) {δ : ℝ}
    (h_first : F (q 1) ≤ δ) (h_last : 1 - F (q m) ≤ δ)
    (h_mesh : ∀ k, 1 ≤ k → k < m → F (q (k + 1)) - F (q k) ≤ δ)
    (n : ℕ) {ε : ℝ} :
    {ω | ∃ x : ℝ, ε ≤ |ecdf X n x ω - F x|} ⊆
      ⋃ k ∈ Finset.Icc 1 m, {ω | ε - δ ≤ |ecdf X n (q k) ω - F (q k)|} := by
  intro ω hω
  obtain ⟨x₀, hx₀⟩ := hω
  by_contra hnot
  simp only [Set.mem_iUnion, not_exists] at hnot
  have hdev : ∀ k, 1 ≤ k → k ≤ m → |ecdf X n (q k) ω - F (q k)| < ε - δ := by
    intro k hk1 hkm
    by_contra h
    push Not at h
    exact hnot k (Finset.mem_Icc.mpr ⟨hk1, hkm⟩) h
  have := abs_sub_lt_of_grid hFmono (ecdf_monotone X n ω) hF0 hF1
    (fun x => ecdf_nonneg X n x ω) (fun x => ecdf_le_one X n x ω)
    hm q h_first h_last h_mesh hdev x₀
  linarith

/-- **Sup-norm DKW over an arbitrary grid (kernel-proved).**  *Let
`X 0, X 1, …` be iid (independent and identically distributed) with CDF
`F x = P(X 0 ≤ x)`, and let `q 1, …, q m` (`m ≥ 1`) be grid points whose
`F`-mesh is at most `δ`.  Then for every `ε > δ` and every sample size `n`,*

`P(∃ x, ε ≤ |F_n(x) − F(x)|) ≤ m · 2 exp(−2n(ε − δ)²)`.

*Proof.*  On the complement of the union of the grid events
`{ε − δ ≤ |F_n(q k) − F(q k)|}`, every grid deviation is `< ε − δ`, so the
deterministic sandwich `abs_sub_lt_of_grid` forces `|F_n(x) − F(x)| < ε` for
all `x` — hence the (possibly non-measurable) sup-event is contained in the
finite union, and outer-measure monotonicity plus
`measureReal_biUnion_finset_le` reduce everything to `m` instances of the
two-sided Hoeffding bound `measure_abs_sum_range_ge_le_of_iIndepFun_bounded`
for the `[0,1]`-valued indicator sequences `𝟙{X i ≤ q k}`. -/
theorem measureReal_exists_abs_ecdf_sub_cdf_ge_le
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) [IsProbabilityMeasure P]
    {F : ℝ → ℝ} (hF : ∀ x, F x = P.real {ω | X 0 ω ≤ x})
    {m : ℕ} (hm : 1 ≤ m) (q : ℕ → ℝ) {δ : ℝ}
    (h_first : F (q 1) ≤ δ) (h_last : 1 - F (q m) ≤ δ)
    (h_mesh : ∀ k, 1 ≤ k → k < m → F (q (k + 1)) - F (q k) ≤ δ)
    (n : ℕ) {ε : ℝ} (hδε : δ < ε) :
    P.real {ω | ∃ x : ℝ, ε ≤ |ecdf X n x ω - F x|} ≤
      m * (2 * exp (-2 * n * (ε - δ) ^ 2)) := by
  -- CDF facts used by the sandwich.
  have hFmono : Monotone F := by
    intro x y hxy
    rw [hF x, hF y]
    exact measureReal_mono (fun ω (h : X 0 ω ≤ x) => h.trans hxy)
  have hF0 : ∀ x, 0 ≤ F x := fun x => by rw [hF x]; exact measureReal_nonneg
  have hF1 : ∀ x, F x ≤ 1 := fun x => by
    rw [hF x]
    exact (measureReal_mono (Set.subset_univ _)).trans (by simp)
  -- Trivial case `n = 0`: the bound is `≥ 2`, the probability is `≤ 1`.
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hle1 : P.real {ω | ∃ x : ℝ, ε ≤ |ecdf X n x ω - F x|} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans (by simp)
    have : (1 : ℝ) ≤ m * (2 * exp (-2 * n * (ε - δ) ^ 2)) := by
      rw [hn]
      push_cast
      rw [show (-2 : ℝ) * 0 * (ε - δ) ^ 2 = 0 by ring, exp_zero]
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    linarith
  -- The grid events.
  set E : ℕ → Set Ω := fun k => {ω | ε - δ ≤ |ecdf X n (q k) ω - F (q k)|} with hE
  -- Event inclusion via the deterministic sandwich.
  have hincl : {ω | ∃ x : ℝ, ε ≤ |ecdf X n x ω - F x|} ⊆
      ⋃ k ∈ Finset.Icc 1 m, E k :=
    exists_dev_subset_biUnion_grid hFmono hF0 hF1 hm q h_first h_last h_mesh n
  refine (measureReal_mono hincl (measure_ne_top P _)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  -- Each grid point: the two-sided Hoeffding bound for the indicator sequence.
  have hpoint : ∀ k ∈ Finset.Icc 1 m,
      P.real (E k) ≤ 2 * exp (-2 * n * (ε - δ) ^ 2) := by
    intro k _
    set c := q k with hc
    -- The indicator sequence at level `c`.
    set Y : ℕ → Ω → ℝ := fun i ω => if X i ω ≤ c then 1 else 0 with hY
    have hg : Measurable fun v : ℝ => if v ≤ c then (1 : ℝ) else 0 :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    have hY_indep : iIndepFun Y P :=
      h_indep.comp (fun _ : ℕ => fun v : ℝ => if v ≤ c then (1 : ℝ) else 0)
        fun _ => hg
    have hY_meas : ∀ i, AEMeasurable (Y i) P :=
      fun i => (hg.comp (hX i)).aemeasurable
    have hY_bdd : ∀ i < n, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1 := by
      intro i _
      filter_upwards with ω
      by_cases h : X i ω ≤ c <;> simp [hY, h]
    have hY_mean : ∀ i < n, ∫ ω, Y i ω ∂P = ∫ ω, Y 0 ω ∂P := by
      intro i _
      exact ((hident i).comp hg).integral_eq
    -- The common mean is `F c`.
    have hmean0 : ∫ ω, Y 0 ω ∂P = F c := by
      have hset : MeasurableSet {ω | X 0 ω ≤ c} := hX 0 measurableSet_Iic
      have : (fun ω => Y 0 ω) = {ω | X 0 ω ≤ c}.indicator (fun _ => (1 : ℝ)) := by
        funext ω
        by_cases h : X 0 ω ≤ c <;> simp [hY, h]
      rw [this, hF c]
      exact integral_indicator_one hset
    -- Rescale the event to the sum form.
    have hεδ : (0 : ℝ) ≤ (n : ℝ) * (ε - δ) := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have htail := measure_abs_sum_range_ge_le_of_iIndepFun_bounded
      hY_indep hY_meas zero_le_one n hY_bdd hY_mean hεδ
    -- Identify the event sets.
    have hEeq : E k = {ω | (n : ℝ) * (ε - δ) ≤
        |∑ i ∈ Finset.range n, (Y i ω - ∫ ω', Y 0 ω' ∂P)|} := by
      ext ω
      simp only [hE, Set.mem_ofPred_eq, hmean0]
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have hsum : ∑ i ∈ Finset.range n, (Y i ω - F c)
          = (n : ℝ) * (ecdf X n c ω - F c) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ecdf]
        field_simp
        ring
      rw [hsum, abs_mul, abs_of_pos hnpos]
      constructor
      · intro h
        exact mul_le_mul_of_nonneg_left h hnpos.le
      · intro h
        exact le_of_mul_le_mul_left h hnpos
    rw [hEeq]
    refine htail.trans ?_
    -- Exponent algebra: `(n(ε−δ))² / (n·1²/2) = 2n(ε−δ)²`.
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hexp : -((n : ℝ) * (ε - δ)) ^ 2 / ((n : ℝ) * (1 - 0) ^ 2 / 2)
        = -2 * n * (ε - δ) ^ 2 := by
      field_simp
      ring
    rw [hexp]
  refine (Finset.sum_le_sum hpoint).trans ?_
  rw [Finset.sum_const, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul]
  exact le_rfl

/-! ## Step 3: the quantile grid for continuous CDFs -/

/-- **Quantile existence for a continuous CDF.**  *If `F` is a continuous CDF
(monotone, with the measure-theoretic tail limits), then every `p ∈ (0, 1)`
is attained: `∃ x, F x = p`.*  Intermediate value theorem between a point
where `F < p` (from `tendsto_measure_Iic_atBot`) and a point where `F > p`
(from `tendsto_measure_Iic_atTop`). -/
lemma exists_cdf_eq {X₀ : Ω → ℝ} (hX₀ : Measurable X₀) [IsProbabilityMeasure P]
    {F : ℝ → ℝ} (hF : ∀ x, F x = P.real {ω | X₀ ω ≤ x}) (hFcont : Continuous F)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : ∃ x, F x = p := by
  -- `F` IS the mathlib CDF of the pushforward law, so monotonicity and both
  -- tail limits come from the `ProbabilityTheory.cdf` API.
  set ν : Measure ℝ := P.map X₀ with hν
  have hprob : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map hX₀.aemeasurable
  have hFcdf : F = cdf ν := by
    funext x
    rw [hF x, cdf_eq_real, measureReal_def, measureReal_def, hν,
      Measure.map_apply hX₀ measurableSet_Iic]
    rfl
  have hFmono : Monotone F := hFcdf ▸ monotone_cdf ν
  have htop : Tendsto F atTop (𝓝 1) := hFcdf ▸ tendsto_cdf_atTop ν
  have hbot : Tendsto F atBot (𝓝 0) := hFcdf ▸ tendsto_cdf_atBot ν
  obtain ⟨a, ha⟩ := (hbot.eventually (gt_mem_nhds hp0)).exists
  obtain ⟨b, hb⟩ := (htop.eventually (lt_mem_nhds hp1)).exists
  have hab : a ≤ b := by
    by_contra h
    push Not at h
    exact absurd ((hFmono h.le).trans_lt ha) (not_lt.mpr hb.le)
  have hp : p ∈ Set.Icc (F a) (F b) := ⟨ha.le, hb.le⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hFcont.continuousOn hp
  exact ⟨x, hx⟩

/-- **Sup-norm DKW for continuous CDFs (kernel-proved, quantile grid).**
*For an iid sample with continuous CDF `F` and any `m ≥ 1`,
`ε > 1/(m+1)`:*

`P(∃ x, ε ≤ |F_n(x) − F(x)|) ≤ m · 2 exp(−2n(ε − 1/(m+1))²)`.

The grid is the `k/(m+1)`-quantile grid (`k = 1, …, m`), which exists by
`exists_cdf_eq`; its `F`-mesh is exactly `1/(m+1)`. -/
theorem measureReal_exists_abs_ecdf_sub_cdf_ge_le_of_continuous
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) [IsProbabilityMeasure P]
    {F : ℝ → ℝ} (hF : ∀ x, F x = P.real {ω | X 0 ω ≤ x}) (hFcont : Continuous F)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {ε : ℝ} (hδε : 1 / ((m : ℝ) + 1) < ε) :
    P.real {ω | ∃ x : ℝ, ε ≤ |ecdf X n x ω - F x|} ≤
      m * (2 * exp (-2 * n * (ε - 1 / ((m : ℝ) + 1)) ^ 2)) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  -- The quantile grid.
  have hquant : ∀ k : ℕ, 1 ≤ k → k ≤ m → ∃ x, F x = (k : ℝ) / ((m : ℝ) + 1) := by
    intro k hk1 hkm
    refine exists_cdf_eq (hX 0) hF hFcont ?_ ?_
    · have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      positivity
    · rw [div_lt_one hm1]
      have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
      linarith
  choose! q hq using hquant
  refine measureReal_exists_abs_ecdf_sub_cdf_ge_le h_indep hX hident hF hm q
    ?_ ?_ ?_ n hδε
  · rw [hq 1 le_rfl hm]
    norm_num
  · rw [hq m hm le_rfl]
    have h1 : (m : ℝ) / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) = 1 := by field_simp
    linarith
  · intro k hk1 hkm
    rw [hq (k + 1) (by omega) (by omega), hq k hk1 (by omega)]
    push_cast
    rw [div_sub_div_same]
    ring_nf
    exact le_rfl

/-- **Headline sup-norm DKW shape.**  *For an iid sample with continuous CDF
`F`, any `ε > 0`, and any grid size `m ≥ 1` fine enough that the mesh is at
most `ε/2` (i.e. `2 ≤ ε·(m+1)`):*

`P(∃ x, ε ≤ |F_n(x) − F(x)|) ≤ 2m exp(−nε²/2)`.

With `m = ⌈2/ε⌉` this is the classical pre-Massart sup-norm DKW bound
`C(ε) exp(−nε²/2)`; the sharp constant `2 exp(−2nε²)` (Massart 1990) remains
the external residual. -/
theorem measureReal_exists_abs_ecdf_sub_cdf_ge_le_of_continuous'
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, Measurable (X i))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) [IsProbabilityMeasure P]
    {F : ℝ → ℝ} (hF : ∀ x, F x = P.real {ω | X 0 ω ≤ x}) (hFcont : Continuous F)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hmesh : 2 ≤ ε * ((m : ℝ) + 1)) :
    P.real {ω | ∃ x : ℝ, ε ≤ |ecdf X n x ω - F x|} ≤
      2 * m * exp (-(n : ℝ) * ε ^ 2 / 2) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hδ : 1 / ((m : ℝ) + 1) ≤ ε / 2 := by
    have h1 : (1 / ((m : ℝ) + 1)) * ((m : ℝ) + 1) = 1 := by field_simp
    nlinarith [h1, hmesh, hm1]
  have hδε : 1 / ((m : ℝ) + 1) < ε := lt_of_le_of_lt hδ (by linarith)
  refine (measureReal_exists_abs_ecdf_sub_cdf_ge_le_of_continuous
    h_indep hX hident hF hFcont hm n hδε).trans ?_
  have hexp : exp (-2 * n * (ε - 1 / ((m : ℝ) + 1)) ^ 2)
      ≤ exp (-(n : ℝ) * ε ^ 2 / 2) := by
    apply exp_le_exp.mpr
    have h1 : ε / 2 ≤ ε - 1 / ((m : ℝ) + 1) := by linarith
    have h2 : (ε / 2) ^ 2 ≤ (ε - 1 / ((m : ℝ) + 1)) ^ 2 := by
      apply sq_le_sq' <;> nlinarith
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  calc (m : ℝ) * (2 * exp (-2 * n * (ε - 1 / ((m : ℝ) + 1)) ^ 2))
      ≤ (m : ℝ) * (2 * exp (-(n : ℝ) * ε ^ 2 / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
        linarith
    _ = 2 * m * exp (-(n : ℝ) * ε ^ 2 / 2) := by ring

end SteinGate
