/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Tensor bracket construction for the corner-indicator class

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, unconditional consistency
(`CvMConsistencyFull.lean` prerequisite). Builds the finite `ε`-bracket cover of the class
`{cvmInd j : j ∈ CvMIndex d}` (all corners, all evaluation points, simultaneously) that
`glivenkoCantelli_of_bracketing` (`lean/SteinGate/EmpiricalProcess/Entropy.lean`) needs, for an
*arbitrary* sampling law `P` on `Fin d → ℝ` (no independence across coordinates assumed —
consistency concerns an arbitrary alternative).

**Route.**

1. `cornerLe_iff_reflectCoord_le` (already proved in `GeneralDCvMReflectionInvariance.lean`)
   rewrites `cvmInd j a` as a *product* of `d` per-coordinate `{0,1}`-valued factors
   `if reflectCoord j.1 a k ≤ reflectCoord j.1 j.pt k then 1 else 0`.
2. For each corner `c` and coordinate `k`, the pushforward marginal
   `cornerMarginal P c k := P.map (reflectCoord c · k)` lets `CvMQuantileGrid.lean`'s
   `bracketLow`/`bracketUp` family be reused *unchanged* — no second "reflected" bracket
   theory is built.
3. Tensoring the `d` per-coordinate brackets (indexed by `κ : Fin d → Fin M`) gives a
   product bracket for `cvmInd j`, for every `(c, κ) ∈ Corner d × (Fin d → Fin M)`.
4. **No claim that the per-coordinate brackets are pointwise ordered is used or needed**
   (per-coordinate bracket endpoints can disagree in order at a single degenerate point
   when `P` has an atom exactly at a grid boundary). Instead, boundedness in `{0,1}` alone
   gives the product-difference bound `∏u_k − ∏ℓ_k ≤ Σ_k ind_k` whenever `u_k − ℓ_k ≤ ind_k`
   pointwise (`prod_sub_prod_le_sum_of_zero_one`), which is exactly what
   `exists_bracket_diff_indicator` supplies per coordinate. Integrating termwise through
   each coordinate's own pushforward marginal (no product-measure/independence structure
   needed) gives total width `≤ d/M`.
5. Choosing `M := d⌈1/ε⌉` (any `M ≥ d/ε`) and transporting the finite index type
   `Corner d × (Fin d → Fin M)` to `Fin m` via `Fintype.equivFin` assembles the certificate
   `glivenkoCantelli_of_bracketing`'s `hbrack` hypothesis needs.
-/
import Mathlib
import SteinGate.Compatibility
import SteinGate.CvM.CvMQuantileGrid
import SteinGate.CvM.GeneralDCvMReflectionInvariance
import SteinGate.CvM.GeneralDCvMProcessProjectiveFamily

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter SteinGate

variable {d : ℕ}

/-! ### Generic `{0,1}`-valued product-difference bound (no ordering assumed) -/

private theorem prod_zero_one_of_forall {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, f i = 0 ∨ f i = 1) : (∏ i, f i) = 0 ∨ (∏ i, f i) = 1 := by
  by_cases h : ∀ i, f i = 1
  · right; exact Finset.prod_eq_one (fun i _ => h i)
  · left
    push Not at h
    obtain ⟨i0, hi0⟩ := h
    have hz : f i0 = 0 := (hf i0).resolve_right hi0
    exact Finset.prod_eq_zero (Finset.mem_univ i0) hz

private theorem eq_one_of_prod_eq_one {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, f i = 0 ∨ f i = 1) (hprod : (∏ i, f i) = 1) (i0 : ι) : f i0 = 1 := by
  by_contra h
  have hz : f i0 = 0 := (hf i0).resolve_right h
  have hz0 : (∏ i, f i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i0) hz
  rw [hz0] at hprod
  norm_num at hprod

/-- **Product-difference bound for `{0,1}`-valued families, without any ordering
assumption.** If `u i, ℓ i ∈ {0,1}` and `u i − ℓ i ≤ ind i` pointwise (with `ind ≥ 0`), then
`∏ u − ∏ ℓ ≤ Σ ind`. The proof exploits `{0,1}`-valuedness directly (case on whether the
products are `0` or `1`) rather than the usual telescoping-difference induction, which would
need `ℓ i ≤ u i` pointwise — a fact that can genuinely fail at an isolated point for our
brackets when the underlying measure has an atom at a grid boundary. -/
theorem prod_sub_prod_le_sum_of_zero_one {ι : Type*} [Fintype ι] (u ℓ ind : ι → ℝ)
    (hu : ∀ i, u i = 0 ∨ u i = 1) (hℓ : ∀ i, ℓ i = 0 ∨ ℓ i = 1) (hind : ∀ i, 0 ≤ ind i)
    (hbound : ∀ i, u i - ℓ i ≤ ind i) :
    ∏ i, u i - ∏ i, ℓ i ≤ ∑ i, ind i := by
  have hℓnn : 0 ≤ ∏ i, ℓ i :=
    Finset.prod_nonneg (fun i _ => (hℓ i).elim (fun h => h.ge) (fun h => h ▸ zero_le_one))
  have hindnn : 0 ≤ ∑ i, ind i := Finset.sum_nonneg (fun i _ => hind i)
  rcases prod_zero_one_of_forall hu with hu0 | hu1
  · rw [hu0]; linarith
  · rcases prod_zero_one_of_forall hℓ with hℓ0 | hℓ1
    · obtain ⟨i0, hi0⟩ : ∃ i, ℓ i = 0 := by
        by_contra h
        push Not at h
        have hall : ∀ i, ℓ i = 1 := fun i => (hℓ i).resolve_left (h i)
        have := Finset.prod_eq_one (s := Finset.univ) (fun i _ => hall i)
        rw [hℓ0] at this
        norm_num at this
      have hui0 : u i0 = 1 := eq_one_of_prod_eq_one hu hu1 i0
      have hb := hbound i0
      rw [hui0, hi0] at hb
      have hind1 : (1 : ℝ) ≤ ind i0 := by linarith [hb]
      have hsum_ge : ind i0 ≤ ∑ i, ind i := Finset.single_le_sum (fun i _ => hind i) (Finset.mem_univ i0)
      rw [hu1, hℓ0]
      linarith
    · rw [hu1, hℓ1]; linarith

/-! ### `cvmInd` as a product of per-coordinate reflected indicators -/

private theorem prod_ite_eq_ite_forall {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    ∏ i, (if P i then (1 : ℝ) else 0) = if (∀ i, P i) then 1 else 0 := by
  by_cases h : ∀ i, P i
  · rw [ite_eq_left h]; exact Finset.prod_eq_one (fun i _ => ite_eq_left (h i))
  · rw [ite_eq_right h]
    obtain ⟨i0, hi0⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (ite_eq_right hi0)

/-- **`cvmInd j` as a product of `d` per-coordinate `{0,1}`-valued reflected-comparison
factors.** -/
theorem cvmInd_eq_prod (j : CvMIndex d) (a : Fin d → ℝ) :
    cvmInd j a
      = ∏ k : Fin d, (if reflectCoord j.1 a k ≤ reflectCoord j.1 j.pt k then (1 : ℝ) else 0) := by
  unfold cvmInd
  rw [show (if cornerLe j.1 a j.pt then (1 : ℝ) else 0)
      = (if (∀ k, reflectCoord j.1 a k ≤ reflectCoord j.1 j.pt k) then (1 : ℝ) else 0) from
    if_congr (cornerLe_iff_reflectCoord_le j.1 a j.pt) rfl rfl]
  simp [prod_ite_eq_ite_forall]

theorem cvmInd_factor_eq_zero_or_one (j : CvMIndex d) (a : Fin d → ℝ) (k : Fin d) :
    (if reflectCoord j.1 a k ≤ reflectCoord j.1 j.pt k then (1 : ℝ) else 0) = 0
      ∨ (if reflectCoord j.1 a k ≤ reflectCoord j.1 j.pt k then (1 : ℝ) else 0) = 1 := by
  split_ifs <;> simp

/-! ### Per-coordinate pushforward marginals -/

theorem measurable_reflectCoord (c : Corner d) (k : Fin d) :
    Measurable (fun a : Fin d → ℝ => reflectCoord c a k) := by
  unfold reflectCoord
  rcases Bool.eq_false_or_eq_true (c k) with h | h <;>
    simp only [h, Bool.false_eq_true, ite_true, ite_false] <;> fun_prop

/-- The pushforward law of the `c`-reflected `k`-th coordinate under `P`. -/
noncomputable def cornerMarginal (P : Measure (Fin d → ℝ)) (c : Corner d) (k : Fin d) :
    Measure ℝ :=
  P.map (fun a => reflectCoord c a k)

instance cornerMarginal_isProbabilityMeasure (P : Measure (Fin d → ℝ))
    [IsProbabilityMeasure P] (c : Corner d) (k : Fin d) :
    IsProbabilityMeasure (cornerMarginal P c k) :=
  Measure.isProbabilityMeasure_map (measurable_reflectCoord c k).aemeasurable

theorem reflectCoord_mem_Icc {c : Corner d} {x : Fin d → ℝ} {k : Fin d}
    (hx : x k ∈ Set.Icc (0 : ℝ) 1) : reflectCoord c x k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold reflectCoord
  rcases Bool.eq_false_or_eq_true (c k) with h | h <;>
    simp only [h, Bool.false_eq_true, ite_true, ite_false]
  · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · exact hx

/-! ### Tensor brackets -/

/-- The tensor lower endpoint at corner `c`, grid choice `κ : Fin d → Fin M`: the product,
over coordinates, of the per-coordinate `bracketLow` against the corresponding pushforward
marginal. -/
noncomputable def tensorLow (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] (M : ℕ)
    (hM : 2 ≤ M) (c : Corner d) (κ : Fin d → Fin M) : (Fin d → ℝ) → ℝ :=
  fun a => ∏ k : Fin d, bracketLow (cornerMarginal P c k) M hM (κ k) (reflectCoord c a k)

/-- The tensor upper endpoint, analogous to `tensorLow`. -/
noncomputable def tensorUp (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] (M : ℕ)
    (hM : 2 ≤ M) (c : Corner d) (κ : Fin d → Fin M) : (Fin d → ℝ) → ℝ :=
  fun a => ∏ k : Fin d, bracketUp (cornerMarginal P c k) M hM (κ k) (reflectCoord c a k)

theorem measurable_tensorLow (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] (M : ℕ)
    (hM : 2 ≤ M) (c : Corner d) (κ : Fin d → Fin M) : Measurable (tensorLow P M hM c κ) :=
  Finset.univ.measurable_prod (fun k _ =>
    (measurable_bracketLow (cornerMarginal P c k) M hM (κ k)).comp (measurable_reflectCoord c k))

theorem measurable_tensorUp (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] (M : ℕ)
    (hM : 2 ≤ M) (c : Corner d) (κ : Fin d → Fin M) : Measurable (tensorUp P M hM c κ) :=
  Finset.univ.measurable_prod (fun k _ =>
    (measurable_bracketUp (cornerMarginal P c k) M hM (κ k)).comp (measurable_reflectCoord c k))

theorem tensorLow_eq_zero_or_one (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] (M : ℕ)
    (hM : 2 ≤ M) (c : Corner d) (κ : Fin d → Fin M) (a : Fin d → ℝ) :
    tensorLow P M hM c κ a = 0 ∨ tensorLow P M hM c κ a = 1 :=
  prod_zero_one_of_forall (fun k => bracketLow_eq_zero_or_one (cornerMarginal P c k) M hM
    (κ k) (reflectCoord c a k))

theorem tensorUp_eq_zero_or_one (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] (M : ℕ)
    (hM : 2 ≤ M) (c : Corner d) (κ : Fin d → Fin M) (a : Fin d → ℝ) :
    tensorUp P M hM c κ a = 0 ∨ tensorUp P M hM c κ a = 1 :=
  prod_zero_one_of_forall (fun k => bracketUp_eq_zero_or_one (cornerMarginal P c k) M hM
    (κ k) (reflectCoord c a k))

theorem integrable_tensorLow (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] (M : ℕ)
    (hM : 2 ≤ M) (c : Corner d) (κ : Fin d → Fin M) : Integrable (tensorLow P M hM c κ) P := by
  apply Integrable.of_bound (measurable_tensorLow P M hM c κ).aestronglyMeasurable 1
  filter_upwards with a
  rcases tensorLow_eq_zero_or_one P M hM c κ a with h | h <;> simp [h]

theorem integrable_tensorUp (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] (M : ℕ)
    (hM : 2 ≤ M) (c : Corner d) (κ : Fin d → Fin M) : Integrable (tensorUp P M hM c κ) P := by
  apply Integrable.of_bound (measurable_tensorUp P M hM c κ).aestronglyMeasurable 1
  filter_upwards with a
  rcases tensorUp_eq_zero_or_one P M hM c κ a with h | h <;> simp [h]

/-- **Coverage.** For every `j : CvMIndex d`, some grid choice `κ` sandwiches `cvmInd j`
between `tensorLow` and `tensorUp` — pointwise, for *all* samples `a`, not merely almost
everywhere. -/
theorem exists_tensor_bracket (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] (M : ℕ)
    (hM : 2 ≤ M) (j : CvMIndex d) :
    ∃ κ : Fin d → Fin M, ∀ a, tensorLow P M hM j.1 κ a ≤ cvmInd j a
      ∧ cvmInd j a ≤ tensorUp P M hM j.1 κ a := by
  have hcov : ∀ k : Fin d, ∃ jk : Fin M, ∀ t : ℝ,
      bracketLow (cornerMarginal P j.1 k) M hM jk t
        ≤ (if t ≤ reflectCoord j.1 j.pt k then (1 : ℝ) else 0)
      ∧ (if t ≤ reflectCoord j.1 j.pt k then (1 : ℝ) else 0)
        ≤ bracketUp (cornerMarginal P j.1 k) M hM jk t := by
    intro k
    exact bracket_covers (cornerMarginal P j.1 k) M hM (reflectCoord j.1 j.pt k)
      (reflectCoord_mem_Icc (j.pt_mem k))
  choose κ hκ using hcov
  refine ⟨κ, fun a => ?_⟩
  rw [cvmInd_eq_prod]
  constructor
  · unfold tensorLow
    apply Finset.prod_le_prod₀
    · intro k _
      rcases bracketLow_eq_zero_or_one (cornerMarginal P j.1 k) M hM (κ k) (reflectCoord j.1 a k)
        with h | h <;> simp [h]
    · intro k _; exact (hκ k (reflectCoord j.1 a k)).1
  · unfold tensorUp
    apply Finset.prod_le_prod₀
    · intro k _
      rcases cvmInd_factor_eq_zero_or_one j a k with h | h <;> simp [h]
    · intro k _; exact (hκ k (reflectCoord j.1 a k)).2

/-- **Total `L¹(P)`-width `≤ d/M`.** For every corner `c` and grid choice `κ`, the tensor
bracket's width is at most `d/M` — bounded termwise via `exists_bracket_diff_indicator`
(each factor's own pushforward marginal), summed via `prod_sub_prod_le_sum_of_zero_one`
(no ordering, no product-measure/independence structure needed). -/
theorem tensor_integral_width (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] (M : ℕ)
    (hM : 2 ≤ M) (c : Corner d) (κ : Fin d → Fin M) :
    ∫ a, (tensorUp P M hM c κ a - tensorLow P M hM c κ a) ∂P ≤ (d : ℝ) / (M : ℝ) := by
  choose S hSmeas hSwidth hSpt using
    fun k => exists_bracket_diff_indicator (cornerMarginal P c k) M hM (κ k)
  set ind : Fin d → (Fin d → ℝ) → ℝ :=
    fun k a => (S k).indicator (fun _ => (1 : ℝ)) (reflectCoord c a k) with hinddef
  have hpt : ∀ a, tensorUp P M hM c κ a - tensorLow P M hM c κ a ≤ ∑ k : Fin d, ind k a := by
    intro a
    unfold tensorUp tensorLow
    apply prod_sub_prod_le_sum_of_zero_one
    · intro k; exact bracketUp_eq_zero_or_one (cornerMarginal P c k) M hM (κ k) (reflectCoord c a k)
    · intro k; exact bracketLow_eq_zero_or_one (cornerMarginal P c k) M hM (κ k) (reflectCoord c a k)
    · intro k; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · intro k; exact hSpt k (reflectCoord c a k)
  have hindInt : ∀ k, Integrable (ind k) P := fun k =>
    ((integrable_const 1).indicator (hSmeas k)).comp_measurable (measurable_reflectCoord c k)
  have hsumInt : Integrable (fun a => ∑ k : Fin d, ind k a) P :=
    integrable_finsetSum Finset.univ (fun k _ => hindInt k)
  have htensorInt : Integrable (fun a => tensorUp P M hM c κ a - tensorLow P M hM c κ a) P :=
    (integrable_tensorUp P M hM c κ).sub (integrable_tensorLow P M hM c κ)
  calc ∫ a, (tensorUp P M hM c κ a - tensorLow P M hM c κ a) ∂P
      ≤ ∫ a, ∑ k : Fin d, ind k a ∂P := integral_mono htensorInt hsumInt hpt
    _ = ∑ k : Fin d, ∫ a, ind k a ∂P := integral_finsetSum Finset.univ (fun k _ => hindInt k)
    _ = ∑ k : Fin d, ∫ t, (S k).indicator (fun _ => (1 : ℝ)) t ∂(cornerMarginal P c k) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        unfold cornerMarginal
        rw [integral_map (measurable_reflectCoord c k).aemeasurable
          (measurable_const.indicator (hSmeas k)).aestronglyMeasurable]
    _ = ∑ k : Fin d, (P.map (fun a => reflectCoord c a k)).real (S k) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        exact integral_indicator_one (hSmeas k)
    _ ≤ ∑ _k : Fin d, (1 : ℝ) / (M : ℝ) :=
        Finset.sum_le_sum (fun k _ => hSwidth k)
    _ = (d : ℝ) / (M : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

end SteinGate
