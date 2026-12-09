/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P12: the grid-corner concentration wiring (`hD`)

This module assembles the per-corner tails into the grid hypothesis `hD`:

* `gridCornerDisc` packages the corner discrepancy `|margEdfX · margEdfY - jointEdf|` as a
  total function (zero off the full-measure good set), so the `n²` interior corners form a
  finite family of random variables.
* `gridCornerDisc_eq_efronC`: on the good set the discrepancy is `|efronC - i j / n| / n`.
* `gridCornerDisc_tail`: the per-corner tail `2 exp(-(nD)²/(4n))`.
* `exists_forall_gridCornerDisc_lt`: the finite maximal inequality, giving a realisation on
  which every interior corner is strictly below `D` whenever the total budget is below one.

The sentinel (`k = 1` or `l = 1`) and maximal (`k = n+1` or `l = n+1`) corners have zero
discrepancy deterministically, so this is the `hD` conclusion for the interior corners.

## Roadmap

- ✔ `gridCornerDisc`, `gridCornerDisc_eq_efronC` — the total corner discrepancy.
- ✔ `gridCornerDisc_tail` — the per-corner concentration.
- ✔ `exists_forall_gridCornerDisc_lt` — the `hD` realisation from a budget below one.
- ✔ `jointEdf_xGrid_one_eq_zero`, `jointEdf_yGrid_one_eq_zero` — the sentinel rows/columns.
- ✔ `gridCornerDisc_zero_left`, `gridCornerDisc_zero_right` — sentinel discrepancies vanish.
- ✔ `exists_good_grid_hD` — the full `hD` conclusion: a sample and injectivity witnesses with
  every grid corner (`k, l ∈ [1, n+1]`) below `D`.
- ✔ `bivariateIndependenceCvM_sandwich_of_budget` — the sandwich
  `|margEdfX·margEdfY - jointEdf| < D + 2/n` from the same budget.
-/
import SteinGate.CvM.BivariateIndependenceCvMGridBridge
import SteinGate.CvM.BivariateIndependenceCvMGridMaximal
import SteinGate.CvM.BivariateIndependenceCvMTail

namespace SteinGate
open MeasureTheory ProbabilityTheory Finset Real
open scoped Real NNReal ENNReal

/-- **The grid corner discrepancy as a total function.** On the full-measure good set it is the
actual discrepancy `|margEdfX · margEdfY − jointEdf|` at the corner `(i+1, j+1)`; off it, `0`.
Making it total lets the finite maximal inequality treat the `n²` interior corners as a finite
family of random variables. -/
noncomputable def gridCornerDisc (n : ℕ) (hn : 0 < n) (i j : ℕ) (ω : EfronOmega n) : ℝ :=
  if h : Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n)) ∧
      Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n)) then
    |margEdfX (efronX n) (Finset.univ : Finset (Fin n))
          (xGrid (X := efronX n) (s := Finset.univ) (ω := ω) h.1
            ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (i + 1)) ω
        * margEdfY (efronY n) (Finset.univ : Finset (Fin n))
          (yGrid (Y := efronY n) (s := Finset.univ) (ω := ω) h.2
            ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (j + 1)) ω
      - jointEdf (efronX n) (efronY n) (Finset.univ : Finset (Fin n))
          (xGrid (X := efronX n) (s := Finset.univ) (ω := ω) h.1
            ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (i + 1))
          (yGrid (Y := efronY n) (s := Finset.univ) (ω := ω) h.2
            ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (j + 1)) ω|
  else 0

/-- `gridCornerDisc` is nonnegative. -/
theorem gridCornerDisc_nonneg (n : ℕ) (hn : 0 < n) (i j : ℕ) (ω : EfronOmega n) :
    0 ≤ gridCornerDisc n hn i j ω := by
  unfold gridCornerDisc
  split_ifs <;> positivity

/-- On the good set, `gridCornerDisc` is the `efronC` expression `|efronC − i j / n| / n`. -/
theorem gridCornerDisc_eq_efronC (n : ℕ) (hn : 0 < n) (i j : ℕ)
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (ω : EfronOmega n) (hG : ω ∈ efronGoodSet n) :
    gridCornerDisc n hn i j ω
      = |(efronC n i j hi1 hj1 hin hjn ω : ℝ) - (i : ℝ) * (j : ℝ) / (n : ℝ)| / (n : ℝ) := by
  have hG' : Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n)) ∧
      Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n)) := by
    simpa only [efronGoodSet, Set.mem_ofPred_eq] using hG
  unfold gridCornerDisc
  rw [dite_eq_left hG']
  exact margProd_sub_jointEdf_eq_efronC n i j hi1 hin hj1 hjn ω
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hG'.1 hG'.2

/-- The good set has full measure. -/
theorem efronGoodSet_compl_measure_zero (n : ℕ) :
    efronMeasure n (efronGoodSet n)ᶜ = 0 := by
  have hmem : ∀ᵐ ω ∂(efronMeasure n), ω ∈ efronGoodSet n := by
    filter_upwards [efronX_ae_injective n, efronY_ae_injective n] with ω hx hy
    simpa only [efronGoodSet, Set.mem_ofPred_eq] using ⟨hx.injOn, hy.injOn⟩
  rw [ae_iff] at hmem
  have hset : (efronGoodSet n)ᶜ = {a | a ∉ efronGoodSet n} := rfl
  rw [hset]
  exact hmem

/-- **Per-corner tail for the grid discrepancy.** For each interior corner, the probability that
the discrepancy reaches `D` is at most `2 exp(-(nD)²/(4n))`. -/
theorem gridCornerDisc_tail (n : ℕ) (hn : 0 < n) (i j : Fin n) {D : ℝ} (hD : 0 ≤ D) :
    (efronMeasure n).real
        {ω | D ≤ gridCornerDisc n hn (i.val + 1) (j.val + 1) ω}
      ≤ 2 * exp (-(((n : ℝ) * D) ^ 2) / (2 * ((n + n : ℕ) * 1 ^ 2))) := by
  have hk1 : 1 ≤ i.val + 1 := by omega
  have hkn : i.val + 1 ≤ n := by omega
  have hl1 : 1 ≤ j.val + 1 := by omega
  have hln : j.val + 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsub : {ω | D ≤ gridCornerDisc n hn (i.val + 1) (j.val + 1) ω} ⊆
      {ω | (n : ℝ) * D ≤
          |(efronC n (i.val + 1) (j.val + 1) hk1 hl1 hkn hln ω : ℝ)
            - ((i.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / (n : ℝ)|}
        ∪ (efronGoodSet n)ᶜ := by
    intro ω hω
    by_cases hG : ω ∈ efronGoodSet n
    · left
      have hid := gridCornerDisc_eq_efronC n hn (i.val + 1) (j.val + 1) hk1 hkn hl1 hln ω hG
      simp only [Set.mem_ofPred_eq] at hω
      rw [hid] at hω
      have h1 : (n : ℝ) * D
          ≤ (n : ℝ) * (|(efronC n (i.val + 1) (j.val + 1) hk1 hl1 hkn hln ω : ℝ)
              - ((i.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / (n : ℝ)| / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hω (le_of_lt hnpos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hnpos)] at h1
    · exact Or.inr hG
  calc (efronMeasure n).real {ω | D ≤ gridCornerDisc n hn (i.val + 1) (j.val + 1) ω}
      ≤ (efronMeasure n).real
          ({ω | (n : ℝ) * D ≤
              |(efronC n (i.val + 1) (j.val + 1) hk1 hl1 hkn hln ω : ℝ)
                - ((i.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / (n : ℝ)|}
            ∪ (efronGoodSet n)ᶜ) := measureReal_mono hsub
    _ ≤ (efronMeasure n).real
          {ω | (n : ℝ) * D ≤
              |(efronC n (i.val + 1) (j.val + 1) hk1 hl1 hkn hln ω : ℝ)
                - ((i.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / (n : ℝ)|}
        + (efronMeasure n).real (efronGoodSet n)ᶜ := measureReal_union_le _ _
    _ ≤ 2 * exp (-(((n : ℝ) * D) ^ 2) / (2 * ((n + n : ℕ) * 1 ^ 2))) := by
        have h1 : (efronMeasure n).real
            {ω | (n : ℝ) * D ≤
              |(efronC n (i.val + 1) (j.val + 1) hk1 hl1 hkn hln ω : ℝ)
                - ((i.val + 1 : ℕ) : ℝ) * ((j.val + 1 : ℕ) : ℝ) / (n : ℝ)|}
            ≤ 2 * exp (-(((n : ℝ) * D) ^ 2) / (2 * ((n + n : ℕ) * 1 ^ 2))) :=
          efronC_tail n (i.val + 1) (j.val + 1) hk1 hkn hl1 hln
            (t := (n : ℝ) * D) (by positivity)
        have h2 : (efronMeasure n).real (efronGoodSet n)ᶜ = 0 := by
          simp [Measure.real, efronGoodSet_compl_measure_zero n]
        linarith

/-- **A realisation with every interior corner below `D`.** If the total `n²`-corner budget is
below one, then some sample has all interior grid discrepancies strictly below `D`. The
sentinel and maximal corners are deterministic (`0` discrepancy), so this is the `hD`
conclusion. -/
theorem exists_forall_gridCornerDisc_lt (n : ℕ) (hn : 0 < n) {D : ℝ} (hD : 0 < D)
    (hbudget : ((n : ℝ) ^ 2) *
      (2 * exp (-(((n : ℝ) * D) ^ 2) / (2 * ((n + n : ℕ) * 1 ^ 2)))) < 1) :
    ∃ ω : EfronOmega n, ∀ (i j : Fin n),
      gridCornerDisc n hn (i.val + 1) (j.val + 1) ω < D := by
  have hterm : ∀ p : Fin n × Fin n,
      (efronMeasure n).real
        {ω | D ≤ |gridCornerDisc n hn (p.1.val + 1) (p.2.val + 1) ω|}
      ≤ 2 * exp (-(((n : ℝ) * D) ^ 2) / (2 * ((n + n : ℕ) * 1 ^ 2))) := by
    intro p
    have hset : {ω | D ≤ |gridCornerDisc n hn (p.1.val + 1) (p.2.val + 1) ω|}
        = {ω | D ≤ gridCornerDisc n hn (p.1.val + 1) (p.2.val + 1) ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [abs_of_nonneg (gridCornerDisc_nonneg n hn (p.1.val + 1) (p.2.val + 1) ω)]
    rw [hset]
    exact gridCornerDisc_tail n hn p.1 p.2 hD.le
  have hsum : ∑ p : Fin n × Fin n,
      (efronMeasure n).real
        {ω | D ≤ |gridCornerDisc n hn (p.1.val + 1) (p.2.val + 1) ω|} < 1 := by
    calc ∑ p : Fin n × Fin n,
        (efronMeasure n).real
          {ω | D ≤ |gridCornerDisc n hn (p.1.val + 1) (p.2.val + 1) ω|}
        ≤ ∑ _p : Fin n × Fin n,
            2 * exp (-(((n : ℝ) * D) ^ 2) / (2 * ((n + n : ℕ) * 1 ^ 2))) :=
          Finset.sum_le_sum (fun p _ => hterm p)
      _ = ((n : ℝ) ^ 2) *
            2 * exp (-(((n : ℝ) * D) ^ 2) / (2 * ((n + n : ℕ) * 1 ^ 2))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          ring
      _ < 1 := by simpa [mul_assoc] using hbudget
  obtain ⟨ω, hω⟩ := exists_forall_lt_of_sum_lt_one (efronMeasure n)
    (fun p : Fin n × Fin n =>
      gridCornerDisc n hn (p.1.val + 1) (p.2.val + 1)) hsum
  refine ⟨ω, fun i j => ?_⟩
  have h := hω (i, j)
  rwa [abs_of_nonneg (gridCornerDisc_nonneg n hn (i.val + 1) (j.val + 1) ω)] at h

/-- At the sentinel grid point `xGrid 1`, the joint EDF is exactly zero. -/
theorem jointEdf_xGrid_one_eq_zero [DecidableEq ι] (X Y : ι → Ω → ℝ) (s : Finset ι) (ω : Ω)
    (hXinj : Set.InjOn (fun a => X a ω) s) (hs : s.Nonempty) (y : ℝ) :
    jointEdf X Y s (xGrid (X := X) (s := s) (ω := ω) hXinj hs 1) y ω = 0 := by
  rw [xGrid_one]
  unfold jointEdf
  have hzero : ∀ a ∈ s,
      (if X a ω ≤ xOrderStat (X := X) (s := s) (ω := ω) hXinj ⟨0, hs.card_pos⟩ - 1
        then (1 : ℝ) else 0) * (if Y a ω ≤ y then (1 : ℝ) else 0) = 0 := by
    intro a ha
    have hge := xOrderStat_zero_le (X := X) (s := s) (ω := ω) hXinj hs ha
    have hlt : ¬ (X a ω ≤ xOrderStat (X := X) (s := s) (ω := ω) hXinj ⟨0, hs.card_pos⟩ - 1) := by
      linarith
    rw [ite_eq_right hlt]
    ring
  rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, mul_zero]

/-- At the sentinel grid point `yGrid 1`, the joint EDF is exactly zero. -/
theorem jointEdf_yGrid_one_eq_zero [DecidableEq ι] (X Y : ι → Ω → ℝ) (s : Finset ι) (ω : Ω)
    (hYinj : Set.InjOn (fun a => Y a ω) s) (hs : s.Nonempty) (x : ℝ) :
    jointEdf X Y s x (yGrid (Y := Y) (s := s) (ω := ω) hYinj hs 1) ω = 0 := by
  rw [yGrid_one]
  unfold jointEdf
  have hzero : ∀ a ∈ s,
      (if X a ω ≤ x then (1 : ℝ) else 0) *
        (if Y a ω ≤ yOrderStat (Y := Y) (s := s) (ω := ω) hYinj ⟨0, hs.card_pos⟩ - 1
          then (1 : ℝ) else 0) = 0 := by
    intro a ha
    have hge := yOrderStat_zero_le (Y := Y) (s := s) (ω := ω) hYinj hs ha
    have hlt : ¬ (Y a ω ≤ yOrderStat (Y := Y) (s := s) (ω := ω) hYinj ⟨0, hs.card_pos⟩ - 1) := by
      linarith
    rw [ite_eq_right hlt]
    ring
  rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, mul_zero]

/-- `gridCornerDisc` vanishes at the `X`-sentinel `k = 1`. -/
theorem gridCornerDisc_zero_left (n : ℕ) (hn : 0 < n) (j : ℕ) (ω : EfronOmega n) :
    gridCornerDisc n hn 0 j ω = 0 := by
  unfold gridCornerDisc
  split_ifs with h
  · have hx0 : margEdfX (efronX n) (Finset.univ : Finset (Fin n))
        (xGrid (X := efronX n) (s := Finset.univ) (ω := ω) h.1
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (0 + 1)) ω = 0 := by
      rw [margEdfX_xGrid_eq (X := efronX n) (s := Finset.univ) (ω := ω) h.1
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (k := 1) (by omega) (by omega)]
      norm_num
    have hj0 : jointEdf (efronX n) (efronY n) (Finset.univ : Finset (Fin n))
        (xGrid (X := efronX n) (s := Finset.univ) (ω := ω) h.1
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (0 + 1))
        (yGrid (Y := efronY n) (s := Finset.univ) (ω := ω) h.2
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (j + 1)) ω = 0 :=
      jointEdf_xGrid_one_eq_zero (efronX n) (efronY n) (Finset.univ : Finset (Fin n)) ω
        h.1 ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _
    rw [hx0, hj0]
    norm_num
  · rfl

/-- `gridCornerDisc` vanishes at the `Y`-sentinel `l = 1`. -/
theorem gridCornerDisc_zero_right (n : ℕ) (hn : 0 < n) (i : ℕ) (ω : EfronOmega n) :
    gridCornerDisc n hn i 0 ω = 0 := by
  unfold gridCornerDisc
  split_ifs with h
  · have hy0 : margEdfY (efronY n) (Finset.univ : Finset (Fin n))
        (yGrid (Y := efronY n) (s := Finset.univ) (ω := ω) h.2
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (0 + 1)) ω = 0 := by
      rw [margEdfY_yGrid_eq (Y := efronY n) (s := Finset.univ) (ω := ω) h.2
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (l := 1) (by omega) (by omega)]
      norm_num
    have hi0 : jointEdf (efronX n) (efronY n) (Finset.univ : Finset (Fin n))
        (xGrid (X := efronX n) (s := Finset.univ) (ω := ω) h.1
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (i + 1))
        (yGrid (Y := efronY n) (s := Finset.univ) (ω := ω) h.2
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (0 + 1)) ω = 0 :=
      jointEdf_yGrid_one_eq_zero (efronX n) (efronY n) (Finset.univ : Finset (Fin n)) ω
        h.2 ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _
    rw [hy0, hi0]
    norm_num
  · rfl

/-- **The `hD` conclusion.** If the total `n²`-corner budget is below one, there is a sample and
injectivity witnesses for which every grid corner (`k, l ∈ [1, n+1]`) has discrepancy below `D`.
The sentinel rows/columns are deterministic zero, so only the `n²` interior corners carry
probability. -/
theorem exists_good_grid_hD (n : ℕ) (hn : 0 < n) {D : ℝ} (hD : 0 < D)
    (hbudget : ((n : ℝ) ^ 2) *
      (2 * exp (-(((n : ℝ) * D) ^ 2) / (2 * ((n + n : ℕ) * 1 ^ 2)))) < 1) :
    ∃ (ω : EfronOmega n)
      (hx : Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n)))
      (hy : Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n))),
      ∀ k l : ℕ, 1 ≤ k → k ≤ n + 1 → 1 ≤ l → l ≤ n + 1 →
        |margEdfX (efronX n) (Finset.univ : Finset (Fin n))
            (xGrid (X := efronX n) (s := Finset.univ) (ω := ω) hx
              ⟨⟨0, hn⟩, Finset.mem_univ _⟩ k) ω
          * margEdfY (efronY n) (Finset.univ : Finset (Fin n))
            (yGrid (Y := efronY n) (s := Finset.univ) (ω := ω) hy
              ⟨⟨0, hn⟩, Finset.mem_univ _⟩ l) ω
          - jointEdf (efronX n) (efronY n) (Finset.univ : Finset (Fin n))
            (xGrid (X := efronX n) (s := Finset.univ) (ω := ω) hx
              ⟨⟨0, hn⟩, Finset.mem_univ _⟩ k)
            (yGrid (Y := efronY n) (s := Finset.univ) (ω := ω) hy
              ⟨⟨0, hn⟩, Finset.mem_univ _⟩ l) ω| < D := by
  classical
  set Z : Fin n × Fin n → EfronOmega n → ℝ :=
    fun p ω => gridCornerDisc n hn (p.1.val + 1) (p.2.val + 1) ω with hZ
  have hterm : ∀ p : Fin n × Fin n,
      (efronMeasure n).real {ω | D ≤ |Z p ω|}
        ≤ 2 * exp (-(((n : ℝ) * D) ^ 2) / (2 * ((n + n : ℕ) * 1 ^ 2))) := by
    intro p
    have hset : {ω | D ≤ |Z p ω|}
        = {ω | D ≤ gridCornerDisc n hn (p.1.val + 1) (p.2.val + 1) ω} := by
      ext ω
      rw [hZ]
      simp only [Set.mem_ofPred_eq]
      rw [abs_of_nonneg (gridCornerDisc_nonneg n hn (p.1.val + 1) (p.2.val + 1) ω)]
    rw [hset]
    exact gridCornerDisc_tail n hn p.1 p.2 hD.le
  have hsum : ∑ p : Fin n × Fin n,
      (efronMeasure n).real {ω | D ≤ |Z p ω|} < 1 := by
    calc ∑ p : Fin n × Fin n, (efronMeasure n).real {ω | D ≤ |Z p ω|}
        ≤ ∑ _p : Fin n × Fin n,
            2 * exp (-(((n : ℝ) * D) ^ 2) / (2 * ((n + n : ℕ) * 1 ^ 2))) :=
          Finset.sum_le_sum (fun p _ => hterm p)
      _ = ((n : ℝ) ^ 2) *
            2 * exp (-(((n : ℝ) * D) ^ 2) / (2 * ((n + n : ℕ) * 1 ^ 2))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          ring
      _ < 1 := by simpa [mul_assoc] using hbudget
  have hbadZ : (efronMeasure n).real {ω | ¬ ∀ p, |Z p ω| < D} < 1 :=
    lt_of_le_of_lt (measureReal_not_forall_lt_le_sum (efronMeasure n) Z D) hsum
  have hsub : {ω | ¬ ∀ k l : ℕ, 1 ≤ k → k ≤ n + 1 → 1 ≤ l → l ≤ n + 1 →
        gridCornerDisc n hn (k - 1) (l - 1) ω < D} ⊆
      {ω | ¬ ∀ p, |Z p ω| < D} ∪ (efronGoodSet n)ᶜ := by
    intro ω hω
    by_cases hG : ω ∈ efronGoodSet n
    · left
      push Not at hω
      obtain ⟨k, l, hk1, hkn, hl1, hln, hkD⟩ := hω
      have hk2 : 2 ≤ k := by
        rcases Nat.eq_or_lt_of_le hk1 with hk | hk
        · exfalso
          have hzero : gridCornerDisc n hn (k - 1) (l - 1) ω = 0 := by
            rw [← hk]
            simpa using gridCornerDisc_zero_left n hn (l - 1) ω
          rw [hzero] at hkD
          linarith
        · omega
      have hl2 : 2 ≤ l := by
        rcases Nat.eq_or_lt_of_le hl1 with hl | hl
        · exfalso
          have hzero : gridCornerDisc n hn (k - 1) (l - 1) ω = 0 := by
            rw [← hl]
            simpa using gridCornerDisc_zero_right n hn (k - 1) ω
          rw [hzero] at hkD
          linarith
        · omega
      simp only [Set.mem_ofPred_eq, not_forall]
      refine ⟨(⟨k - 2, by omega⟩, ⟨l - 2, by omega⟩), ?_⟩
      have hkv : (⟨k - 2, by omega⟩ : Fin n).val + 1 = k - 1 := by
        show (k - 2) + 1 = k - 1
        omega
      have hlv : (⟨l - 2, by omega⟩ : Fin n).val + 1 = l - 1 := by
        show (l - 2) + 1 = l - 1
        omega
      have hZeq : Z (⟨k - 2, by omega⟩, ⟨l - 2, by omega⟩) ω
          = gridCornerDisc n hn (k - 1) (l - 1) ω := by
        rw [hZ]
        simp only
        rw [hkv, hlv]
      rw [hZeq, abs_of_nonneg (gridCornerDisc_nonneg n hn (k - 1) (l - 1) ω)]
      exact not_lt.mpr hkD
    · exact Or.inr hG
  have hGcompl_real : (efronMeasure n).real (efronGoodSet n)ᶜ = 0 := by
    simp [Measure.real, efronGoodSet_compl_measure_zero n]
  have hlt : (efronMeasure n).real
      ({ω | ¬ ∀ k l : ℕ, 1 ≤ k → k ≤ n + 1 → 1 ≤ l → l ≤ n + 1 →
          gridCornerDisc n hn (k - 1) (l - 1) ω < D} ∪ (efronGoodSet n)ᶜ) < 1 := by
    have h1 : (efronMeasure n).real
        ({ω | ¬ ∀ k l : ℕ, 1 ≤ k → k ≤ n + 1 → 1 ≤ l → l ≤ n + 1 →
            gridCornerDisc n hn (k - 1) (l - 1) ω < D} ∪ (efronGoodSet n)ᶜ)
        ≤ (efronMeasure n).real
            ({ω | ¬ ∀ p, |Z p ω| < D} ∪ (efronGoodSet n)ᶜ) := by
          refine measureReal_mono ?_
          intro ω hω
          rcases hω with h | h
          · exact hsub h
          · exact Or.inr h
    have h2 : (efronMeasure n).real
        ({ω | ¬ ∀ p, |Z p ω| < D} ∪ (efronGoodSet n)ᶜ)
        ≤ (efronMeasure n).real {ω | ¬ ∀ p, |Z p ω| < D}
            + (efronMeasure n).real (efronGoodSet n)ᶜ := measureReal_union_le _ _
    have h3 : (efronMeasure n).real {ω | ¬ ∀ p, |Z p ω| < D}
        + (efronMeasure n).real (efronGoodSet n)ᶜ
        = (efronMeasure n).real {ω | ¬ ∀ p, |Z p ω| < D} := by
      rw [hGcompl_real, add_zero]
    linarith
  have hne : ({ω | ¬ ∀ k l : ℕ, 1 ≤ k → k ≤ n + 1 → 1 ≤ l → l ≤ n + 1 →
      gridCornerDisc n hn (k - 1) (l - 1) ω < D} ∪ (efronGoodSet n)ᶜ) ≠ Set.univ := by
    intro huniv
    rw [huniv] at hlt
    have hone : (efronMeasure n).real Set.univ = 1 := by simp [Measure.real]
    linarith
  have hex : ∃ x, x ∉ ({ω | ¬ ∀ k l : ℕ, 1 ≤ k → k ≤ n + 1 → 1 ≤ l → l ≤ n + 1 →
      gridCornerDisc n hn (k - 1) (l - 1) ω < D} ∪ (efronGoodSet n)ᶜ) := by
    by_contra h
    apply hne
    refine Set.eq_univ_of_forall (fun x => ?_)
    by_contra hx
    exact h ⟨x, hx⟩
  obtain ⟨ω, hω⟩ := hex
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hω
  obtain ⟨hcorners, hgood⟩ := hω
  have hGmem : ω ∈ efronGoodSet n := by
    rw [Set.mem_compl_iff, not_not] at hgood
    exact hgood
  have hgood' : Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n)) ∧
      Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n)) := by
    simpa only [efronGoodSet, Set.mem_ofPred_eq] using hGmem
  refine ⟨ω, hgood'.1, hgood'.2, fun k l hk1 hkn hl1 hln => ?_⟩
  have hd := hcorners k l hk1 hkn hl1 hln
  have hval : gridCornerDisc n hn (k - 1) (l - 1) ω
      = |margEdfX (efronX n) (Finset.univ : Finset (Fin n))
            (xGrid (X := efronX n) (s := Finset.univ) (ω := ω) hgood'.1
              ⟨⟨0, hn⟩, Finset.mem_univ _⟩ k) ω
          * margEdfY (efronY n) (Finset.univ : Finset (Fin n))
            (yGrid (Y := efronY n) (s := Finset.univ) (ω := ω) hgood'.2
              ⟨⟨0, hn⟩, Finset.mem_univ _⟩ l) ω
          - jointEdf (efronX n) (efronY n) (Finset.univ : Finset (Fin n))
            (xGrid (X := efronX n) (s := Finset.univ) (ω := ω) hgood'.1
              ⟨⟨0, hn⟩, Finset.mem_univ _⟩ k)
            (yGrid (Y := efronY n) (s := Finset.univ) (ω := ω) hgood'.2
              ⟨⟨0, hn⟩, Finset.mem_univ _⟩ l) ω| := by
    unfold gridCornerDisc
    rw [dite_eq_left hgood']
    rw [Nat.sub_add_cancel hk1, Nat.sub_add_cancel hl1]
  rw [← hval]
  exact hd

/-- **The grid sandwich from a corner budget.** For any budget `D` whose `n²`-corner total is
below one, some sample realizes the full sandwich bound
`|margEdfX·margEdfY - jointEdf| < D + 2/n` at every threshold pair. -/
theorem bivariateIndependenceCvM_sandwich_of_budget (n : ℕ) (hn : 0 < n) {D : ℝ}
    (hD : 0 < D)
    (hbudget : ((n : ℝ) ^ 2) *
      (2 * exp (-(((n : ℝ) * D) ^ 2) / (2 * ((n + n : ℕ) * 1 ^ 2)))) < 1)
    (x y : ℝ) :
    ∃ (ω : EfronOmega n)
      (hx : Set.InjOn (fun a => efronX n a ω) (Finset.univ : Finset (Fin n)))
      (hy : Set.InjOn (fun a => efronY n a ω) (Finset.univ : Finset (Fin n))),
      |margEdfX (efronX n) (Finset.univ : Finset (Fin n)) x ω
          * margEdfY (efronY n) (Finset.univ : Finset (Fin n)) y ω
        - jointEdf (efronX n) (efronY n) (Finset.univ : Finset (Fin n)) x y ω|
        < D + 2 * (n : ℝ)⁻¹ := by
  classical
  obtain ⟨ω, hx, hy, hcorners⟩ := exists_good_grid_hD n hn hD hbudget
  refine ⟨ω, hx, hy, ?_⟩
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hD' : ∀ k l, 1 ≤ k → k ≤ (Finset.univ : Finset (Fin n)).card + 1 →
      1 ≤ l → l ≤ (Finset.univ : Finset (Fin n)).card + 1 →
      |margEdfX (efronX n) (Finset.univ : Finset (Fin n))
          (xGrid (X := efronX n) (s := Finset.univ) (ω := ω) hx
            ⟨⟨0, hn⟩, Finset.mem_univ _⟩ k) ω
        * margEdfY (efronY n) (Finset.univ : Finset (Fin n))
          (yGrid (Y := efronY n) (s := Finset.univ) (ω := ω) hy
            ⟨⟨0, hn⟩, Finset.mem_univ _⟩ l) ω
        - jointEdf (efronX n) (efronY n) (Finset.univ : Finset (Fin n))
          (xGrid (X := efronX n) (s := Finset.univ) (ω := ω) hx
            ⟨⟨0, hn⟩, Finset.mem_univ _⟩ k)
          (yGrid (Y := efronY n) (s := Finset.univ) (ω := ω) hy
            ⟨⟨0, hn⟩, Finset.mem_univ _⟩ l) ω| < D := by
    intro k l hk1 hkn hl1 hln
    refine hcorners k l hk1 ?_ hl1 ?_
    · rw [hcard] at hkn
      exact hkn
    · rw [hcard] at hln
      exact hln
  have h := bivariateIndependenceCvM_sandwich_of_hD (X := efronX n) (Y := efronY n)
    (s := (Finset.univ : Finset (Fin n))) (ω := ω) hx hy
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hD' x y
  simpa [hcard] using h

end SteinGate
