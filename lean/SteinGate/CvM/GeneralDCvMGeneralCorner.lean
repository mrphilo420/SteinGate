/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# General-d Cramér–von Mises computing formula, any corner (paper #11, Part IV)

**Purpose.** `GeneralDCvMComputingFormula.lean` (Part III) closes the O(n²)
computing formula for `cvmAtCorner (c0 d) X` — the *base* corner only (the
standard "low"/`≤` orientation at every coordinate). This file closes the
formula for **every** corner `c`, completing the "General-d O(n²) computing
formula" row of paper #11's hypothesis ledger.

**Proof route.** Rather than re-running the whole Fubini derivation for
each corner, every univariate integral needed for a "high" (`c k = true`,
reflected) coordinate is obtained from the base-corner one via the 1-D
substitution `t ↦ 1 - t` (`intervalIntegral.integral_comp_sub_left`), since
`Set.Icc 0 1` is symmetric under this map. Concretely: define
`reflectCoord c a k = if c k then 1 - a k else a k`; then

* `∫ (1-t)² dt = ∫ t² dt = 1/3` (symmetric either way — `int_sq_gen`),
* `∫ 1{t≤a}·(1-t) dt = a - a²/2 = (1-(1-a)²)/2`, matching the base-corner
  formula evaluated at `1-a` (`int_indicator_mul_F_gen`),
* `∫ 1{t≤a}·1{t≤b} dt = min(a,b) = 1 - max(1-a,1-b)`, matching the
  base-corner formula evaluated at `(1-a,1-b)` (`int_indicator_mul_indicator_gen`),

so both branches (`c k` true or false) combine into the *same* closed form
once stated in terms of `reflectCoord`. No general multivariate
change-of-variables/measure-preserving machinery is needed — the reflection
is applied per-coordinate, inside the same `MeasureTheory.
integral_fintype_prod_eq_prod` Fubini reduction already used in Part III.

**Main result.** `cvmAtCorner_computing_formula`: for any corner `c` and any
`n` sample points `X` with `InCube X`,
`cvmAtCorner c X = (1/n²) ΣΣᵢⱼ pairFactorGen c Xᵢ Xⱼ - (2/n) Σᵢ crossFactorGen
c Xᵢ + (1/3)^d`, where `pairFactorGen c a b = ∏ₖ (1 - max(reflectCoord c a
k, reflectCoord c b k))` and `crossFactorGen c a = ∏ₖ (1 - (reflectCoord c a
k)²)/2`. Specializing to `c = c0` recovers Part III's formula exactly
(`pairFactorGen c0 = pairFactor`, `crossFactorGen c0 = crossFactor`, since
`reflectCoord c0 a k = a k` always). -/
import Mathlib
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.GeneralDCvMComputingFormula

open MeasureTheory intervalIntegral SteinGate

namespace SteinGate

/-- Reflect coordinate `k` of `a` according to corner `c`: identity if
    `c k = false`, `1 - a k` if `c k = true`. -/
def reflectCoord {d : ℕ} (c : Corner d) (a : Fin d → ℝ) (k : Fin d) : ℝ :=
  if c k then 1 - a k else a k

/-- Per-pair factor of the squared-EDF term, for a general corner `c`. -/
noncomputable def pairFactorGen {d : ℕ} (c : Corner d) (a b : Fin d → ℝ) : ℝ :=
  ∏ k : Fin d, (1 - max (reflectCoord c a k) (reflectCoord c b k))

/-- **Diagonal collapse.** At `a = b`, the `max` in `pairFactorGen` becomes
trivial (`max x x = x`), leaving a genuine (non-`max`) product:
`pairFactorGen c a a = ∏ₖ (if c k then a k else 1 - a k)`. Written with the
`Bool`-indicator eta-expanded so `pairFactorAvg_diag` can `rw` it directly
under a `Fintype.prod_sum` telescoping argument. -/
theorem pairFactorGen_diag {d : ℕ} (c : Corner d) (a : Fin d → ℝ) :
    pairFactorGen c a a = ∏ k : Fin d, (fun (b : Bool) => if b then a k else 1 - a k) (c k) := by
  unfold pairFactorGen reflectCoord
  apply Finset.prod_congr rfl
  intro k _
  simp only [max_self]
  by_cases hck : c k <;> simp [hck]

/-- Per-point factor of the cross (`edf·cornerCdf`) term, for a general
    corner `c`. -/
noncomputable def crossFactorGen {d : ℕ} (c : Corner d) (a : Fin d → ℝ) : ℝ :=
  ∏ k : Fin d, ((1 - (reflectCoord c a k)^2) / 2)

private lemma measurable_ind_gen {d : ℕ} (c : Corner d) (a : ℝ) (k : Fin d) :
    Measurable (fun x : Fin d → ℝ => if (if c k then x k ≤ a else a ≤ x k) then (1:ℝ) else 0) := by
  by_cases hck : c k
  · simp only [hck, ite_true]
    exact Measurable.ite (measurableSet_le (measurable_pi_apply k) measurable_const)
      measurable_const measurable_const
  · simp only [hck, ite_false]
    exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply k))
      measurable_const measurable_const

private lemma measurable_ind_prod_gen {d n : ℕ} (c : Corner d) (X : Fin n → Fin d → ℝ) (i : Fin n) :
    Measurable (fun x : Fin d → ℝ =>
      ∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0)) :=
  Finset.measurable_prod _ (fun k _ => measurable_ind_gen c (X i k) k)

private lemma unitCube_restrict_eq_pi (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (unitCube d)
      = Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) := by
  rw [MeasureTheory.volume_pi (α := fun _ : Fin d => ℝ)]
  exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun _ => Set.Icc (0:ℝ) 1)

/-- `∫_{[0,1]^d} cornerCdf(c,x)² dx = (1/3)^d`, for any corner `c`. -/
private lemma int_sq_gen {d : ℕ} (c : Corner d) :
    ∫ x in unitCube d, (cornerCdf c x) ^ 2 = ((1:ℝ)/3) ^ d := by
  have hF : ∀ x : Fin d → ℝ, (cornerCdf c x) ^ 2
      = ∏ k : Fin d, (if c k then (1 - x k)^2 else (x k)^2) := by
    intro x; unfold cornerCdf
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro k _; split_ifs <;> ring
  simp_rw [hF]
  show ∫ x, (∏ k : Fin d, (if c k then (1 - x k)^2 else (x k)^2))
      ∂((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) = _
  rw [unitCube_restrict_eq_pi]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun k : Fin d => fun t : ℝ => if c k then (1-t)^2 else t^2)]
  have hone : ∀ k : Fin d, ∫ t in Set.Icc (0:ℝ) 1, (if c k then (1-t)^2 else t^2) = (1:ℝ) / 3 := by
    intro k
    by_cases hck : c k
    · simp only [hck, ite_true]
      have hsub : (fun t : ℝ => (1-t)^2) = (fun t => t^2) ∘ (fun t => 1 - t) := by
        funext t; simp
      rw [hsub]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
      rw [show (fun t : ℝ => ((fun s => s^2) ∘ (fun s => 1 - s)) t) = fun t => (1-t)^2 from rfl]
      rw [intervalIntegral.integral_comp_sub_left (fun s => s^2) 1]
      norm_num [integral_pow]
    · simp only [hck, ite_false]
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
      norm_num [integral_pow]
  rw [Finset.prod_congr rfl (fun k _ => hone k), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- `∫_{[0,1]^d} 1{a on c-side of x} · cornerCdf(c,x) dx = crossFactorGen c a`,
    for a corner `c` and a point `a ∈ [0,1]^d`. -/
private lemma int_indicator_mul_F_gen {d : ℕ} (c : Corner d) (a : Fin d → ℝ)
    (ha : ∀ k, a k ∈ Set.Icc (0:ℝ) 1) :
    ∫ x in unitCube d,
      (∏ k : Fin d, (if (if c k then x k ≤ a k else a k ≤ x k) then (1:ℝ) else 0)) *
      (cornerCdf c x)
      = crossFactorGen c a := by
  have hrw : ∀ x : Fin d → ℝ,
      (∏ k : Fin d, (if (if c k then x k ≤ a k else a k ≤ x k) then (1:ℝ) else 0)) *
      (cornerCdf c x)
        = ∏ k : Fin d, ((if (if c k then x k ≤ a k else a k ≤ x k) then (1:ℝ) else 0) *
            (if c k then 1 - x k else x k)) := by
    intro x; unfold cornerCdf; rw [Finset.prod_mul_distrib]
  simp_rw [hrw]
  show ∫ x, (∏ k : Fin d, ((if (if c k then x k ≤ a k else a k ≤ x k) then (1:ℝ) else 0) *
      (if c k then 1 - x k else x k)))
      ∂((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) = _
  rw [unitCube_restrict_eq_pi]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun k : Fin d => fun t : ℝ => (if (if c k then t ≤ a k else a k ≤ t) then (1:ℝ) else 0) *
      (if c k then 1 - t else t))]
  unfold crossFactorGen
  apply Finset.prod_congr rfl
  intro k _
  obtain ⟨hak0, hak1⟩ := ha k
  by_cases hck : c k
  · simp only [hck, ite_true]
    show ∫ t, (if t ≤ a k then (1:ℝ) else 0) * (1 - t)
        ∂((volume:Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) = (1 - (reflectCoord c a k)^2) / 2
    have hrc : reflectCoord c a k = 1 - a k := by unfold reflectCoord; rw [ite_eq_left hck]
    rw [hrc]
    have hind : (fun t => (if t ≤ a k then (1:ℝ) else 0) * (1 - t))
        = (Set.Iic (a k)).indicator (fun t => 1 - t) := by
      funext t; simp [Set.indicator_apply, Set.mem_Iic]
    rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Iic]
    have hset : Set.Icc (0:ℝ) 1 ∩ Set.Iic (a k) = Set.Icc 0 (a k) := by
      ext t
      constructor
      · rintro ⟨⟨h0, _⟩, hta⟩; exact ⟨h0, hta⟩
      · rintro ⟨h0, hta⟩; exact ⟨⟨h0, hta.trans hak1⟩, hta⟩
    rw [hset, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hak0]
    have : ∫ t in (0:ℝ)..(a k), (1 - t) = a k - (a k)^2/2 := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const) intervalIntegrable_id,
        intervalIntegral.integral_const, integral_id]
      ring
    rw [this]; ring
  · simp only [hck, ite_false]
    show ∫ t, (if a k ≤ t then (1:ℝ) else 0) * t
        ∂((volume:Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) = (1 - (reflectCoord c a k)^2) / 2
    have hrc : reflectCoord c a k = a k := by unfold reflectCoord; rw [ite_eq_right hck]
    rw [hrc]
    have hind : (fun t => (if a k ≤ t then (1:ℝ) else 0) * t)
        = (Set.Ici (a k)).indicator (fun t => t) := by
      funext t; simp [Set.indicator_apply, Set.mem_Ici]
    rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ici]
    have hset : Set.Icc (0:ℝ) 1 ∩ Set.Ici (a k) = Set.Icc (a k) 1 := by
      ext t
      constructor
      · rintro ⟨⟨_, ht1⟩, hta⟩; exact ⟨hta, ht1⟩
      · rintro ⟨hat, ht1⟩; exact ⟨⟨hak0.trans hat, ht1⟩, hat⟩
    rw [hset, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hak1]
    have : ∫ t in a k..1, t = (1:ℝ)^2/2 - (a k)^2/2 := by rw [integral_id]; ring
    rw [this]; ring

/-- `∫_{[0,1]^d} 1{a on c-side of x} · 1{b on c-side of x} dx = pairFactorGen c a b`,
    for a corner `c` and points `a, b ∈ [0,1]^d`. -/
private lemma int_indicator_mul_indicator_gen {d : ℕ} (c : Corner d) (a b : Fin d → ℝ)
    (ha : ∀ k, a k ∈ Set.Icc (0:ℝ) 1) (hb : ∀ k, b k ∈ Set.Icc (0:ℝ) 1) :
    ∫ x in unitCube d,
      (∏ k : Fin d, (if (if c k then x k ≤ a k else a k ≤ x k) then (1:ℝ) else 0)) *
      (∏ k : Fin d, (if (if c k then x k ≤ b k else b k ≤ x k) then (1:ℝ) else 0))
      = pairFactorGen c a b := by
  have hrw : ∀ x : Fin d → ℝ,
      (∏ k : Fin d, (if (if c k then x k ≤ a k else a k ≤ x k) then (1:ℝ) else 0)) *
      (∏ k : Fin d, (if (if c k then x k ≤ b k else b k ≤ x k) then (1:ℝ) else 0))
        = ∏ k : Fin d,
          ((if (if c k then x k ≤ a k else a k ≤ x k) then (1:ℝ) else 0) *
           (if (if c k then x k ≤ b k else b k ≤ x k) then (1:ℝ) else 0)) := by
    intro x; rw [Finset.prod_mul_distrib]
  simp_rw [hrw]
  show ∫ x, (∏ k : Fin d,
      (if (if c k then x k ≤ a k else a k ≤ x k) then (1:ℝ) else 0) *
      (if (if c k then x k ≤ b k else b k ≤ x k) then (1:ℝ) else 0))
      ∂((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) = _
  rw [unitCube_restrict_eq_pi]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun k : Fin d => fun t : ℝ =>
      (if (if c k then t ≤ a k else a k ≤ t) then (1:ℝ) else 0) *
      (if (if c k then t ≤ b k else b k ≤ t) then (1:ℝ) else 0))]
  unfold pairFactorGen
  apply Finset.prod_congr rfl
  intro k _
  obtain ⟨hak0, hak1⟩ := ha k
  obtain ⟨hbk0, hbk1⟩ := hb k
  by_cases hck : c k
  · simp only [hck, ite_true]
    have hrca : reflectCoord c a k = 1 - a k := by unfold reflectCoord; rw [ite_eq_left hck]
    have hrcb : reflectCoord c b k = 1 - b k := by unfold reflectCoord; rw [ite_eq_left hck]
    rw [hrca, hrcb]
    show ∫ t, (if t ≤ a k then (1:ℝ) else 0) * (if t ≤ b k then (1:ℝ) else 0)
        ∂((volume:Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) = 1 - max (1 - a k) (1 - b k)
    have hrw2 : (fun t => (if t ≤ a k then (1:ℝ) else 0) * (if t ≤ b k then (1:ℝ) else 0))
        = (fun t => if t ≤ min (a k) (b k) then (1:ℝ) else 0) := by
      funext t
      by_cases h1 : t ≤ a k <;> by_cases h2 : t ≤ b k <;> simp [h1, h2]
    show ∫ t, (fun t => (if t ≤ a k then (1:ℝ) else 0) * (if t ≤ b k then (1:ℝ) else 0)) t
        ∂((volume:Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) = 1 - max (1 - a k) (1 - b k)
    rw [hrw2]
    have hmin0 : 0 ≤ min (a k) (b k) := le_min hak0 hbk0
    have hminle : min (a k) (b k) ≤ 1 := (min_le_left _ _).trans hak1
    have hind : (fun t => (if t ≤ min (a k) (b k) then (1:ℝ) else 0))
        = (Set.Iic (min (a k) (b k))).indicator (fun _ => (1:ℝ)) := by
      funext t; simp [Set.indicator_apply, Set.mem_Iic]
    rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Iic]
    have hset : Set.Icc (0:ℝ) 1 ∩ Set.Iic (min (a k) (b k)) = Set.Icc 0 (min (a k) (b k)) := by
      ext t
      constructor
      · rintro ⟨⟨h0, _⟩, hta⟩; exact ⟨h0, hta⟩
      · rintro ⟨h0, hta⟩; exact ⟨⟨h0, hta.trans hminle⟩, hta⟩
    rw [hset, MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hmin0]
    have hidentity : max (1 - a k) (1 - b k) = 1 - min (a k) (b k) := by
      rcases le_total (a k) (b k) with h | h <;> simp [h] <;> linarith
    rw [hidentity]; ring
  · simp only [hck, ite_false]
    have hrca : reflectCoord c a k = a k := by unfold reflectCoord; rw [ite_eq_right hck]
    have hrcb : reflectCoord c b k = b k := by unfold reflectCoord; rw [ite_eq_right hck]
    rw [hrca, hrcb]
    show ∫ t, (if a k ≤ t then (1:ℝ) else 0) * (if b k ≤ t then (1:ℝ) else 0)
        ∂((volume:Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) = 1 - max (a k) (b k)
    have hrw2 : (fun t => (if a k ≤ t then (1:ℝ) else 0) * (if b k ≤ t then (1:ℝ) else 0))
        = (fun t => if max (a k) (b k) ≤ t then (1:ℝ) else 0) := by
      funext t
      by_cases h1 : a k ≤ t <;> by_cases h2 : b k ≤ t <;> simp [h1, h2]
    show ∫ t, (fun t => (if a k ≤ t then (1:ℝ) else 0) * (if b k ≤ t then (1:ℝ) else 0)) t
        ∂((volume:Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) = 1 - max (a k) (b k)
    rw [hrw2]
    have hmax0 : 0 ≤ max (a k) (b k) := le_max_of_le_left hak0
    have hmax1 : max (a k) (b k) ≤ 1 := max_le hak1 hbk1
    have hind : (fun t => (if (max (a k) (b k)) ≤ t then (1:ℝ) else 0))
        = (Set.Ici (max (a k) (b k))).indicator (fun _ => (1:ℝ)) := by
      funext t; simp [Set.indicator_apply, Set.mem_Ici]
    rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ici]
    have hset : Set.Icc (0:ℝ) 1 ∩ Set.Ici (max (a k) (b k)) = Set.Icc (max (a k) (b k)) 1 := by
      ext t
      constructor
      · rintro ⟨⟨_, ht1⟩, hta⟩; exact ⟨hta, ht1⟩
      · rintro ⟨hat, ht1⟩; exact ⟨⟨hmax0.trans hat, ht1⟩, hat⟩
    rw [hset, MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hmax1]
    ring

/-- **General-d computing formula, any corner.** For `n` sample points in the
    unit cube and any corner `c`, the corner-`c` Cramér–von Mises functional
    admits a finite `O(n²)` computing formula. Generalizes
    `cvmAtCorner_c0_computing_formula` (`GeneralDCvMComputingFormula.lean`)
    from the base corner to every corner, closing the "General-d O(n²)
    computing formula" hypothesis for the full statistic (all `2^d`
    corners), not just the base one. -/
theorem cvmAtCorner_computing_formula {d n : ℕ} (c : Corner d) (X : Fin n → Fin d → ℝ)
    (hX : InCube X) :
    cvmAtCorner c X
      = (1 / (n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n, pairFactorGen c (X i) (X j)
        - (2 / (n:ℝ)) * ∑ i : Fin n, crossFactorGen c (X i)
        + ((1:ℝ)/3) ^ d := by
  have hcube_meas : MeasurableSet (unitCube d) := by
    apply MeasurableSet.pi Set.countable_univ
    intro _ _
    exact measurableSet_Icc
  have hcube_fin : volume (unitCube d) < ⊤ := by
    unfold unitCube
    calc volume (Set.pi Set.univ (fun _ : Fin d => Set.Icc (0:ℝ) 1))
        ≤ volume (Set.univ.pi (fun _ : Fin d => Set.Icc (0:ℝ) 1)) := le_refl _
      _ < ⊤ := by
          rw [MeasureTheory.volume_pi_pi]
          apply ENNReal.prod_lt_top
          intro k _
          rw [Real.volume_Icc]
          exact ENNReal.ofReal_lt_top
  haveI hfin_meas : IsFiniteMeasure (volume.restrict (unitCube d)) := by
    constructor
    rw [MeasureTheory.Measure.restrict_apply_univ]
    exact hcube_fin
  have hbound : ∀ (i : Fin n) (x : Fin d → ℝ), x ∈ unitCube d →
      (0:ℝ) ≤ ∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0) ∧
      (∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0)) ≤ 1 := by
    intro i x _
    constructor
    · exact Finset.prod_nonneg (fun k _ => by split_ifs <;> norm_num)
    · exact Finset.prod_le_one₀ (fun k _ => by split_ifs <;> norm_num)
        (fun k _ => by split_ifs <;> norm_num)
  have hmeasCdf : Measurable (fun x : Fin d → ℝ => cornerCdf c x) := by
    unfold cornerCdf
    apply Finset.measurable_prod
    intro k _
    by_cases hck : c k
    · have : (fun x : Fin d → ℝ => if c k then 1 - x k else x k)
          = (fun x : Fin d → ℝ => 1 - x k) := by funext x; rw [ite_eq_left hck]
      rw [this]; fun_prop
    · have : (fun x : Fin d → ℝ => if c k then 1 - x k else x k)
          = (fun x : Fin d → ℝ => x k) := by funext x; rw [ite_eq_right hck]
      rw [this]; fun_prop
  have hcdf_bound : ∀ x : Fin d → ℝ, x ∈ unitCube d →
      (0:ℝ) ≤ cornerCdf c x ∧ cornerCdf c x ≤ 1 := by
    intro x hx
    have hxk : ∀ k, x k ∈ Set.Icc (0:ℝ) 1 := fun k => hx k (Set.mem_univ k)
    have hnn : ∀ k : Fin d, (0:ℝ) ≤ (if c k then 1 - x k else x k) := by
      intro k
      by_cases hck : c k
      · rw [ite_eq_left hck]; linarith [(hxk k).2]
      · rw [ite_eq_right hck]; exact (hxk k).1
    have hle1 : ∀ k : Fin d, (if c k then 1 - x k else x k) ≤ 1 := by
      intro k
      by_cases hck : c k
      · rw [ite_eq_left hck]; linarith [(hxk k).1]
      · rw [ite_eq_right hck]; exact (hxk k).2
    unfold cornerCdf
    exact ⟨Finset.prod_nonneg (fun k _ => hnn k), Finset.prod_le_one₀ (fun k _ => hnn k)
      (fun k _ => hle1 k)⟩
  have hint2 : ∀ i : Fin n, Integrable
      (fun x => (∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0))
        * cornerCdf c x)
      (volume.restrict (unitCube d)) := by
    intro i
    apply (MemLp.of_bound ?_ 1 ?_).integrable (le_refl 1)
    · exact (Measurable.mul (measurable_ind_prod_gen c X i) hmeasCdf).aestronglyMeasurable
    · rw [MeasureTheory.ae_restrict_iff' hcube_meas]
      refine ae_of_all _ (fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_le]
      obtain ⟨h1, h1'⟩ := hbound i x hx
      obtain ⟨h2, h2'⟩ := hcdf_bound x hx
      constructor
      · nlinarith [mul_nonneg h1 h2]
      · nlinarith [mul_le_one₀ h1' h2 h2']
  have hint3 : ∀ i j : Fin n, Integrable
      (fun x => (∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0)) *
                (∏ k : Fin d, (if (if c k then x k ≤ X j k else X j k ≤ x k) then (1:ℝ) else 0)))
      (volume.restrict (unitCube d)) := by
    intro i j
    apply (MemLp.of_bound ?_ 1 ?_).integrable (le_refl 1)
    · exact (Measurable.mul (measurable_ind_prod_gen c X i)
        (measurable_ind_prod_gen c X j)).aestronglyMeasurable
    · rw [MeasureTheory.ae_restrict_iff' hcube_meas]
      refine ae_of_all _ (fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_le]
      obtain ⟨h1, h1'⟩ := hbound i x hx
      obtain ⟨h2, h2'⟩ := hbound j x hx
      constructor
      · nlinarith
      · nlinarith
  have hedf : ∀ x : Fin d → ℝ, edf c X x
      = (1 / (n:ℝ)) * ∑ i : Fin n,
        ∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0) := by
    intro x
    unfold edf
    rw [one_div, ← div_eq_inv_mul]
    congr 1
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro i _
    have hiff : cornerLe c (X i) x ↔ ∀ k, (if c k then x k ≤ X i k else X i k ≤ x k) := by
      unfold cornerLe; simp
    classical
    rw [if_congr hiff rfl rfl]
    simp [Finset.prod_boole]
  have hpointwise : ∀ x : Fin d → ℝ,
      (edf c X x - cornerCdf c x) ^ 2
        = (1 / (n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n,
            ((∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0)) *
             (∏ k : Fin d, (if (if c k then x k ≤ X j k else X j k ≤ x k) then (1:ℝ) else 0)))
          - (2 / (n:ℝ)) * ∑ i : Fin n,
            ((∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0)) *
              cornerCdf c x)
          + (cornerCdf c x) ^ 2 := by
    intro x
    rw [hedf x]
    set S : ℝ := ∑ i : Fin n,
      ∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0) with hSdef
    set F0 : ℝ := cornerCdf c x with hF0def
    have hSS : S * S = ∑ i : Fin n, ∑ j : Fin n,
        ((∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0)) *
         (∏ k : Fin d, (if (if c k then x k ≤ X j k else X j k ≤ x k) then (1:ℝ) else 0))) := by
      rw [hSdef, Finset.sum_mul_sum]
    have hSF : S * F0 = ∑ i : Fin n,
        ((∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0)) * F0) := by
      rw [hSdef, Finset.sum_mul]
    have hexpand : (1/(n:ℝ) * S - F0)^2
        = (1/(n:ℝ)^2) * (S * S) - (2/(n:ℝ)) * (S * F0) + F0^2 := by ring
    rw [hexpand, hSS, hSF]
  unfold cvmAtCorner
  simp_rw [hpointwise]
  have hIsum3 : Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n,
      ((∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0)) *
       (∏ k : Fin d, (if (if c k then x k ≤ X j k else X j k ≤ x k) then (1:ℝ) else 0))))
      (volume.restrict (unitCube d)) := by
    apply MeasureTheory.integrable_finsetSum
    intro i _
    apply MeasureTheory.integrable_finsetSum
    intro j _
    exact hint3 i j
  have hIsum2 : Integrable (fun x => ∑ i : Fin n,
      ((∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0))
        * cornerCdf c x))
      (volume.restrict (unitCube d)) := by
    apply MeasureTheory.integrable_finsetSum
    intro i _
    exact hint2 i
  have hI1 : Integrable (fun x => (1/(n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n,
      ((∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0)) *
       (∏ k : Fin d, (if (if c k then x k ≤ X j k else X j k ≤ x k) then (1:ℝ) else 0))))
      (volume.restrict (unitCube d)) := hIsum3.const_mul _
  have hI2 : Integrable (fun x => (2/(n:ℝ)) * ∑ i : Fin n,
      ((∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0))
        * cornerCdf c x))
      (volume.restrict (unitCube d)) := hIsum2.const_mul _
  have hI3 : Integrable (fun x : Fin d → ℝ => (cornerCdf c x) ^ 2)
      (volume.restrict (unitCube d)) := by
    apply Integrable.mono' (g := fun _ => (1:ℝ)) (integrable_const 1)
    · exact (hmeasCdf.pow_const 2).aestronglyMeasurable
    · rw [MeasureTheory.ae_restrict_iff' hcube_meas]
      refine ae_of_all _ (fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_le]
      obtain ⟨h2, h2'⟩ := hcdf_bound x hx
      constructor <;> nlinarith [sq_nonneg (cornerCdf c x)]
  have step1 : ∫ x in unitCube d,
      ((1/(n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n,
        ((∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0)) *
         (∏ k : Fin d, (if (if c k then x k ≤ X j k else X j k ≤ x k) then (1:ℝ) else 0)))
        - (2/(n:ℝ)) * ∑ i : Fin n,
          ((∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0))
            * cornerCdf c x)
        + (cornerCdf c x) ^ 2)
      = (∫ x in unitCube d,
          ((1/(n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n,
            ((∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0)) *
             (∏ k : Fin d, (if (if c k then x k ≤ X j k else X j k ≤ x k) then (1:ℝ) else 0)))
            - (2/(n:ℝ)) * ∑ i : Fin n,
              ((∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0))
                * cornerCdf c x)))
        + ∫ x in unitCube d, (cornerCdf c x) ^ 2 :=
    MeasureTheory.integral_add (hI1.sub hI2) hI3
  have step2 : ∫ x in unitCube d,
      ((1/(n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n,
        ((∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0)) *
         (∏ k : Fin d, (if (if c k then x k ≤ X j k else X j k ≤ x k) then (1:ℝ) else 0)))
        - (2/(n:ℝ)) * ∑ i : Fin n,
          ((∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0))
            * cornerCdf c x))
      = (∫ x in unitCube d, (1/(n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n,
          ((∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0)) *
           (∏ k : Fin d, (if (if c k then x k ≤ X j k else X j k ≤ x k) then (1:ℝ) else 0))))
        - ∫ x in unitCube d, (2/(n:ℝ)) * ∑ i : Fin n,
            ((∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0))
              * cornerCdf c x) :=
    MeasureTheory.integral_sub hI1 hI2
  rw [step1, step2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ (fun i _ => by
      apply MeasureTheory.integrable_finsetSum
      intro j _
      exact hint3 i j),
    MeasureTheory.integral_finsetSum _ (fun i _ => hint2 i)]
  simp_rw [fun i : Fin n => MeasureTheory.integral_finsetSum
    (μ := (volume : Measure (Fin d → ℝ)).restrict (unitCube d))
    (Finset.univ : Finset (Fin n)) (fun j _ => hint3 i j)]
  have hterm3 : ∀ i j : Fin n, ∫ x in unitCube d,
      (∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0)) *
      (∏ k : Fin d, (if (if c k then x k ≤ X j k else X j k ≤ x k) then (1:ℝ) else 0))
      = pairFactorGen c (X i) (X j) := by
    intro i j
    exact int_indicator_mul_indicator_gen c (X i) (X j) (fun k => hX i k) (fun k => hX j k)
  have hterm2 : ∀ i : Fin n, ∫ x in unitCube d,
      (∏ k : Fin d, (if (if c k then x k ≤ X i k else X i k ≤ x k) then (1:ℝ) else 0))
        * cornerCdf c x
      = crossFactorGen c (X i) := by
    intro i
    exact int_indicator_mul_F_gen c (X i) (fun k => hX i k)
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hterm3 i j)),
    Finset.sum_congr rfl (fun i _ => hterm2 i), int_sq_gen c]

end SteinGate
