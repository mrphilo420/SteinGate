/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# General-d Cramér–von Mises computing formula (paper #11, Part III)

**Purpose.** `GeneralDCvM.lean` (Part II) defines the general-d origin-
invariant statistic `omegaBarSqD`, generalizing Zimmerman's (1993) d=2
orbit-average construction, but leaves its O(n²) computing formula (the
finite-sample analogue avoiding the integral, matching Zimmerman's own eq. 3
for d=2) as a documented open target. This file closes that target for the
base corner (`c0`, the standard "low" orientation): the corner-0 Cramér–von
Mises functional `cvmAtCorner (c0 d) X` admits a finite `O(n²)` formula in
terms of pairwise and single-point factors of the sample `X`.

**Proof route.** Expanding `(edf - cornerCdf)^2` termwise, every resulting
integrand factors per-coordinate — `1{a ≤ x_k} · 1{b ≤ x_k} = 1{max a b ≤
x_k}` keeps the cross term factored too — so `MeasureTheory.
integral_fintype_prod_eq_prod` (the n-variable Fubini lemma from
`Mathlib/MeasureTheory/Integral/Pi.lean`) reduces each term to a product of
explicit 1-D integrals over `[0,1]`: `∫t² = 1/3`, `∫1{a≤t}·t = (1-a²)/2`,
`∫1{a≤t}·1{b≤t} = 1-max a b`. The domain-restricted integral over `unitCube
d` is routed through this machinery via `Measure.restrict_pi_pi`, which
identifies `volume.restrict (unitCube d)` with `Measure.pi (fun _ =>
volume.restrict (Set.Icc 0 1))`.

**Main result.** `cvmAtCorner_c0_computing_formula`: for `n` sample points
in the unit cube,
`cvmAtCorner (c0 d) X = (1/n²) ΣΣ pairFactor(Xᵢ,Xⱼ) - (2/n) Σ crossFactor(Xᵢ)
+ (1/3)^d`, where `pairFactor a b = ∏ₖ (1 - max(aₖ,bₖ))` and
`crossFactor a = ∏ₖ (1-aₖ²)/2`. This generalizes the classical d=1 rank-
based computing formula and Zimmerman's own d=2 eq. 3 to arbitrary
dimension d.

**Scope note.** This closes the base corner only (`c0 d = fun _ => false`,
the standard "≤" orientation at the origin). The analogous formula for a
general corner `c` follows the same route (reflecting each coordinate `k`
with `c k = true` via `x_k ↦ 1 - x_k`); left for a follow-up since
`omegaBarSqD` only needs the average over all corners, and the per-corner
formulas are structurally identical up to this reflection. -/
import Mathlib
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.GeneralDCvM

open MeasureTheory intervalIntegral SteinGate

namespace SteinGate

/-- The base corner: the standard "low" (`≤`) orientation at every
    coordinate. -/
def c0 (d : ℕ) : Corner d := fun _ => false

/-- Data hypothesis: all `n` sample points lie in the unit cube `[0,1]^d`. -/
def InCube {d n : ℕ} (X : Fin n → Fin d → ℝ) : Prop :=
  ∀ i k, X i k ∈ Set.Icc (0:ℝ) 1

/-- Per-point factor of the cross (`edf·F`) term of the computing formula:
    `∏ₖ (1 - aₖ²)/2`. -/
noncomputable def crossFactor {d : ℕ} (a : Fin d → ℝ) : ℝ :=
  ∏ k : Fin d, ((1 - (a k)^2) / 2)

/-- Per-pair factor of the squared-EDF term of the computing formula:
    `∏ₖ (1 - max(aₖ,bₖ))`. -/
noncomputable def pairFactor {d : ℕ} (a b : Fin d → ℝ) : ℝ :=
  ∏ k : Fin d, (1 - max (a k) (b k))

private lemma measurable_ind {d : ℕ} (a : ℝ) (k : Fin d) :
    Measurable (fun x : Fin d → ℝ => if a ≤ x k then (1:ℝ) else 0) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply k))
    measurable_const measurable_const

private lemma measurable_ind_prod {d n : ℕ} (X : Fin n → Fin d → ℝ) (i : Fin n) :
    Measurable (fun x : Fin d → ℝ => ∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) :=
  Finset.measurable_prod _ (fun k _ => measurable_ind (X i k) k)

/-- The Lebesgue measure on `[0,1]^d`, restricted, factors as a `Measure.pi`
    of per-coordinate restricted Lebesgue measures — the bridge that lets
    `MeasureTheory.integral_fintype_prod_eq_prod` apply to `unitCube`-
    restricted integrals. -/
private lemma unitCube_restrict_eq_pi (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (unitCube d)
      = Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) := by
  rw [MeasureTheory.volume_pi (α := fun _ : Fin d => ℝ)]
  exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun _ => Set.Icc (0:ℝ) 1)

/-- `∫_{[0,1]^d} F(x)² dx = (1/3)^d`, where `F` is the base-corner
    theoretical CDF `∏ₖ xₖ`. -/
private lemma int_sq (d : ℕ) :
    ∫ x in unitCube d, (cornerCdf (c0 d) x) ^ 2 = ((1:ℝ)/3) ^ d := by
  have hF : ∀ x : Fin d → ℝ, (cornerCdf (c0 d) x) ^ 2 = ∏ k : Fin d, (x k) ^ 2 := by
    intro x; unfold cornerCdf c0; simp [Finset.prod_pow]
  simp_rw [hF]
  show ∫ x, (∏ k : Fin d, (x k)^2) ∂((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) = _
  rw [unitCube_restrict_eq_pi]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (fun _ : Fin d => fun t : ℝ => t^2)]
  have hone : ∫ t in Set.Icc (0:ℝ) 1, t ^ 2 = (1:ℝ) / 3 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    norm_num [integral_pow]
  rw [Finset.prod_congr rfl (fun i _ => hone), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- `∫_{[0,1]^d} 1{a ≤ x} · F(x) dx = crossFactor a`, for a single point
    `a ∈ [0,1]^d`. -/
private lemma int_indicator_mul_F {d : ℕ} (a : Fin d → ℝ) (ha : ∀ k, a k ∈ Set.Icc (0:ℝ) 1) :
    ∫ x in unitCube d, (∏ k : Fin d, (if a k ≤ x k then (1:ℝ) else 0)) * (∏ k : Fin d, x k)
      = crossFactor a := by
  have hrw : ∀ x : Fin d → ℝ,
      (∏ k : Fin d, (if a k ≤ x k then (1:ℝ) else 0)) * (∏ k : Fin d, x k)
        = ∏ k : Fin d, ((if a k ≤ x k then (1:ℝ) else 0) * x k) := by
    intro x; rw [Finset.prod_mul_distrib]
  simp_rw [hrw]
  show ∫ x, (∏ k : Fin d, (if a k ≤ x k then (1:ℝ) else 0) * x k)
      ∂((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) = _
  rw [unitCube_restrict_eq_pi]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun k : Fin d => fun t : ℝ => (if a k ≤ t then (1:ℝ) else 0) * t)]
  unfold crossFactor
  apply Finset.prod_congr rfl
  intro k _
  obtain ⟨hak0, hak1⟩ := ha k
  have hind : (fun t => (if a k ≤ t then (1:ℝ) else 0) * t)
      = (Set.Ici (a k)).indicator (fun t => t) := by
    funext t; simp [Set.indicator_apply, Set.mem_Ici]
  show ∫ t, (if a k ≤ t then (1:ℝ) else 0) * t
      ∂((volume:Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) = (1 - (a k)^2) / 2
  rw [hind, MeasureTheory.setIntegral_indicator measurableSet_Ici]
  have hset : Set.Icc (0:ℝ) 1 ∩ Set.Ici (a k) = Set.Icc (a k) 1 := by
    ext t
    constructor
    · rintro ⟨⟨_, ht1⟩, hta⟩; exact ⟨hta, ht1⟩
    · rintro ⟨hat, ht1⟩; exact ⟨⟨hak0.trans hat, ht1⟩, hat⟩
  rw [hset, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hak1]
  have : ∫ t in a k..1, t = (1:ℝ)^2/2 - (a k)^2/2 := by rw [integral_id]; ring
  rw [this]; ring

/-- `∫_{[0,1]^d} 1{a ≤ x} · 1{b ≤ x} dx = pairFactor a b`, for points
    `a, b ∈ [0,1]^d`. -/
private lemma int_indicator_mul_indicator {d : ℕ} (a b : Fin d → ℝ)
    (ha : ∀ k, a k ∈ Set.Icc (0:ℝ) 1) (hb : ∀ k, b k ∈ Set.Icc (0:ℝ) 1) :
    ∫ x in unitCube d,
      (∏ k : Fin d, (if a k ≤ x k then (1:ℝ) else 0)) *
      (∏ k : Fin d, (if b k ≤ x k then (1:ℝ) else 0))
      = pairFactor a b := by
  have hrw : ∀ x : Fin d → ℝ,
      (∏ k : Fin d, (if a k ≤ x k then (1:ℝ) else 0)) *
      (∏ k : Fin d, (if b k ≤ x k then (1:ℝ) else 0))
        = ∏ k : Fin d,
          ((if a k ≤ x k then (1:ℝ) else 0) * (if b k ≤ x k then (1:ℝ) else 0)) := by
    intro x; rw [Finset.prod_mul_distrib]
  simp_rw [hrw]
  show ∫ x, (∏ k : Fin d,
      (if a k ≤ x k then (1:ℝ) else 0) * (if b k ≤ x k then (1:ℝ) else 0))
      ∂((volume : Measure (Fin d → ℝ)).restrict (unitCube d)) = _
  rw [unitCube_restrict_eq_pi]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun k : Fin d => fun t : ℝ =>
      (if a k ≤ t then (1:ℝ) else 0) * (if b k ≤ t then (1:ℝ) else 0))]
  unfold pairFactor
  apply Finset.prod_congr rfl
  intro k _
  obtain ⟨hak0, hak1⟩ := ha k
  obtain ⟨hbk0, hbk1⟩ := hb k
  show ∫ t, (if a k ≤ t then (1:ℝ) else 0) * (if b k ≤ t then (1:ℝ) else 0)
      ∂((volume:Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) = 1 - max (a k) (b k)
  have hrw2 : (fun t => (if a k ≤ t then (1:ℝ) else 0) * (if b k ≤ t then (1:ℝ) else 0))
      = (fun t => if (max (a k) (b k)) ≤ t then (1:ℝ) else 0) := by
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

/-- **General-d computing formula (base corner).** For `n` sample points in
    the unit cube, the corner-0 (standard "low" orientation) Cramér–von
    Mises functional admits a finite `O(n²)` computing formula, generalizing
    the classical d=1 rank-based formula and Zimmerman's (1993) d=2 eq. 3 to
    arbitrary dimension `d`. -/
theorem cvmAtCorner_c0_computing_formula {d n : ℕ} (X : Fin n → Fin d → ℝ)
    (hX : InCube X) :
    cvmAtCorner (c0 d) X
      = (1 / (n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n, pairFactor (X i) (X j)
        - (2 / (n:ℝ)) * ∑ i : Fin n, crossFactor (X i)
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
  -- integrability of the per-i cross-term summand
  have hint2 : ∀ i : Fin n, Integrable
      (fun x => (∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) * (∏ k : Fin d, x k))
      (volume.restrict (unitCube d)) := by
    intro i
    apply (MemLp.of_bound ?_ 1 ?_).integrable (le_refl 1)
    · exact (Measurable.mul (measurable_ind_prod X i)
        (Finset.measurable_prod _ (fun k _ => measurable_pi_apply k))).aestronglyMeasurable
    · rw [MeasureTheory.ae_restrict_iff' hcube_meas]
      refine ae_of_all _ (fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_le]
      have hxk : ∀ k, x k ∈ Set.Icc (0:ℝ) 1 := fun k => hx k (Set.mem_univ k)
      have h1 : (0:ℝ) ≤ ∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0) :=
        Finset.prod_nonneg (fun k _ => by split_ifs <;> norm_num)
      have h1' : (∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) ≤ 1 :=
        Finset.prod_le_one₀ (fun k _ => by split_ifs <;> norm_num)
          (fun k _ => by split_ifs <;> norm_num)
      have h2 : (0:ℝ) ≤ ∏ k : Fin d, x k := Finset.prod_nonneg (fun k _ => (hxk k).1)
      have h2' : (∏ k : Fin d, x k) ≤ 1 :=
        Finset.prod_le_one₀ (fun k _ => (hxk k).1) (fun k _ => (hxk k).2)
      constructor
      · nlinarith [mul_nonneg h1 h2]
      · nlinarith [mul_le_one₀ h1' h2 h2']
  -- integrability of the per-(i,j) squared-EDF summand
  have hint3 : ∀ i j : Fin n, Integrable
      (fun x => (∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) *
                (∏ k : Fin d, (if X j k ≤ x k then (1:ℝ) else 0)))
      (volume.restrict (unitCube d)) := by
    intro i j
    apply (MemLp.of_bound ?_ 1 ?_).integrable (le_refl 1)
    · exact (Measurable.mul (measurable_ind_prod X i)
        (measurable_ind_prod X j)).aestronglyMeasurable
    · rw [MeasureTheory.ae_restrict_iff' hcube_meas]
      refine ae_of_all _ (fun x _ => ?_)
      rw [Real.norm_eq_abs, abs_le]
      have h1 : (0:ℝ) ≤ ∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0) :=
        Finset.prod_nonneg (fun k _ => by split_ifs <;> norm_num)
      have h1' : (∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) ≤ 1 :=
        Finset.prod_le_one₀ (fun k _ => by split_ifs <;> norm_num)
          (fun k _ => by split_ifs <;> norm_num)
      have h2 : (0:ℝ) ≤ ∏ k : Fin d, (if X j k ≤ x k then (1:ℝ) else 0) :=
        Finset.prod_nonneg (fun k _ => by split_ifs <;> norm_num)
      have h2' : (∏ k : Fin d, (if X j k ≤ x k then (1:ℝ) else 0)) ≤ 1 :=
        Finset.prod_le_one₀ (fun k _ => by split_ifs <;> norm_num)
          (fun k _ => by split_ifs <;> norm_num)
      constructor
      · nlinarith
      · nlinarith
  -- edf at the base corner as a sum of per-coordinate-factored indicators
  have hedf : ∀ x : Fin d → ℝ, edf (c0 d) X x
      = (1 / (n:ℝ)) * ∑ i : Fin n, ∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0) := by
    intro x
    unfold edf
    rw [one_div, ← div_eq_inv_mul]
    congr 1
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro i _
    have hiff : cornerLe (c0 d) (X i) x ↔ ∀ k, X i k ≤ x k := by
      unfold cornerLe c0; simp
    classical
    rw [if_congr hiff rfl rfl]
    simp [Finset.prod_boole]
  have hF : ∀ x : Fin d → ℝ, cornerCdf (c0 d) x = ∏ k : Fin d, x k := by
    intro x; unfold cornerCdf c0; simp
  -- pointwise expansion of the squared difference into a single Finset.sum shape
  have hpointwise : ∀ x : Fin d → ℝ,
      (edf (c0 d) X x - cornerCdf (c0 d) x) ^ 2
        = (1 / (n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n,
            ((∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) *
             (∏ k : Fin d, (if X j k ≤ x k then (1:ℝ) else 0)))
          - (2 / (n:ℝ)) * ∑ i : Fin n,
            ((∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) * (∏ k : Fin d, x k))
          + (∏ k : Fin d, x k) ^ 2 := by
    intro x
    rw [hedf x, hF x]
    set S : ℝ := ∑ i : Fin n, ∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0) with hSdef
    set F0 : ℝ := ∏ k : Fin d, x k with hF0def
    have hSS : S * S = ∑ i : Fin n, ∑ j : Fin n,
        ((∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) *
         (∏ k : Fin d, (if X j k ≤ x k then (1:ℝ) else 0))) := by
      rw [hSdef, Finset.sum_mul_sum]
    have hSF : S * F0 = ∑ i : Fin n,
        ((∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) * F0) := by
      rw [hSdef, Finset.sum_mul]
    have hexpand : (1/(n:ℝ) * S - F0)^2
        = (1/(n:ℝ)^2) * (S * S) - (2/(n:ℝ)) * (S * F0) + F0^2 := by ring
    rw [hexpand, hSS, hSF]
  unfold cvmAtCorner
  simp_rw [hpointwise]
  have hIsum3 : Integrable (fun x => ∑ i : Fin n, ∑ j : Fin n,
      ((∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) *
       (∏ k : Fin d, (if X j k ≤ x k then (1:ℝ) else 0))))
      (volume.restrict (unitCube d)) := by
    apply MeasureTheory.integrable_finsetSum
    intro i _
    apply MeasureTheory.integrable_finsetSum
    intro j _
    exact hint3 i j
  have hIsum2 : Integrable (fun x => ∑ i : Fin n,
      ((∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) * (∏ k : Fin d, x k)))
      (volume.restrict (unitCube d)) := by
    apply MeasureTheory.integrable_finsetSum
    intro i _
    exact hint2 i
  have hI1 : Integrable (fun x => (1/(n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n,
      ((∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) *
       (∏ k : Fin d, (if X j k ≤ x k then (1:ℝ) else 0))))
      (volume.restrict (unitCube d)) := hIsum3.const_mul _
  have hI2 : Integrable (fun x => (2/(n:ℝ)) * ∑ i : Fin n,
      ((∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) * (∏ k : Fin d, x k)))
      (volume.restrict (unitCube d)) := hIsum2.const_mul _
  have hI3 : Integrable (fun x : Fin d → ℝ => (∏ k : Fin d, x k) ^ 2)
      (volume.restrict (unitCube d)) := by
    apply Integrable.mono' (g := fun _ => (1:ℝ)) (integrable_const 1)
    · exact ((Finset.measurable_prod _ (fun k _ => measurable_pi_apply k)).pow_const 2)
        |>.aestronglyMeasurable
    · rw [MeasureTheory.ae_restrict_iff' hcube_meas]
      refine ae_of_all _ (fun x hx => ?_)
      have hxk : ∀ k, x k ∈ Set.Icc (0:ℝ) 1 := fun k => hx k (Set.mem_univ k)
      rw [Real.norm_eq_abs, abs_le]
      have h2 : (0:ℝ) ≤ ∏ k : Fin d, x k := Finset.prod_nonneg (fun k _ => (hxk k).1)
      have h2' : (∏ k : Fin d, x k) ≤ 1 :=
        Finset.prod_le_one₀ (fun k _ => (hxk k).1) (fun k _ => (hxk k).2)
      constructor <;> nlinarith [sq_nonneg (∏ k : Fin d, x k)]
  have step1 : ∫ x in unitCube d,
      ((1/(n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n,
        ((∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) *
         (∏ k : Fin d, (if X j k ≤ x k then (1:ℝ) else 0)))
        - (2/(n:ℝ)) * ∑ i : Fin n,
          ((∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) * (∏ k : Fin d, x k))
        + (∏ k : Fin d, x k) ^ 2)
      = (∫ x in unitCube d,
          ((1/(n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n,
            ((∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) *
             (∏ k : Fin d, (if X j k ≤ x k then (1:ℝ) else 0)))
            - (2/(n:ℝ)) * ∑ i : Fin n,
              ((∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) * (∏ k : Fin d, x k))))
        + ∫ x in unitCube d, (∏ k : Fin d, x k) ^ 2 :=
    MeasureTheory.integral_add (hI1.sub hI2) hI3
  have step2 : ∫ x in unitCube d,
      ((1/(n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n,
        ((∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) *
         (∏ k : Fin d, (if X j k ≤ x k then (1:ℝ) else 0)))
        - (2/(n:ℝ)) * ∑ i : Fin n,
          ((∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) * (∏ k : Fin d, x k)))
      = (∫ x in unitCube d, (1/(n:ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n,
          ((∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) *
           (∏ k : Fin d, (if X j k ≤ x k then (1:ℝ) else 0))))
        - ∫ x in unitCube d, (2/(n:ℝ)) * ∑ i : Fin n,
            ((∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) * (∏ k : Fin d, x k)) :=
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
      (∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) *
      (∏ k : Fin d, (if X j k ≤ x k then (1:ℝ) else 0)) = pairFactor (X i) (X j) := by
    intro i j
    exact int_indicator_mul_indicator (X i) (X j) (fun k => hX i k) (fun k => hX j k)
  have hterm2 : ∀ i : Fin n, ∫ x in unitCube d,
      (∏ k : Fin d, (if X i k ≤ x k then (1:ℝ) else 0)) * (∏ k : Fin d, x k)
      = crossFactor (X i) := by
    intro i
    exact int_indicator_mul_F (X i) (fun k => hX i k)
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hterm3 i j)),
    Finset.sum_congr rfl (fun i _ => hterm2 i)]
  simp_rw [← hF]
  rw [int_sq d]

end SteinGate
