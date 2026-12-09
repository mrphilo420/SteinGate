/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P12: the ANOVA / Hoeffding variance decomposition on a product probability space

Paper 12 (`preprints/12_bivariate_independence_cvm`). Companion to
`BivariateIndependenceCvMTier2.lean` (read-only here).

## The problem

Let `P` be a probability measure on `α`, let `μ = Measure.pi (fun _ : ι => P)` be the product
measure on `Ω = ι → α` (`ι` a finite index type), and let `f : Ω → ℝ` be bounded and measurable.
The **Hoeffding (ANOVA) decomposition** of `f` is

`f = ∑_{S ⊆ ι} f_S`,   `f_S = E[f | Z_S] − ∑_{T ⊊ S} f_T`,

where `Z_S` is the family of coordinates in `S`.  The components are orthogonal in `L²(μ)`, so

`Var(f) = ∑_{S ≠ ∅} ‖f_S‖²`.

## What this module proves

* `rmarginal P s f` — the coordinate average `A_s f`, i.e. `f` averaged over the coordinates in
  `s`; it is a function of the complementary coordinates and is the concrete model of
  `E[f | Z_{sᶜ}]`.
* `rmarginal_union` — `A_{s ∪ t} = A_s ∘ A_t` for disjoint `s, t` (Fubini).
* `avgCoord_integral_mul` — `A_i` is self-adjoint; `rmarginal_mul_self` — `A_s` is an
  orthogonal projection.
* `hoefficient P s f` — the Möbius/Hoeffding component `f_S = ∑_{T ⊆ S} (−1)^{|S|−|T|} A_{Tᶜ} f`.
* `sum_hoefficient`, `integral_hoefficient_eq_zero`, `rmarginal_hoefficient_eq_zero`,
  `hoefficient_orthogonal`, `variance_eq_sum_hoefficient_sq`.
* `rmarginal_eq_condExp` — `A_{sᶜ} f =ᵐ E[f | Z_s]`.
* `variance_eq_sum_condExp` — the variance identity phrased with `condExp`.
* the P12 specialisation for `p12GapS`, and the order‑1 / higher‑order rate statements, which
  are *conditional* on the two analytic inputs that are still open.

## Roadmap

`✔` formalized, `⏳` pending / conditional.

* ✔ `rmarginal` API (empty, univ, congr, update-of-mem, singleton, union, self-adjointness)
* ✔ `hoefficient` API (sum, mean zero, conditional mean zero, orthogonality, variance identity)
* ✔ bridge to `MeasureTheory.condExp` (`rmarginal_eq_condExp`)
* ✔ P12 instantiation (`p12GapS` decomposition)
* ⏳ rate bounds: conditional on the open covariance and fourth-moment inputs
-/

import Mathlib
import SteinGate.CvM.BivariateIndependenceCvMTier2

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace SteinGate

/-! ## 0. Bounded measurable functions

All analytic side conditions are handled by restricting to bounded measurable functions, which is
the P12 case (`p12GapS` is bounded by `17/16`).  On a probability space a bounded measurable
function is integrable, and every marginal of it is again bounded by the same constant. -/

section BddMeas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [MeasurableSpace α]

/-- Bounded measurable real functions on the product sample space. -/
def BddMeas (f : (ι → α) → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C

theorem BddMeas.integrable {P : Measure α} [IsProbabilityMeasure P] {f : (ι → α) → ℝ}
    (hf : BddMeas f) : Integrable f (Measure.pi (fun _ : ι => P)) := by
  obtain ⟨hmeas, C, _hC0, hC⟩ := hf
  exact Integrable.of_bound hmeas.aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hC x))

theorem BddMeas.zero : BddMeas (0 : (ι → α) → ℝ) := by
  refine ⟨measurable_const, 0, le_refl 0, fun x => ?_⟩
  simp

theorem BddMeas.const_mul {f : (ι → α) → ℝ} (hf : BddMeas f) (c : ℝ) :
    BddMeas (fun x => c * f x) := by
  obtain ⟨hmeas, C, hC0, hC⟩ := hf
  refine ⟨hmeas.const_mul c, |c| * C, by positivity, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

theorem BddMeas.add {f g : (ι → α) → ℝ} (hf : BddMeas f) (hg : BddMeas g) :
    BddMeas (fun x => f x + g x) := by
  obtain ⟨hfm, Cf, hCf0, hCf⟩ := hf
  obtain ⟨hgm, Cg, hCg0, hCg⟩ := hg
  refine ⟨hfm.add hgm, Cf + Cg, by positivity, fun x => ?_⟩
  have h1 := abs_le.mp (hCf x)
  have h2 := abs_le.mp (hCg x)
  rw [abs_le]
  constructor <;> linarith

theorem BddMeas.mul {f g : (ι → α) → ℝ} (hf : BddMeas f) (hg : BddMeas g) :
    BddMeas (fun x => f x * g x) := by
  obtain ⟨hfm, Cf, hCf0, hCf⟩ := hf
  obtain ⟨hgm, Cg, hCg0, hCg⟩ := hg
  refine ⟨hfm.mul hgm, Cf * Cg, by positivity, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hCf x) (hCg x) (abs_nonneg _) hCf0

end BddMeas

/-! ## 1. The real-valued coordinate marginal -/

section Marginal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [MeasurableSpace α]

/-- The product measure on the sample space `ι → α`. -/
noncomputable abbrev piμ (P : Measure α) : Measure (ι → α) := Measure.pi (fun _ : ι => P)

/-- `rmarginal P s f x` is `f` averaged over the coordinates in `s`, the other coordinates being
read off from `x`.  It is the concrete form of `E[f | Z_{sᶜ}]` and is independent of the values
`x i` for `i ∈ s`. -/
noncomputable def rmarginal (P : Measure α) [IsProbabilityMeasure P] (s : Finset ι)
    (f : (ι → α) → ℝ) (x : ι → α) : ℝ :=
  ∫ y : (i : ↥s) → α, f (Function.updateFinset x s y) ∂(Measure.pi (fun _ : ↥s => P))

/-- The one-coordinate marginal as a standalone operator. -/
noncomputable def avgCoord (P : Measure α) [IsProbabilityMeasure P] (i : ι)
    (f : (ι → α) → ℝ) (x : ι → α) : ℝ :=
  ∫ z : α, f (Function.update x i z) ∂P

variable {P : Measure α} [IsProbabilityMeasure P]

@[simp]
theorem rmarginal_empty (f : (ι → α) → ℝ) : rmarginal P ∅ f = f := by
  funext x
  simp [rmarginal]

/-- The full marginal is the constant `∫ f`. -/
theorem rmarginal_univ (f : (ι → α) → ℝ) :
    rmarginal P Finset.univ f = fun _ => ∫ x : ι → α, f x ∂(piμ P) := by
  funext x
  rw [rmarginal]
  let e : ↥(Finset.univ : Finset ι) ≃ ι := Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
  have h1 : ∀ y : (i : ↥(Finset.univ : Finset ι)) → α,
      Function.updateFinset x Finset.univ y = fun i => y (e.symm i) := by
    intro y
    funext i
    rw [Function.updateFinset_univ_apply]
    rfl
  simp only [h1]
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι => α) e)
      (Measure.pi (fun _ : ↥(Finset.univ : Finset ι) => P)) (piμ P) :=
    measurePreserving_piCongrLeft (fun _ : ι => P) e
  rw [← hmp.integral_comp' f]
  congr 1 with y

/-- `rmarginal P s f` only depends on the coordinates outside `s`. -/
theorem rmarginal_congr (s : Finset ι) (f : (ι → α) → ℝ) {x y : ι → α}
    (h : ∀ i ∉ s, x i = y i) : rmarginal P s f x = rmarginal P s f y := by
  simp only [rmarginal]
  congr 1 with z
  congr 1
  funext i
  simp only [Function.updateFinset_def]
  by_cases hi : i ∈ s
  · rw [dif_pos hi, dif_pos hi]
  · rw [dif_neg hi, dif_neg hi, h i hi]

/-- `rmarginal P s f` is unchanged by edits of the coordinates in `s`. -/
theorem rmarginal_update_of_mem {s : Finset ι} {i : ι} (hi : i ∈ s) (f : (ι → α) → ℝ)
    (x : ι → α) (z : α) :
    rmarginal P s f (Function.update x i z) = rmarginal P s f x := by
  refine rmarginal_congr s f (fun j hj => ?_)
  exact Function.update_of_ne (fun h : j = i => hj (h ▸ hi)) z x

/-- `rmarginal P s f` is measurable when `f` is. -/
theorem Measurable.rmarginal {f : (ι → α) → ℝ} (hf : Measurable f) (s : Finset ι) :
    Measurable (rmarginal P s f) := by
  have h : Measurable
      (fun p : (ι → α) × ((i : ↥s) → α) => f (Function.updateFinset p.1 s p.2)) :=
    hf.comp measurable_updateFinset'
  exact h.stronglyMeasurable.integral_prod_right.measurable

/-- The one-coordinate marginal is unchanged by edits of its own coordinate. -/
theorem avgCoord_update (i : ι) (f : (ι → α) → ℝ) (x : ι → α) (z : α) :
    avgCoord P i f (Function.update x i z) = avgCoord P i f x := by
  simp only [avgCoord]
  congr 1 with z'
  rw [Function.update_idem]

@[simp]
theorem rmarginal_singleton (f : (ι → α) → ℝ) (i : ι) :
    rmarginal P {i} f = avgCoord P i f := by
  funext x
  have hmp : MeasurePreserving
      (MeasurableEquiv.piUnique (fun _ : ↥({i} : Finset ι) => α)).symm
      P (Measure.pi (fun _ : ↥({i} : Finset ι) => P)) :=
    (measurePreserving_piUnique (fun _ : ↥({i} : Finset ι) => P)).symm
      (MeasurableEquiv.piUnique _)
  have h2 : (fun z : α => f (Function.updateFinset x {i}
      (⇑(MeasurableEquiv.piUnique (fun _ : ↥({i} : Finset ι) => α)).symm z)))
      = fun z => f (Function.update x i z) := by
    funext z
    simp only [MeasurableEquiv.piUnique_symm_apply, Function.updateFinset_singleton]
    congr 1
  simp only [rmarginal, avgCoord]
  rw [← hmp.integral_comp' (fun y => f (Function.updateFinset x {i} y)), h2]

end Marginal

/-! ## 1b. Fubini for the marginal: `A_{s ∪ t} = A_s ∘ A_t` -/

section Fubini

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [MeasurableSpace α]
variable {P : Measure α} [IsProbabilityMeasure P]

/-- **Fubini for coordinate averages**: for disjoint `s, t`, averaging over `s ∪ t` is averaging
over `s` and then over `t`. -/
theorem rmarginal_union {s t : Finset ι} (hst : Disjoint s t) {f : (ι → α) → ℝ}
    (hf : BddMeas f) :
    rmarginal P (s ∪ t) f = rmarginal P s (rmarginal P t f) := by
  funext x
  obtain ⟨hmeas, C, hC0, hC⟩ := hf
  have hmp := measurePreserving_piFinsetUnion (s := s) (t := t) hst (fun _ : ι => P)
  have hbound : ∀ p : ((i : s) → α) × ((i : t) → α),
      |f (Function.updateFinset x (s ∪ t)
        (MeasurableEquiv.piFinsetUnion (fun _ : ι => α) hst p))| ≤ C := fun p => hC _
  have hint : Integrable (fun p : ((i : s) → α) × ((i : t) → α) =>
      f (Function.updateFinset x (s ∪ t)
        (MeasurableEquiv.piFinsetUnion (fun _ : ι => α) hst p)))
      ((Measure.pi (fun _ : ↥s => P)).prod (Measure.pi (fun _ : ↥t => P))) := by
    refine Integrable.of_bound ?_ C (Filter.Eventually.of_forall (fun p => ?_))
    · exact (hmeas.comp ((measurable_updateFinset (s := s ∪ t) (x := x)).comp
          (MeasurableEquiv.piFinsetUnion _ hst).measurable)).aestronglyMeasurable
    · simpa [Real.norm_eq_abs] using hbound p
  calc rmarginal P (s ∪ t) f x
      = ∫ w : (i : ↥(s ∪ t)) → α,
          f (Function.updateFinset x (s ∪ t) w) ∂(Measure.pi (fun _ : ↥(s ∪ t) => P)) := rfl
    _ = ∫ p : ((i : s) → α) × ((i : t) → α),
          f (Function.updateFinset x (s ∪ t)
            (MeasurableEquiv.piFinsetUnion (fun _ : ι => α) hst p))
          ∂((Measure.pi (fun _ : ↥s => P)).prod (Measure.pi (fun _ : ↥t => P))) := by
        rw [← hmp.integral_comp' (fun w => f (Function.updateFinset x (s ∪ t) w))]
    _ = ∫ y : (i : s) → α, ∫ z : (i : t) → α,
          f (Function.updateFinset x (s ∪ t)
            (MeasurableEquiv.piFinsetUnion (fun _ : ι => α) hst (y, z)))
          ∂(Measure.pi (fun _ : ↥t => P)) ∂(Measure.pi (fun _ : ↥s => P)) :=
        integral_prod _ hint
    _ = rmarginal P s (rmarginal P t f) x := by
        simp only [rmarginal]
        congr 1 with y
        congr 1 with z
        rw [Function.updateFinset_updateFinset hst]
        rfl

/-- Averaging over `insert i s` is averaging over `s` and then over `i`. -/
theorem rmarginal_insert {s : Finset ι} {i : ι} (hi : i ∉ s) {f : (ι → α) → ℝ}
    (hf : BddMeas f) :
    rmarginal P (insert i s) f = rmarginal P s (avgCoord P i f) := by
  have h := rmarginal_union (P := P) (s := s) (t := {i}) (by simp [hi]) hf
  rw [rmarginal_singleton] at h
  rw [show insert i s = s ∪ {i} by rw [Finset.insert_eq, Finset.union_comm]]
  exact h

/-- Averaging over `insert i s` is averaging over `i` and then over `s`. -/
theorem rmarginal_insert' {s : Finset ι} {i : ι} (hi : i ∉ s) {f : (ι → α) → ℝ}
    (hf : BddMeas f) :
    rmarginal P (insert i s) f = avgCoord P i (rmarginal P s f) := by
  have h := rmarginal_union (P := P) (s := {i}) (t := s) (by simp [hi]) hf
  rw [rmarginal_singleton] at h
  rw [show insert i s = {i} ∪ s by rw [Finset.insert_eq]]
  exact h

/-- The single-coordinate average commutes with a disjoint marginal. -/
theorem rmarginal_avgCoord_comm {s : Finset ι} {i : ι} (hi : i ∉ s) {f : (ι → α) → ℝ}
    (hf : BddMeas f) :
    rmarginal P s (avgCoord P i f) = avgCoord P i (rmarginal P s f) := by
  have h1 := rmarginal_union (P := P) (s := {i}) (t := s) (by simp [hi]) hf
  have h2 := rmarginal_union (P := P) (s := s) (t := {i}) (by simp [hi]) hf
  rw [rmarginal_singleton] at h1 h2
  rw [Finset.union_comm] at h1
  rw [h1] at h2
  exact h2.symm

end Fubini

/-! ## 2. The measure-preserving update map, mean preservation, self-adjointness -/

section Analytic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [MeasurableSpace α]
variable {P : Measure α} [IsProbabilityMeasure P]

theorem Measurable.avgCoord {f : (ι → α) → ℝ} (hf : Measurable f) (i : ι) :
    Measurable (avgCoord P i f) := by
  have h : Measurable (fun p : (ι → α) × α => f (Function.update p.1 i p.2)) :=
    hf.comp measurable_update'
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem BddMeas.avgCoord_bdd {f : (ι → α) → ℝ} (hf : BddMeas f) (i : ι) :
    BddMeas (avgCoord P i f) := by
  obtain ⟨hmeas, C, hC0, hC⟩ := hf
  have hjoint : Measurable (fun p : (ι → α) × α => f (Function.update p.1 i p.2)) :=
    hmeas.comp measurable_update'
  refine ⟨Measurable.avgCoord hmeas i, C, hC0, fun x => ?_⟩
  have hz : Measurable (fun z : α => |f (Function.update x i z)|) := by
    have h2 := hjoint.comp ((measurable_const (a := x)).prodMk measurable_id)
    exact h2.abs
  show |∫ z, f (Function.update x i z) ∂P| ≤ C
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ z, |f (Function.update x i z)| ∂P ≤ ∫ _z, C ∂P := by
        apply integral_mono
        · exact Integrable.of_bound hz.aestronglyMeasurable C
            (Filter.Eventually.of_forall (fun z => by simpa [Real.norm_eq_abs] using hC _))
        · exact integrable_const C
        · exact fun z => hC _
    _ = C := by rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

/-- The coordinate update map is measure preserving. -/
theorem map_update_prod_pi (i : ι) :
    Measure.map (fun p : (ι → α) × α => Function.update p.1 i p.2) ((piμ P).prod P) = piμ P := by
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply]
  · have hpre : (fun p : (ι → α) × α => Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s)
        = (Set.univ.pi (fun j => if j = i then Set.univ else s j)) ×ˢ (s i) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
      constructor
      · intro h
        refine ⟨fun j => ?_, ?_⟩
        · by_cases hj : j = i
          · subst hj; simp
          · rw [if_neg hj]
            have hup : Function.update p.1 i p.2 j = p.1 j := Function.update_of_ne hj p.2 p.1
            rw [← hup]
            exact h j
        · simpa using h i
      · rintro ⟨h1, h2⟩ j
        by_cases hj : j = i
        · subst hj; simpa using h2
        · rw [Function.update_of_ne hj]
          have h3 := h1 j
          rwa [if_neg hj] at h3
    rw [hpre, Measure.prod_prod, Measure.pi_pi]
    have h1 : ∀ j : ι, P (if j = i then Set.univ else s j) = (if j = i then 1 else P (s j)) := by
      intro j; by_cases hj : j = i <;> simp [hj]
    simp only [h1]
    have h2 : ∏ j : ι, (if j = i then (1 : ℝ≥0∞) else P (s j))
        = ∏ j ∈ Finset.univ.erase i, P (s j) := by
      rw [← Finset.prod_erase_mul (Finset.univ : Finset ι)
        (fun j => if j = i then (1 : ℝ≥0∞) else P (s j)) (Finset.mem_univ i)]
      simp only [↓reduceIte, mul_one]
      exact Finset.prod_congr rfl (fun j hj => by
        rw [Finset.mem_erase] at hj
        rw [if_neg hj.1])
    rw [h2]
    exact Finset.prod_erase_mul (Finset.univ : Finset ι) (fun j => P (s j)) (Finset.mem_univ i)
  · exact measurable_update'
  · exact MeasurableSet.univ_pi (fun j => hs j)

theorem measurePreserving_update (i : ι) :
    MeasurePreserving (fun p : (ι → α) × α => Function.update p.1 i p.2) ((piμ P).prod P) (piμ P) :=
  ⟨measurable_update', map_update_prod_pi i⟩

/-- Integrating a function of the updated point over the update map recovers the integral. -/
theorem integral_comp_update (i : ι) {H : (ι → α) → ℝ} (hH : Measurable H) :
    ∫ p : (ι → α) × α, H (Function.update p.1 i p.2) ∂((piμ P).prod P)
      = ∫ ω, H ω ∂(piμ P) := by
  conv_rhs => rw [← map_update_prod_pi (P := P) i]
  exact (MeasureTheory.integral_map
    (φ := fun p : (ι → α) × α => Function.update p.1 i p.2)
    measurable_update'.aemeasurable hH.aestronglyMeasurable).symm

/-- Averaging over one coordinate preserves the mean. -/
theorem avgCoord_mean (i : ι) {f : (ι → α) → ℝ} (hf : BddMeas f) :
    ∫ x, avgCoord P i f x ∂(piμ P) = ∫ x, f x ∂(piμ P) := by
  have hInt : Integrable (fun p : (ι → α) × α => f (Function.update p.1 i p.2))
      ((piμ P).prod P) := by
    obtain ⟨hmeas, C, hC0, hC⟩ := hf
    refine Integrable.of_bound ?_ C (Filter.Eventually.of_forall (fun p => ?_))
    · exact (hmeas.comp measurable_update').aestronglyMeasurable
    · simpa [Real.norm_eq_abs] using hC _
  have h1 : ∫ x, avgCoord P i f x ∂(piμ P)
      = ∫ p : (ι → α) × α, f (Function.update p.1 i p.2) ∂((piμ P).prod P) := by
    simp only [avgCoord]
    exact (integral_prod _ hInt).symm
  rw [h1, integral_comp_update (P := P) i (H := f) hf.1]

/-- **Single-coordinate self-adjointness**: `⟨A_i f, g⟩ = ⟨f, A_i g⟩`. -/
theorem avgCoord_integral_mul (i : ι) {f g : (ι → α) → ℝ} (hf : BddMeas f) (hg : BddMeas g) :
    ∫ x, avgCoord P i f x * g x ∂(piμ P)
      = ∫ x, f x * avgCoord P i g x ∂(piμ P) := by
  have hInt1 : Integrable
      (fun p : (ι → α) × α => avgCoord P i f (Function.update p.1 i p.2)
        * g (Function.update p.1 i p.2)) ((piμ P).prod P) := by
    obtain ⟨hm, C, hC0, hC⟩ := BddMeas.mul (BddMeas.avgCoord_bdd (P := P) hf i) hg
    refine Integrable.of_bound ?_ C (Filter.Eventually.of_forall (fun p => ?_))
    · exact (hm.comp measurable_update').aestronglyMeasurable
    · simpa [Real.norm_eq_abs] using hC _
  have hInt2 : Integrable
      (fun p : (ι → α) × α => f (Function.update p.1 i p.2)
        * avgCoord P i g (Function.update p.1 i p.2)) ((piμ P).prod P) := by
    obtain ⟨hm, C, hC0, hC⟩ := BddMeas.mul hf (BddMeas.avgCoord_bdd (P := P) hg i)
    refine Integrable.of_bound ?_ C (Filter.Eventually.of_forall (fun p => ?_))
    · exact (hm.comp measurable_update').aestronglyMeasurable
    · simpa [Real.norm_eq_abs] using hC _
  have hb : ∫ x, avgCoord P i f x * g x ∂(piμ P)
      = ∫ x, avgCoord P i f x * avgCoord P i g x ∂(piμ P) := by
    rw [← integral_comp_update (P := P) i
      (H := fun ω : ι → α => avgCoord P i f ω * g ω) ((BddMeas.avgCoord_bdd (P := P) hf i).mul hg).1]
    have hprod : ∫ p : (ι → α) × α, avgCoord P i f (Function.update p.1 i p.2)
          * g (Function.update p.1 i p.2) ∂((piμ P).prod P)
        = ∫ x, ∫ z, avgCoord P i f (Function.update x i z) * g (Function.update x i z)
            ∂P ∂(piμ P) := integral_prod _ hInt1
    rw [hprod]
    congr 1 with x
    have hstep : ∀ z : α, avgCoord P i f (Function.update x i z) * g (Function.update x i z)
        = avgCoord P i f x * g (Function.update x i z) := by
      intro z; rw [avgCoord_update]
    simp only [hstep]
    rw [integral_const_mul]
    simp only [avgCoord]
  have ha : ∫ x, avgCoord P i f x * avgCoord P i g x ∂(piμ P)
      = ∫ x, f x * avgCoord P i g x ∂(piμ P) := by
    rw [← integral_comp_update (P := P) i
      (H := fun ω : ι → α => f ω * avgCoord P i g ω) (hf.mul (BddMeas.avgCoord_bdd (P := P) hg i)).1]
    have hprod : ∫ p : (ι → α) × α, f (Function.update p.1 i p.2)
          * avgCoord P i g (Function.update p.1 i p.2) ∂((piμ P).prod P)
        = ∫ x, ∫ z, f (Function.update x i z) * avgCoord P i g (Function.update x i z)
            ∂P ∂(piμ P) := integral_prod _ hInt2
    rw [hprod]
    congr 1 with x
    have hstep : ∀ z : α, f (Function.update x i z) * avgCoord P i g (Function.update x i z)
        = f (Function.update x i z) * avgCoord P i g x := by
      intro z; rw [avgCoord_update]
    simp only [hstep]
    rw [integral_mul_const]
    simp only [avgCoord]
  rw [hb, ha]

/-- `A_s` is bounded when `f` is. -/
theorem BddMeas.rmarginal_bdd {f : (ι → α) → ℝ} (hf : BddMeas f) :
    ∀ s : Finset ι, BddMeas (rmarginal P s f) := by
  intro s
  induction s using Finset.induction with
  | empty => simpa using hf
  | insert i s hi ih =>
    rw [rmarginal_insert' (P := P) hi hf]
    exact BddMeas.avgCoord_bdd (P := P) ih i

/-- **`A_s` preserves the mean.** -/
theorem rmarginal_mean {f : (ι → α) → ℝ} (hf : BddMeas f) :
    ∀ s : Finset ι, ∫ x, rmarginal P s f x ∂(piμ P) = ∫ x, f x ∂(piμ P) := by
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [rmarginal_insert' (P := P) hi hf]
    rw [avgCoord_mean (P := P) i (BddMeas.rmarginal_bdd (P := P) hf s)]
    exact ih

end Analytic

/-! ## 3. The Möbius (subset-lattice) identity -/

section Mobius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Möbius inversion on the subset lattice.**  For any `X : Finset ι → β` with `β` a
commutative ring, `∑_{S ⊆ W} ∑_{U ⊆ S} (−1)^{|S|−|U|} X U = X W`. -/
theorem finset_mobius_sum {β : Type*} [CommRing β] :
    ∀ (W : Finset ι) (X : Finset ι → β),
      ∑ S ∈ W.powerset, ∑ U ∈ S.powerset,
        ((-1 : β) ^ (S.card - U.card)) * X U = X W := by
  intro W
  induction W using Finset.induction with
  | empty => intro X; simp
  | insert a V ha ih =>
    intro X
    rw [Finset.sum_powerset_insert ha, ih]
    have hsplit : ∀ S ∈ V.powerset,
        ∑ U ∈ (insert a S).powerset, ((-1 : β) ^ ((insert a S).card - U.card)) * X U
          = - (∑ U ∈ S.powerset, ((-1 : β) ^ (S.card - U.card)) * X U)
            + ∑ U ∈ S.powerset, ((-1 : β) ^ (S.card - U.card)) * X (insert a U) := by
      intro S hS
      have hSV : S ⊆ V := Finset.mem_powerset.mp hS
      have haS : a ∉ S := fun h => ha (hSV h)
      rw [Finset.sum_powerset_insert haS]
      have hcard : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem haS
      have hterm : ∀ U ∈ S.powerset,
          ((-1 : β) ^ ((insert a S).card - U.card)) * X U
            = - (((-1 : β) ^ (S.card - U.card)) * X U) := by
        intro U hU
        have hUS : U ⊆ S := Finset.mem_powerset.mp hU
        have hle : U.card ≤ S.card := Finset.card_le_card hUS
        rw [hcard, show S.card + 1 - U.card = (S.card - U.card) + 1 by omega, pow_succ]
        ring
      have hterm2 : ∀ U ∈ S.powerset,
          ((-1 : β) ^ ((insert a S).card - (insert a U).card)) * X (insert a U)
            = ((-1 : β) ^ (S.card - U.card)) * X (insert a U) := by
        intro U hU
        have hUS : U ⊆ S := Finset.mem_powerset.mp hU
        have haU : a ∉ U := fun h => haS (hUS h)
        rw [hcard, Finset.card_insert_of_notMem haU,
          show S.card + 1 - (U.card + 1) = S.card - U.card by omega]
      rw [Finset.sum_congr rfl hterm, Finset.sum_congr rfl hterm2, Finset.sum_neg_distrib]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib, ih]
    have hshift : ∑ S ∈ V.powerset, ∑ U ∈ S.powerset,
          ((-1 : β) ^ (S.card - U.card)) * X (insert a U) = X (insert a V) :=
      ih (fun U => X (insert a U))
    rw [hshift]
    abel

end Mobius

/-! ## 4. The Hoeffding components -/

section Hoeffding

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [MeasurableSpace α]
variable {P : Measure α} [IsProbabilityMeasure P]

/-- The **Hoeffding (ANOVA) component** of `f` on the coordinate set `s`:
`f_s = ∑_{T ⊆ s} (−1)^{|s|−|T|} E[f | Z_{Tᶜ}]`. -/
noncomputable def hoefficient (P : Measure α) [IsProbabilityMeasure P] (s : Finset ι)
    (f : (ι → α) → ℝ) : (ι → α) → ℝ :=
  fun x => ∑ T ∈ s.powerset, ((-1 : ℝ) ^ (s.card - T.card)) * rmarginal P Tᶜ f x

/-- **The ANOVA decomposition** restricted to a coordinate set `s`. -/
theorem sum_hoefficient {f : (ι → α) → ℝ} (s : Finset ι) (x : ι → α) :
    ∑ S ∈ s.powerset, hoefficient (P := P) S f x = rmarginal P sᶜ f x := by
  simp only [hoefficient]
  exact finset_mobius_sum s (fun T => rmarginal P Tᶜ f x)

/-- The full ANOVA decomposition of `f`. -/
theorem sum_hoefficient_univ {f : (ι → α) → ℝ} :
    ∑ S ∈ (Finset.univ : Finset ι).powerset, hoefficient (P := P) S f = f := by
  funext x
  rw [Finset.sum_apply, sum_hoefficient, Finset.compl_univ, rmarginal_empty]

/-- The empty component is the mean. -/
theorem hoefficient_empty (f : (ι → α) → ℝ) :
    hoefficient (P := P) ∅ f = fun _ => ∫ x, f x ∂(piμ P) := by
  funext x
  have h := sum_hoefficient (P := P) (f := f) (s := ∅) x
  rw [Finset.powerset_empty, Finset.sum_singleton, Finset.compl_empty, rmarginal_univ] at h
  exact h

end Hoeffding

/-! ## 5. Centring and orthogonality of the Hoeffding components -/

section Orthogonality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [MeasurableSpace α]
variable {P : Measure α} [IsProbabilityMeasure P]

/-- A function free of a coordinate is fixed by the corresponding average. -/
theorem avgCoord_eq_self_of_free {i : ι} {g : (ι → α) → ℝ}
    (h : ∀ (x : ι → α) (z : α), g (Function.update x i z) = g x) :
    avgCoord P i g = g := by
  funext x
  simp only [avgCoord]
  simp only [h x]
  rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

theorem avgCoord_idem (i : ι) (g : (ι → α) → ℝ) :
    avgCoord P i (avgCoord P i g) = avgCoord P i g := by
  funext x
  simp only [avgCoord]
  have hstep : ∀ z : α, (∫ z' : α, g (Function.update (Function.update x i z) i z') ∂P)
      = (∫ z' : α, g (Function.update x i z') ∂P) := by
    intro z
    have hfun : (fun z' : α => g (Function.update (Function.update x i z) i z'))
        = fun z' : α => g (Function.update x i z') := by
      funext z'
      rw [Function.update_idem (a := i) z z' x]
    rw [hfun]
  simp only [hstep]
  rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

/-- `A_i` applied to `A_{Tᶜ}` erases `i` from `T`. -/
theorem avgCoord_rmarginal_compl {i : ι} {T : Finset ι} {f : (ι → α) → ℝ} (hf : BddMeas f) :
    avgCoord P i (rmarginal P Tᶜ f) = rmarginal P (T.erase i)ᶜ f := by
  by_cases hi : i ∈ T
  · have hin : i ∉ Tᶜ := Finset.notMem_compl.mpr hi
    have hcompl : (T.erase i)ᶜ = insert i Tᶜ := by
      ext j
      simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]
      constructor
      · intro h
        by_cases hji : j = i
        · exact Or.inl hji
        · exact Or.inr (by simpa [hji] using h)
      · rintro (rfl | h)
        · simp [hi]
        · exact fun hcon => h hcon.2
    rw [hcompl, rmarginal_insert' (P := P) hin hf]
  · have hiT : i ∉ T := hi
    have hin : i ∈ Tᶜ := Finset.mem_compl.mpr hiT
    have hfree : ∀ (x : ι → α) (z : α),
        rmarginal P Tᶜ f (Function.update x i z) = rmarginal P Tᶜ f x :=
      fun x z => rmarginal_update_of_mem (P := P) hin f x z
    rw [Finset.erase_eq_of_notMem hiT, avgCoord_eq_self_of_free hfree]

/-- **The centring cancellation**: averaging the `s`-component over a coordinate `i ∈ s` gives
zero. -/
theorem sum_powerset_erase_eq_zero {s : Finset ι} {i : ι} (hi : i ∈ s) (Y : Finset ι → ℝ) :
    ∑ T ∈ s.powerset, ((-1 : ℝ) ^ (s.card - T.card)) * Y (T.erase i) = 0 := by
  have hs : s = insert i (s.erase i) := (Finset.insert_erase hi).symm
  rw [hs, Finset.sum_powerset_insert (Finset.notMem_erase i s), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun T hT => ?_)
  have hTsub : T ⊆ s.erase i := Finset.mem_powerset.mp hT
  have hiT : i ∉ T := fun h => Finset.notMem_erase i s (hTsub h)
  have hcard : (insert i T).card = T.card + 1 := Finset.card_insert_of_notMem hiT
  have hcardS : (insert i (s.erase i)).card = (s.erase i).card + 1 :=
    Finset.card_insert_of_notMem (Finset.notMem_erase i s)
  have hle : T.card ≤ (s.erase i).card := Finset.card_le_card hTsub
  have he1 : T.erase i = T := Finset.erase_eq_of_notMem hiT
  rw [he1, hcard, hcardS, Finset.erase_insert hiT,
    show (s.erase i).card + 1 - T.card = ((s.erase i).card - T.card) + 1 by omega,
    show (s.erase i).card + 1 - (T.card + 1) = (s.erase i).card - T.card by omega,
    pow_succ]
  ring

private lemma measurable_comp_pair {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {F : β → γ → δ} (hF : Measurable (fun p : β × γ => F p.1 p.2))
    {g1 : α → β} {g2 : α → γ} (hg1 : Measurable g1) (hg2 : Measurable g2) :
    Measurable (fun a => F (g1 a) (g2 a)) :=
  hF.comp (hg1.prodMk hg2)

/-- **`f_s` is centred in every coordinate of `s`.** -/
theorem avgCoord_hoefficient_eq_zero {s : Finset ι} {i : ι} (hi : i ∈ s)
    {f : (ι → α) → ℝ} (hf : BddMeas f) :
    avgCoord P i (hoefficient (P := P) s f) = 0 := by
  funext x
  have hslice : ∀ T ∈ s.powerset, Integrable
      (fun z : α => ((-1 : ℝ) ^ (s.card - T.card)) *
        rmarginal P Tᶜ f (Function.update x i z)) P := by
    intro T hT
    obtain ⟨hm, C, hC0, hC⟩ := BddMeas.rmarginal_bdd (P := P) hf Tᶜ
    have hmeas : Measurable (fun z : α => rmarginal P Tᶜ f (Function.update x i z)) := by
      have hjoint : Measurable
          (fun p : (ι → α) × α => rmarginal P Tᶜ f (Function.update p.1 i p.2)) :=
        hm.comp measurable_update'
      exact measurable_comp_pair (F := fun p1 p2 => rmarginal P Tᶜ f (Function.update p1 i p2))
        hjoint (measurable_const (a := x)) measurable_id
    refine Integrable.const_mul ?_ _
    exact Integrable.of_bound hmeas.aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun z => by simpa [Real.norm_eq_abs] using hC _))
  simp only [hoefficient, avgCoord]
  rw [integral_finsetSum _ hslice]
  simp only [integral_const_mul]
  have hterm : ∀ T ∈ s.powerset, (∫ z : α, rmarginal P Tᶜ f (Function.update x i z) ∂P)
      = rmarginal P (T.erase i)ᶜ f x := by
    intro T hT
    have hcongr := congrFun (avgCoord_rmarginal_compl (P := P) (i := i) (T := T) hf) x
    simpa [avgCoord] using hcongr
  rw [Finset.sum_congr rfl (fun T hT => by rw [hterm T hT])]
  exact sum_powerset_erase_eq_zero hi (fun U => rmarginal P Uᶜ f x)

/-- `f_s` is free of the coordinates not in `s`. -/
theorem hoefficient_free_of_notMem {s : Finset ι} {i : ι} (hi : i ∉ s)
    {f : (ι → α) → ℝ} (hf : BddMeas f) (x : ι → α) (z : α) :
    hoefficient (P := P) s f (Function.update x i z) = hoefficient (P := P) s f x := by
  simp only [hoefficient]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  have hTs : T ⊆ s := Finset.mem_powerset.mp hT
  have hiT : i ∉ T := fun h => hi (hTs h)
  rw [rmarginal_update_of_mem (P := P) (s := Tᶜ) (Finset.mem_compl.mpr hiT)]

/-- The Hoeffding components are bounded. -/
theorem BddMeas.hoefficient_bdd {f : (ι → α) → ℝ} (hf : BddMeas f) (s : Finset ι) :
    BddMeas (hoefficient (P := P) s f) := by
  have h : hoefficient (P := P) s f
      = fun x => ∑ T ∈ s.powerset, ((-1 : ℝ) ^ (s.card - T.card)) * rmarginal P Tᶜ f x := rfl
  rw [h]
  refine Finset.induction_on s.powerset ?_ ?_
  · exact BddMeas.zero
  · intro a t ha ih
    have hins : (fun x => ∑ T ∈ insert a t,
          ((-1 : ℝ) ^ (s.card - T.card)) * rmarginal P Tᶜ f x)
        = fun x => ((-1 : ℝ) ^ (s.card - a.card)) * rmarginal P aᶜ f x
            + ∑ T ∈ t, ((-1 : ℝ) ^ (s.card - T.card)) * rmarginal P Tᶜ f x := by
      funext x
      rw [Finset.sum_insert ha]
    rw [hins]
    exact ((BddMeas.rmarginal_bdd (P := P) hf aᶜ).const_mul _).add ih

/-- **Orthogonality**: a Hoeffding component is orthogonal to any component on a coordinate set
not containing one of its own coordinates. -/
theorem hoefficient_orthogonal {f : (ι → α) → ℝ} (hf : BddMeas f)
    {S T : Finset ι} {i : ι} (hiS : i ∈ S) (hiT : i ∉ T) :
    ∫ x, hoefficient (P := P) S f x * hoefficient (P := P) T f x ∂(piμ P) = 0 := by
  have hS := BddMeas.hoefficient_bdd (P := P) hf S
  have hT := BddMeas.hoefficient_bdd (P := P) hf T
  have hz : avgCoord P i (hoefficient (P := P) S f) = 0 :=
    avgCoord_hoefficient_eq_zero hiS hf
  have hfree : ∀ (x : ι → α) (z : α),
      hoefficient (P := P) T f (Function.update x i z) = hoefficient (P := P) T f x :=
    fun x z => hoefficient_free_of_notMem hiT hf x z
  have hfix : avgCoord P i (hoefficient (P := P) T f) = hoefficient (P := P) T f :=
    avgCoord_eq_self_of_free hfree
  have h1 : ∫ x, avgCoord P i (hoefficient (P := P) S f) x * hoefficient (P := P) T f x
        ∂(piμ P)
      = ∫ x, hoefficient (P := P) S f x * avgCoord P i (hoefficient (P := P) T f) x
        ∂(piμ P) :=
    avgCoord_integral_mul (P := P) i hS hT
  rw [hz, hfix] at h1
  simpa using h1.symm

end Orthogonality
/-! ## 6. Orthogonality for arbitrary distinct components -/

section OrthogonalityTwo

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [MeasurableSpace α]
variable {P : Measure α} [IsProbabilityMeasure P]

/-- Distinct Hoeffding components are orthogonal. -/
theorem hoefficient_orthogonal' {f : (ι → α) → ℝ} (hf : BddMeas f)
    {S T : Finset ι} (hST : S ≠ T) :
    ∫ x, hoefficient (P := P) S f x * hoefficient (P := P) T f x ∂(piμ P) = 0 := by
  by_cases h : ∃ i, i ∈ S ∧ i ∉ T
  · obtain ⟨i, hiS, hiT⟩ := h
    exact hoefficient_orthogonal (P := P) hf hiS hiT
  · push_neg at h
    have hTS : ∃ i, i ∈ T ∧ i ∉ S := by
      by_contra hcon
      push_neg at hcon
      exact hST (Finset.Subset.antisymm h hcon)
    obtain ⟨i, hiT, hiS⟩ := hTS
    have hzero := hoefficient_orthogonal (P := P) hf hiT hiS
    have hcomm : (fun x => hoefficient (P := P) S f x * hoefficient (P := P) T f x)
        = fun x => hoefficient (P := P) T f x * hoefficient (P := P) S f x := by
      funext x; exact mul_comm _ _
    rw [hcomm]
    exact hzero

/-- The components of positive order have zero mean. -/
theorem integral_hoefficient_eq_zero {s : Finset ι} (hs : s ≠ ∅) {f : (ι → α) → ℝ}
    (hf : BddMeas f) :
    ∫ x, hoefficient (P := P) s f x ∂(piμ P) = 0 := by
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  have h := avgCoord_hoefficient_eq_zero (P := P) hi hf
  have hm := avgCoord_mean (P := P) i (BddMeas.hoefficient_bdd (P := P) hf s)
  rw [h] at hm
  simp only [Pi.zero_apply, integral_zero] at hm
  exact hm.symm

end OrthogonalityTwo

/-! ## 7. The variance identity -/

section VarianceIdentity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [MeasurableSpace α]
variable {P : Measure α} [IsProbabilityMeasure P]

theorem BddMeas.memLp_two {f : (ι → α) → ℝ} (hf : BddMeas f) : MemLp f 2 (piμ P) := by
  obtain ⟨hm, C, hC0, hC⟩ := hf
  exact MemLp.of_bound hm.aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hC x))

/-- **The ANOVA / Hoeffding variance identity**:
`Var(f) = ∑_{S ≠ ∅} ‖f_S‖²`. -/
theorem variance_eq_sum_hoefficient_sq {f : (ι → α) → ℝ} (hf : BddMeas f) :
    Var[f; piμ P] = ∑ S ∈ (Finset.univ : Finset ι).powerset.erase ∅,
      ∫ x, (hoefficient (P := P) S f x) ^ 2 ∂(piμ P) := by
  set T := (Finset.univ : Finset ι).powerset.erase ∅ with hT
  set g : Finset ι → (ι → α) → ℝ := fun S => hoefficient (P := P) S f with hg
  set m : ℝ := ∫ x, f x ∂(piμ P) with hm
  have hgB : ∀ S, BddMeas (g S) := fun S => BddMeas.hoefficient_bdd (P := P) hf S
  have hmem : MemLp f 2 (Measure.pi (fun _ : ι => P)) := hf.memLp_two
  have hf_int : Integrable f (Measure.pi (fun _ : ι => P)) := hf.integrable
  have hf2_int : Integrable (fun x => (f x) ^ 2) (Measure.pi (fun _ : ι => P)) := by
    simpa [sq] using (hf.mul hf).integrable
  -- `f = m + ∑_{S ∈ T} f_S`
  have hdecomp : ∀ x, f x = m + ∑ S ∈ T, g S x := by
    intro x
    have h := congrFun (sum_hoefficient_univ (P := P) (f := f)) x
    rw [Finset.sum_apply] at h
    have hmem0 : (∅ : Finset ι) ∈ (Finset.univ : Finset ι).powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset (Finset.univ : Finset ι))
    have hsplit : ∑ S ∈ (Finset.univ : Finset ι).powerset, g S x
        = g ∅ x + ∑ S ∈ T, g S x := by
      conv_lhs => rw [← Finset.insert_erase hmem0]
      rw [Finset.sum_insert (Finset.notMem_erase ∅ _)]
    have hempty : g ∅ x = m := by
      rw [hg, hm]
      exact congrFun (hoefficient_empty (P := P) f) x
    rw [hsplit, hempty] at h
    exact h.symm
  -- `Var f = ∫ (f - m)²`
  have hvar : Var[f; piμ P] = ∫ x, (f x - m) ^ 2 ∂(piμ P) := by
    change Var[f; Measure.pi (fun _ : ι => P)]
      = ∫ x, (f x - m) ^ 2 ∂(Measure.pi (fun _ : ι => P))
    rw [ProbabilityTheory.variance_eq_sub (μ := Measure.pi (fun _ : ι => P)) hmem]
    have hexp : ∫ x, (f x - m) ^ 2 ∂(Measure.pi (fun _ : ι => P))
        = ∫ x, ((f x) ^ 2 - (2 * m) * f x) ∂(Measure.pi (fun _ : ι => P))
          + ∫ x, (m ^ 2 : ℝ) ∂(Measure.pi (fun _ : ι => P)) := by
      rw [← integral_add]
      · exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by ring))
      · exact hf2_int.sub (hf_int.const_mul (2 * m))
      · exact integrable_const _
    rw [hexp, integral_sub hf2_int (hf_int.const_mul (2 * m)), integral_const_mul,
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
      show (∫ x, f x ∂(Measure.pi (fun _ : ι => P))) = m from hm.symm]
    simp only [Pi.pow_apply]
    ring
  -- rewrite the variance as the integral of the square of the sum
  have hvar2 : Var[f; piμ P] = ∫ x, (∑ S ∈ T, g S x) ^ 2 ∂(piμ P) := by
    rw [hvar]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by
      have hsub : f x - m = ∑ S ∈ T, g S x := by rw [hdecomp x]; ring
      show (f x - m) ^ 2 = (∑ S ∈ T, g S x) ^ 2
      rw [hsub]))
  rw [hvar2]
  -- expand the square
  have hexpand : ∫ x, (∑ S ∈ T, g S x) ^ 2 ∂(piμ P)
      = ∑ S ∈ T, ∑ S' ∈ T, ∫ x, g S x * g S' x ∂(piμ P) := by
    rw [show ∫ x, (∑ S ∈ T, g S x) ^ 2 ∂(piμ P)
        = ∫ x, ∑ S ∈ T, ∑ S' ∈ T, g S x * g S' x ∂(piμ P) from
      integral_congr_ae (Filter.Eventually.of_forall (fun x => by
        simp only [sq, Finset.sum_mul_sum]))]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl (fun S hS => ?_)
      rw [integral_finsetSum]
      intro S' hS'
      exact (BddMeas.mul (hgB S) (hgB S')).integrable
    · intro S hS
      exact integrable_finsetSum _ (fun S' hS' => (BddMeas.mul (hgB S) (hgB S')).integrable)
  rw [hexpand]
  -- kill the off-diagonal terms
  have hdiag : ∀ S ∈ T, ∑ S' ∈ T, ∫ x, g S x * g S' x ∂(piμ P)
      = ∫ x, g S x * g S x ∂(piμ P) := by
    intro S hS
    refine Finset.sum_eq_single S ?_ ?_
    · intro S' hS' hne
      have hne' : S ≠ S' := fun h => hne h.symm
      have hzero := hoefficient_orthogonal' (P := P) hf hne'
      simpa [hg] using hzero
    · intro hSnot
      exact absurd hS hSnot
  rw [Finset.sum_congr rfl hdiag]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x => by ring))

end VarianceIdentity
/-! ## 8. The P12 signed gap -/

section P12

/-- The signed P12 gap is bounded and measurable (bounded by `17/16`). -/
theorem p12GapS_bddMeas (n : ℕ) :
    BddMeas (ι := Fin n) (α := Fin 2 → ℝ) (p12GapS n) :=
  ⟨measurable_p12GapS n, 17 / 16, by norm_num, fun ω => p12GapS_bounded n ω⟩

/-- **The ANOVA decomposition of the P12 signed gap**: `gap = ∑_S f_S` on the nose. -/
theorem p12GapS_eq_sum_hoefficient (n : ℕ) (ω : Fin n → Fin 2 → ℝ) :
    p12GapS n ω
      = ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          hoefficient (P := cvmP 2) S (p12GapS n) ω := by
  have h := congrFun (sum_hoefficient_univ (P := cvmP 2) (f := p12GapS n)) ω
  rw [Finset.sum_apply] at h
  exact h.symm

/-- The `L²` energy of the components indexed by a family of coordinate sets. -/
noncomputable def p12Energy (n : ℕ) (T : Finset (Finset (Fin n))) : ℝ :=
  ∑ S ∈ T, (∫ x, (hoefficient (P := cvmP 2) S (p12GapS n) x) ^ 2
    ∂(cvmSampleMeasure 2 n) : ℝ)

/-- **The ANOVA variance identity for the P12 signed gap**:
`Var(gap) = ∑_{S ≠ ∅} ‖f_S‖²`, written as the total energy of the positive-order components. -/
theorem p12GapS_variance_eq_energy (n : ℕ) :
    Var[fun ω : Fin n → Fin 2 → ℝ => p12GapS n ω; cvmSampleMeasure 2 n]
      = p12Energy n ((Finset.univ : Finset (Fin n)).powerset.erase ∅) :=
  variance_eq_sum_hoefficient_sq (P := cvmP 2) (p12GapS_bddMeas n)

/-- Splitting the energy into a sub-family and its complement. -/
theorem p12Energy_split (n : ℕ) (T : Finset (Finset (Fin n))) (p : Finset (Fin n) → Prop)
    [DecidablePred p] :
    p12Energy n T = p12Energy n (T.filter p) + p12Energy n (T.filter (fun S => ¬ p S)) := by
  unfold p12Energy
  rw [← Finset.sum_filter_add_sum_filter_not (s := T) (p := p)]

/-- The order-1 energy: the components of order at most one (the empty set is not in the
positive-order family, so these are the singletons). -/
noncomputable def p12Order1Energy (n : ℕ) : ℝ :=
  p12Energy n (((Finset.univ : Finset (Fin n)).powerset.erase ∅).filter (fun S => S.card ≤ 1))

/-- The higher-order energy: the components of order at least two. -/
noncomputable def p12HigherEnergy (n : ℕ) : ℝ :=
  p12Energy n (((Finset.univ : Finset (Fin n)).powerset.erase ∅).filter (fun S => ¬ S.card ≤ 1))

/-- **The order-1 / higher-order split of the gap variance.** -/
theorem p12GapS_variance_eq_order1_add_higher (n : ℕ) :
    Var[fun ω : Fin n → Fin 2 → ℝ => p12GapS n ω; cvmSampleMeasure 2 n]
      = p12Order1Energy n + p12HigherEnergy n := by
  rw [p12GapS_variance_eq_energy]
  exact p12Energy_split n _ (fun S => S.card ≤ 1)

/-- The order-1 energy really is the sum over the singletons. -/
theorem p12Order1Energy_eq_sum_singletons (n : ℕ) :
    p12Order1Energy n
      = ∑ i : Fin n, ∫ x, (hoefficient (P := cvmP 2) {i} (p12GapS n) x) ^ 2
          ∂(cvmSampleMeasure 2 n) := by
  have hset : (((Finset.univ : Finset (Fin n)).powerset.erase ∅).filter
        (fun S => S.card ≤ 1))
      = (Finset.univ : Finset (Fin n)).image (fun i => ({i} : Finset (Fin n))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset, Finset.mem_univ,
      true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨hne, _⟩, hcard⟩
      have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have h1 : S.card = 1 := by omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      exact ⟨i, hi.symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨by simp, by simp⟩, by simp⟩
  unfold p12Order1Energy p12Energy
  rw [hset, Finset.sum_image (fun i _ j _ hij => by simpa using hij)]

end P12
/-! ## 9. Conditional rate statements for the P12 gap

The two analytic inputs below are the ones that are still open in the paper.  They are stated
`Prop`-valued, and the rate theorems are proved *from* them, so nothing here is assumed that is
not explicitly named. -/

section P12Rates

/-- **Order-1 input.**  Every singleton component has `L²` energy at most `C/n⁴`.  This is what
the per-coordinate covariance estimate `|Cov(gap, h(Z_i))| ≤ C/n⁴` delivers, via the projection
identity `‖f_{i}‖² = Cov(gap, f_{i})`. -/
def p12Order1Input : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i : Fin n,
    ∫ x, (hoefficient (P := cvmP 2) {i} (p12GapS n) x) ^ 2 ∂(cvmSampleMeasure 2 n)
      ≤ C / (n : ℝ) ^ 4

/-- **Higher-order input.**  The total energy of the components of order `≥ 2` is at most
`C/n³`.  Unlike the order-1 input this is a bound on a *sum*, not on single components. -/
def p12HigherInput : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → p12HigherEnergy n ≤ C / (n : ℝ) ^ 3

/-- **The order-1 energy bound from the order-1 input**: `∑_{|S|=1} ‖f_S‖² ≤ n·(C/n⁴) = C/n³`. -/
theorem p12Order1Energy_le_of_input (h : p12Order1Input) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → p12Order1Energy n ≤ C / (n : ℝ) ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := h
  refine ⟨C, hC0, fun n hn => ?_⟩
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [p12Order1Energy_eq_sum_singletons]
  calc ∑ i : Fin n, ∫ x, (hoefficient (P := cvmP 2) {i} (p12GapS n) x) ^ 2
        ∂(cvmSampleMeasure 2 n)
      ≤ ∑ _i : Fin n, C / (n : ℝ) ^ 4 := Finset.sum_le_sum (fun i _ => hC n hn i)
    _ = (n : ℝ) * (C / (n : ℝ) ^ 4) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = C / (n : ℝ) ^ 3 := by
        field_simp

/-- **The variance bound from the two inputs**: `Var(gap) = (order-1) + (higher) ≤ C/n³`. -/
theorem p12GapS_variance_le_of_inputs (h1 : p12Order1Input) (h2 : p12HigherInput) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n →
      Var[fun ω : Fin n → Fin 2 → ℝ => p12GapS n ω; cvmSampleMeasure 2 n]
        ≤ C / (n : ℝ) ^ 3 := by
  obtain ⟨C1, hC10, hC1⟩ := p12Order1Energy_le_of_input h1
  obtain ⟨C2, hC20, hC2⟩ := h2
  refine ⟨C1 + C2, by positivity, fun n hn => ?_⟩
  rw [p12GapS_variance_eq_order1_add_higher]
  have hsum : p12Order1Energy n + p12HigherEnergy n
      ≤ C1 / (n : ℝ) ^ 3 + C2 / (n : ℝ) ^ 3 :=
    add_le_add (hC1 n hn) (hC2 n hn)
  calc p12Order1Energy n + p12HigherEnergy n
      ≤ C1 / (n : ℝ) ^ 3 + C2 / (n : ℝ) ^ 3 := hsum
    _ = (C1 + C2) / (n : ℝ) ^ 3 := by rw [add_div]

/-- **The variance bound alone gives the absolute-gap variance bound** up to the mean term:
`Var|gap| ≤ Var(gap) + (E|gap|)²`.  Combined with `p12_gap_mean_input` from
`BivariateIndependenceCvMTier2` this converts `Var(gap) ≤ C/n³` into `p12_projection_input`. -/
theorem p12_variance_abs_le (n : ℕ) (hn : 1 ≤ n) :
    Var[p12AbsGap n; cvmSampleMeasure 2 n]
      ≤ Var[fun ω : Fin n → Fin 2 → ℝ => p12GapS n ω; cvmSampleMeasure 2 n]
        + (∫ ω, p12AbsGap n ω ∂(cvmSampleMeasure 2 n)) ^ 2 := by
  have hfun : p12AbsGap n = fun ω => |p12GapS n ω| := funext (fun ω => p12AbsGap_eq_abs n ω)
  have hmem : MemLp (fun ω : Fin n → Fin 2 → ℝ => p12GapS n ω) 2 (cvmSampleMeasure 2 n) :=
    (p12GapS_bddMeas n).memLp_two
  have hmemabs : MemLp (p12AbsGap n) 2 (cvmSampleMeasure 2 n) := by
    rw [hfun]
    exact hmem.abs
  have h1 : Var[p12AbsGap n; cvmSampleMeasure 2 n]
      = ∫ ω, (p12AbsGap n ω) ^ 2 ∂(cvmSampleMeasure 2 n)
        - (∫ ω, p12AbsGap n ω ∂(cvmSampleMeasure 2 n)) ^ 2 := by
    rw [ProbabilityTheory.variance_eq_sub (μ := cvmSampleMeasure 2 n) hmemabs]
    simp only [Pi.pow_apply]
  have h2 : Var[fun ω : Fin n → Fin 2 → ℝ => p12GapS n ω; cvmSampleMeasure 2 n]
      = ∫ ω, (p12GapS n ω) ^ 2 ∂(cvmSampleMeasure 2 n)
        - (∫ ω, p12GapS n ω ∂(cvmSampleMeasure 2 n)) ^ 2 := by
    rw [ProbabilityTheory.variance_eq_sub (μ := cvmSampleMeasure 2 n) hmem]
    simp only [Pi.pow_apply]
  have hsq : ∫ ω, (p12AbsGap n ω) ^ 2 ∂(cvmSampleMeasure 2 n)
      = ∫ ω, (p12GapS n ω) ^ 2 ∂(cvmSampleMeasure 2 n) := by
    rw [hfun]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun ω => by
      simp only [sq, abs_mul_abs_self]))
  rw [h1, h2, hsq]
  have hB : |∫ ω, p12GapS n ω ∂(cvmSampleMeasure 2 n)|
      ≤ ∫ ω, p12AbsGap n ω ∂(cvmSampleMeasure 2 n) := by
    calc |∫ ω, p12GapS n ω ∂(cvmSampleMeasure 2 n)|
        ≤ ∫ ω, |p12GapS n ω| ∂(cvmSampleMeasure 2 n) := abs_integral_le_integral_abs
      _ = ∫ ω, p12AbsGap n ω ∂(cvmSampleMeasure 2 n) := by rw [hfun]
  have hBnn : 0 ≤ ∫ ω, p12AbsGap n ω ∂(cvmSampleMeasure 2 n) :=
    integral_nonneg (fun ω => abs_nonneg _)
  have hBC : (∫ ω, p12GapS n ω ∂(cvmSampleMeasure 2 n)) ^ 2
      ≤ (∫ ω, p12AbsGap n ω ∂(cvmSampleMeasure 2 n)) ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg hBnn]
    exact hB
  nlinarith [hBC]

end P12Rates

end SteinGate
