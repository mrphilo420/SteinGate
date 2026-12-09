/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P12: order-1 projection identity, covariance input, and the fourth-moment bound

Companion to `CvM/AnovaVariance.lean`.  This module adds

* `rmarginal_idem`, `rmarginal_mul_self`, `rmarginal_integral_mul_self` — the projection
  identity `‖A_s f‖² = ⟨A_s f, f⟩` for a general coordinate set `s`;
* `eq_of_free` — a function free on `s` depends only on the coordinates in `sᶜ`;
* `hoefficient_singleton_eq` — the order-1 component `f_{i} = A_{iᶜ} f − E[f] = E[f | Z_i] − E[f]`;
* `p12_singleton_energy_eq_cov` — `‖f_{i}‖² = Cov(gap, f_{i})`;
* `p12CovInput`, `p12Order1Input_of_covInput` — the covariance input gives the order-1 energy
  input, with explicit constants;
* `p12_variance_le_of_fourth`, `p12_projection_input_of_fourth` — `Var ≤ √(E gap⁴)`.

## Roadmap

`✔` projection identity, order-1 reduction, fourth-moment bound
`⏳` the `condExp` identification (see `CvM/AnovaCondExp.lean`)
-/

import Mathlib
import SteinGate.CvM.AnovaVariance

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace SteinGate

/-! ## 1. Idempotence and the projection identity for a general coordinate set -/

section Projection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [MeasurableSpace α]
variable {P : Measure α} [IsProbabilityMeasure P]

/-- `A_s` is idempotent. -/
theorem rmarginal_idem {f : (ι → α) → ℝ} (hf : BddMeas f) :
    ∀ s : Finset ι, rmarginal P s (rmarginal P s f) = rmarginal P s f := by
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [rmarginal_insert' (P := P) hi (BddMeas.rmarginal_bdd (P := P) hf (insert i s))]
    rw [rmarginal_insert' (P := P) hi hf]
    rw [rmarginal_avgCoord_comm (P := P) hi (BddMeas.rmarginal_bdd (P := P) hf s)]
    rw [ih, avgCoord_idem]

/-- **Projection identity for a general coordinate set**: `A_s` is an orthogonal projection. -/
theorem rmarginal_mul_self :
    ∀ (s : Finset ι) {f g : (ι → α) → ℝ}, BddMeas f → BddMeas g →
      ∫ x, rmarginal P s f x * rmarginal P s g x ∂(piμ P)
        = ∫ x, f x * rmarginal P s g x ∂(piμ P) := by
  intro s
  induction s using Finset.induction with
  | empty => intro f g hf hg; simp
  | insert i s hi ih =>
    intro f g hf hg
    rw [rmarginal_insert' (P := P) hi hf, rmarginal_insert' (P := P) hi hg]
    have hproj := avgCoord_integral_mul (P := P) i
      (BddMeas.rmarginal_bdd (P := P) hf s)
      (BddMeas.avgCoord_bdd (P := P) (BddMeas.rmarginal_bdd (P := P) hg s) i)
    rw [hproj, avgCoord_idem]
    rw [← rmarginal_avgCoord_comm (P := P) hi hg]
    exact ih hf (BddMeas.avgCoord_bdd (P := P) hg i)

/-- **`‖A_s f‖² = ⟨A_s f, f⟩`**: the energy of a projection is its pairing with `f`. -/
theorem rmarginal_integral_mul_self {f : (ι → α) → ℝ} (hf : BddMeas f) (s : Finset ι) :
    ∫ x, rmarginal P s f x * f x ∂(piμ P)
      = ∫ x, (rmarginal P s f x) ^ 2 ∂(piμ P) := by
  have hidem := rmarginal_idem (P := P) hf s
  have h := rmarginal_mul_self (P := P) s hf (BddMeas.rmarginal_bdd (P := P) hf s)
  rw [hidem] at h
  calc ∫ x, rmarginal P s f x * f x ∂(piμ P)
      = ∫ x, f x * rmarginal P s f x ∂(piμ P) :=
        integral_congr_ae (Filter.Eventually.of_forall (fun x => mul_comm _ _))
    _ = ∫ x, rmarginal P s f x * rmarginal P s f x ∂(piμ P) := h.symm
    _ = ∫ x, (rmarginal P s f x) ^ 2 ∂(piμ P) :=
        integral_congr_ae (Filter.Eventually.of_forall (fun x => (sq _).symm))

/-- A function free on `s` depends only on the coordinates in `sᶜ`. -/
theorem eq_of_free {f : (ι → α) → ℝ} :
    ∀ (s : Finset ι), (∀ i ∈ s, ∀ (x : ι → α) (z : α), f (Function.update x i z) = f x) →
      ∀ x y : ι → α, (∀ i ∉ s, x i = y i) → f x = f y := by
  intro s
  induction s using Finset.induction with
  | empty =>
    intro h x y hxy
    have hxy' : x = y := funext (fun i => hxy i (Finset.notMem_empty i))
    rw [hxy']
  | insert a s' ha ih =>
    intro h x y hxy
    have hfre : ∀ i ∈ s', ∀ (x : ι → α) (z : α), f (Function.update x i z) = f x :=
      fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hxy' : ∀ i ∉ s', x i = (Function.update y a (x a)) i := by
      intro i hi
      by_cases hia : i = a
      · subst hia; rw [Function.update_self]
      · rw [Function.update_of_ne (show i ≠ a from hia) (x a) y]
        exact hxy i (by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hia, hi⟩)
    calc f x = f (Function.update y a (x a)) := ih hfre x _ hxy'
      _ = f y := h a (Finset.mem_insert_self a s') y (x a)

end Projection

/-! ## 2. The order-1 component is `E[f | Z_i] − E[f]` -/

section OrderOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : Type*} [MeasurableSpace α]
variable {P : Measure α} [IsProbabilityMeasure P]

/-- **The singleton Hoeffding component**: `f_{i} = A_{iᶜ} f − ∫ f`. -/
theorem hoefficient_singleton_eq (f : (ι → α) → ℝ) (i : ι) :
    hoefficient (P := P) {i} f
      = fun x => rmarginal P ({i} : Finset ι)ᶜ f x - ∫ z, f z ∂(piμ P) := by
  funext x
  show hoefficient (P := P) (insert i ∅) f x
    = rmarginal P (insert i ∅)ᶜ f x - ∫ z, f z ∂(piμ P)
  have h := sum_hoefficient (P := P) (f := f) (s := (insert i ∅ : Finset ι)) x
  rw [Finset.sum_powerset_insert (Finset.notMem_empty i),
    Finset.powerset_empty, Finset.sum_singleton, Finset.sum_singleton] at h
  have hempty : hoefficient (P := P) ∅ f x = ∫ z, f z ∂(piμ P) :=
    congrFun (hoefficient_empty (P := P) f) x
  rw [hempty] at h
  exact eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact h)

private lemma measurable_comp_pair_anova {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {F : β → γ → δ} (hF : Measurable (fun p : β × γ => F p.1 p.2))
    {g1 : α → β} {g2 : α → γ} (hg1 : Measurable g1) (hg2 : Measurable g2) :
    Measurable (fun a => F (g1 a) (g2 a)) :=
  hF.comp (hg1.prodMk hg2)

/-- A uniform bound on the coordinate marginal. -/
theorem abs_rmarginal_le {f : (ι → α) → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hm : Measurable f)
    (hC : ∀ x, |f x| ≤ C) :
    ∀ (s : Finset ι) (x : ι → α), |rmarginal P s f x| ≤ C := by
  intro s
  induction s using Finset.induction with
  | empty => intro x; simpa using hC x
  | insert i s hi ih =>
    intro x
    have hfs : BddMeas f := ⟨hm, C, hC0, hC⟩
    rw [rmarginal_insert' (P := P) hi hfs]
    simp only [avgCoord]
    refine (abs_integral_le_integral_abs).trans ?_
    have hmeas : Measurable (fun z : α => |rmarginal P s f (Function.update x i z)|) := by
      have hjoint : Measurable
          (fun p : (ι → α) × α => |rmarginal P s f (Function.update p.1 i p.2)|) :=
        (Measurable.rmarginal hm s).comp measurable_update' |>.abs
      exact measurable_comp_pair_anova
        (F := fun p1 p2 => |rmarginal P s f (Function.update p1 i p2)|)
        hjoint (measurable_const (a := x)) measurable_id
    calc ∫ z, |rmarginal P s f (Function.update x i z)| ∂P ≤ ∫ _z, C ∂P := by
          apply integral_mono
          · exact Integrable.of_bound hmeas.aestronglyMeasurable C
              (Filter.Eventually.of_forall (fun z => by simpa [Real.norm_eq_abs] using ih _))
          · exact integrable_const C
          · exact fun z => ih _
      _ = C := by rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

/-- A uniform bound on the mean. -/
theorem abs_integral_le_of_bound {f : (ι → α) → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hm : Measurable f)
    (hC : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂(piμ P)| ≤ C := by
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ x, |f x| ∂(piμ P) ≤ ∫ _x, C ∂(piμ P) := by
        apply integral_mono
        · exact Integrable.of_bound hm.abs.aestronglyMeasurable C
            (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hC x))
        · exact integrable_const C
        · exact fun x => hC x
    _ = C := by rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

end OrderOne

/-! ## 3. The P12 order-1 energy is a covariance -/

section P12OrderOne

/-- **`‖f_{i}‖² = Cov(gap, f_{i})`**: the order-1 energy is the pairing of the gap with its own
`Z_i`-projection (which equals the covariance, because `∫ f_{i} = 0`). -/
theorem p12_singleton_energy_eq_cov (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    ∫ x, (hoefficient (P := cvmP 2) {i} (p12GapS n) x) ^ 2 ∂(cvmSampleMeasure 2 n)
      = ∫ ω, p12GapS n ω * hoefficient (P := cvmP 2) {i} (p12GapS n) ω
        ∂(cvmSampleMeasure 2 n) := by
  change ∫ x, (hoefficient (P := cvmP 2) {i} (p12GapS n) x) ^ 2 ∂(piμ (cvmP 2))
      = ∫ ω, p12GapS n ω * hoefficient (P := cvmP 2) {i} (p12GapS n) ω ∂(piμ (cvmP 2))
  set A : (Fin n → Fin 2 → ℝ) → ℝ :=
    rmarginal (cvmP 2) ({i} : Finset (Fin n))ᶜ (p12GapS n) with hA
  set m : ℝ := ∫ z, p12GapS n z ∂(piμ (cvmP 2)) with hm
  have hf : BddMeas (ι := Fin n) (α := Fin 2 → ℝ) (p12GapS n) := p12GapS_bddMeas n
  have hAb : BddMeas A := BddMeas.rmarginal_bdd (P := cvmP 2) hf _
  have hcomp : hoefficient (P := cvmP 2) {i} (p12GapS n) = fun x => A x - m :=
    hoefficient_singleton_eq (P := cvmP 2) (f := p12GapS n) i
  rw [hcomp]
  simp only [Pi.sub_apply]
  have hmA : ∫ x, A x ∂(piμ (cvmP 2)) = m := by
    rw [hm]
    exact rmarginal_mean (P := cvmP 2) hf _
  have hproj : ∫ x, p12GapS n x * A x ∂(piμ (cvmP 2))
      = ∫ x, (A x) ^ 2 ∂(piμ (cvmP 2)) :=
    calc ∫ x, p12GapS n x * A x ∂(piμ (cvmP 2))
        = ∫ x, A x * p12GapS n x ∂(piμ (cvmP 2)) :=
          integral_congr_ae (Filter.Eventually.of_forall (fun x => mul_comm _ _))
      _ = ∫ x, (A x) ^ 2 ∂(piμ (cvmP 2)) :=
          rmarginal_integral_mul_self (P := cvmP 2) hf _
  have hInt2 : Integrable (fun x => (A x) ^ 2) (piμ (cvmP 2)) := by
    simpa [sq] using (BddMeas.mul hAb hAb).integrable
  have hInt2m : Integrable (fun x => (2 * m) * A x) (piμ (cvmP 2)) :=
    hAb.integrable.const_mul _
  have hIntfm : Integrable (fun x => p12GapS n x * m) (piμ (cvmP 2)) :=
    hf.integrable.mul_const m
  have hL1 : ∫ x, (A x - m) ^ 2 ∂(piμ (cvmP 2))
      = ∫ x, ((A x) ^ 2 - (2 * m) * A x) ∂(piμ (cvmP 2))
        + ∫ _x : Fin n → Fin 2 → ℝ, (m ^ 2 : ℝ) ∂(piμ (cvmP 2)) := by
    rw [show ∫ x, (A x - m) ^ 2 ∂(piμ (cvmP 2))
        = ∫ x, ((A x) ^ 2 - (2 * m) * A x + m ^ 2) ∂(piμ (cvmP 2)) from
      integral_congr_ae (Filter.Eventually.of_forall (fun x => by ring))]
    exact integral_add (μ := piμ (cvmP 2))
      (f := fun x => (A x) ^ 2 - (2 * m) * A x) (g := fun _ => (m ^ 2 : ℝ))
      (hInt2.sub hInt2m) (integrable_const (m ^ 2))
  have hL2 : ∫ x, (A x - m) ^ 2 ∂(piμ (cvmP 2))
      = (∫ x, (A x) ^ 2 ∂(piμ (cvmP 2))) - m ^ 2 := by
    rw [hL1, integral_sub hInt2 hInt2m, integral_const_mul, hmA, integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  have hR : ∫ ω, p12GapS n ω * (A ω - m) ∂(piμ (cvmP 2))
      = (∫ ω, p12GapS n ω * A ω ∂(piμ (cvmP 2))) - m * m := by
    rw [show (fun ω => p12GapS n ω * (A ω - m))
        = fun ω => p12GapS n ω * A ω - p12GapS n ω * m from by funext ω; ring]
    rw [integral_sub (BddMeas.mul hf hAb |>.integrable) hIntfm, integral_mul_const, ← hm]
  rw [hL2, hR, hproj]
  ring

end P12OrderOne

/-! ## 4. The covariance input implies the order-1 input -/

section CovInput

/-- **The covariance input**: every unit-bounded function of a single observation is nearly
uncorrelated with the gap, with error `O(n⁻⁴)`.  This is the per-coordinate covariance estimate
that the P12 analysis is trying to prove. -/
def p12CovInput : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i : Fin n, ∀ g : (Fin 2 → ℝ) → ℝ,
    (∀ z, |g z| ≤ 1) →
      |∫ ω, p12GapS n ω * g (ω i) ∂(cvmSampleMeasure 2 n)
        - (∫ ω, p12GapS n ω ∂(cvmSampleMeasure 2 n)) * (∫ z, g z ∂(cvmP 2))|
        ≤ C / (n : ℝ) ^ 4

/-- The order-1 component `f_{i}` as a top-level function. -/
noncomputable def p12SingletonComp (n : ℕ) (i : Fin n) : (Fin n → Fin 2 → ℝ) → ℝ :=
  hoefficient (P := cvmP 2) {i} (p12GapS n)

/-- The profile of `f_{i}` as a function of the single coordinate `i`. -/
noncomputable def p12SingletonProfile (n : ℕ) (i : Fin n) (z : Fin 2 → ℝ) : ℝ :=
  p12SingletonComp n i (fun _ => z)

theorem p12SingletonComp_eq_profile (n : ℕ) (i : Fin n) (x : Fin n → Fin 2 → ℝ) :
    p12SingletonComp n i x = p12SingletonProfile n i (x i) := by
  have hf : BddMeas (ι := Fin n) (α := Fin 2 → ℝ) (p12GapS n) := p12GapS_bddMeas n
  unfold p12SingletonProfile p12SingletonComp
  refine eq_of_free ({i} : Finset (Fin n))ᶜ ?_ x (fun _ => x i) ?_
  · intro j hj x z
    exact hoefficient_free_of_notMem (P := cvmP 2) (s := {i})
      (by simpa using hj) hf x z
  · intro j hj
    simp only [Finset.mem_compl, not_not, Finset.mem_singleton] at hj
    subst hj
    rfl

theorem measurable_p12SingletonProfile (n : ℕ) (i : Fin n) :
    Measurable (p12SingletonProfile n i) := by
  have hc : Measurable (p12SingletonComp n i) :=
    (BddMeas.hoefficient_bdd (P := cvmP 2) (p12GapS_bddMeas n) {i}).1
  have hd : Measurable (fun z : Fin 2 → ℝ => (fun _ : Fin n => z : Fin n → Fin 2 → ℝ)) :=
    Measurable.of_eval (fun _ => measurable_id)
  exact hc.comp hd

theorem p12SingletonProfile_bound (n : ℕ) (i : Fin n) (z : Fin 2 → ℝ) :
    |p12SingletonProfile n i z| ≤ 17 / 8 := by
  have hm : Measurable (p12GapS n) := measurable_p12GapS n
  have hbound : ∀ x, |p12GapS n x| ≤ 17 / 16 := fun x => p12GapS_bounded n x
  have h1 : |rmarginal (cvmP 2) ({i} : Finset (Fin n))ᶜ (p12GapS n) (fun _ => z)| ≤ 17 / 16 :=
    abs_rmarginal_le (P := cvmP 2) (by norm_num) hm hbound _ _
  have h2 : |∫ x, p12GapS n x ∂(cvmSampleMeasure 2 n)| ≤ 17 / 16 :=
    abs_integral_le_of_bound (P := cvmP 2) (by norm_num) hm hbound
  unfold p12SingletonProfile p12SingletonComp
  rw [hoefficient_singleton_eq (P := cvmP 2) (f := p12GapS n) i]
  simp only
  calc |rmarginal (cvmP 2) ({i} : Finset (Fin n))ᶜ (p12GapS n) (fun _ => z)
        - ∫ x, p12GapS n x ∂(cvmSampleMeasure 2 n)|
      ≤ |rmarginal (cvmP 2) ({i} : Finset (Fin n))ᶜ (p12GapS n) (fun _ => z)|
        + |∫ x, p12GapS n x ∂(cvmSampleMeasure 2 n)| := abs_sub _ _
    _ ≤ 17 / 16 + 17 / 16 := by linarith
    _ = 17 / 8 := by norm_num

theorem p12SingletonProfile_mean (n : ℕ) (i : Fin n) :
    ∫ z, p12SingletonProfile n i z ∂(cvmP 2) = 0 := by
  rw [← MeasureTheory.integral_comp_eval
    (μ := fun _ : Fin n => cvmP 2) (i := i)
    (f := p12SingletonProfile n i) (measurable_p12SingletonProfile n i).aestronglyMeasurable]
  rw [show ∫ x, p12SingletonProfile n i (x i) ∂(piμ (cvmP 2))
      = ∫ x, p12SingletonComp n i x ∂(piμ (cvmP 2)) from
    integral_congr_ae (Filter.Eventually.of_forall
      (fun x => (p12SingletonComp_eq_profile n i x).symm))]
  exact integral_hoefficient_eq_zero (P := cvmP 2) (s := {i}) (by simp)
    (p12GapS_bddMeas n)

theorem p12SingletonComp_mul_profile (n : ℕ) (i : Fin n) :
    ∫ ω, p12GapS n ω * p12SingletonComp n i ω ∂(cvmSampleMeasure 2 n)
      = ∫ ω, p12GapS n ω * p12SingletonProfile n i (ω i) ∂(cvmSampleMeasure 2 n) :=
  integral_congr_ae (Filter.Eventually.of_forall (fun ω => by
    show p12GapS n ω * p12SingletonComp n i ω
      = p12GapS n ω * p12SingletonProfile n i (ω i)
    rw [p12SingletonComp_eq_profile]))

/-- **The covariance input gives the order-1 energy input**, with constant `(17/8)·C`. -/
theorem p12Order1Input_of_covInput (h : p12CovInput) : p12Order1Input := by
  obtain ⟨C, hC0, hC⟩ := h
  refine ⟨(17 / 8) * C, by positivity, fun n hn i => ?_⟩
  have hBpos : (0 : ℝ) < 17 / 8 := by norm_num
  rw [p12_singleton_energy_eq_cov n hn i]
  rw [show hoefficient (P := cvmP 2) {i} (p12GapS n) = p12SingletonComp n i from rfl]
  rw [p12SingletonComp_mul_profile n i]
  change ∫ ω, p12GapS n ω * p12SingletonProfile n i (ω i) ∂(piμ (cvmP 2))
      ≤ ((17 / 8) * C) / (n : ℝ) ^ 4
  have htest : ∀ z : Fin 2 → ℝ, |p12SingletonProfile n i z / (17 / 8)| ≤ 1 := by
    intro z
    rw [abs_div, abs_of_pos hBpos, div_le_one hBpos]
    exact p12SingletonProfile_bound n i z
  have hcov := hC n hn i (fun z => p12SingletonProfile n i z / (17 / 8)) htest
  -- the mean of the rescaled profile vanishes
  have hmean0 : ∫ z, p12SingletonProfile n i z / (17 / 8) ∂(cvmP 2) = 0 := by
    rw [integral_div, p12SingletonProfile_mean n i]
    simp
  -- rewrite the covariance expression into the rescaled gap/profile integral
  have hlin : ∫ ω, p12GapS n ω * (p12SingletonProfile n i (ω i) / (17 / 8))
        ∂(piμ (cvmP 2))
      = (1 / (17 / 8)) * ∫ ω, p12GapS n ω * p12SingletonProfile n i (ω i)
          ∂(piμ (cvmP 2)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun ω => by ring))
  change |∫ ω, p12GapS n ω * (p12SingletonProfile n i (ω i) / (17 / 8))
        ∂(piμ (cvmP 2))
      - (∫ ω, p12GapS n ω ∂(piμ (cvmP 2))) * (∫ z, p12SingletonProfile n i z / (17 / 8)
        ∂(cvmP 2))| ≤ C / (n : ℝ) ^ 4 at hcov
  rw [hmean0, mul_zero, sub_zero, hlin, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (17 / 8))] at hcov
  have hkey : |∫ ω, p12GapS n ω * p12SingletonProfile n i (ω i) ∂(piμ (cvmP 2))|
      ≤ (17 / 8) * (C / (n : ℝ) ^ 4) := by
    have h2 := mul_le_mul_of_nonneg_left hcov (le_of_lt (by norm_num : (0 : ℝ) < 17 / 8))
    have h3 : (17 : ℝ) / 8
          * ((1 / (17 / 8)) * |∫ ω, p12GapS n ω * p12SingletonProfile n i (ω i)
              ∂(piμ (cvmP 2))|)
        = |∫ ω, p12GapS n ω * p12SingletonProfile n i (ω i) ∂(piμ (cvmP 2))| := by
      field_simp
    rwa [h3] at h2
  have hnonneg : 0 ≤ ∫ ω, p12GapS n ω * p12SingletonProfile n i (ω i)
      ∂(piμ (cvmP 2)) := by
    change 0 ≤ ∫ ω, p12GapS n ω * p12SingletonProfile n i (ω i) ∂(cvmSampleMeasure 2 n)
    rw [← p12SingletonComp_mul_profile n i]
    change 0 ≤ ∫ ω, p12GapS n ω * hoefficient (P := cvmP 2) {i} (p12GapS n) ω
      ∂(cvmSampleMeasure 2 n)
    rw [← p12_singleton_energy_eq_cov n hn i]
    exact integral_nonneg (fun x => sq_nonneg _)
  calc ∫ ω, p12GapS n ω * p12SingletonProfile n i (ω i) ∂(piμ (cvmP 2))
      = |∫ ω, p12GapS n ω * p12SingletonProfile n i (ω i) ∂(piμ (cvmP 2))| :=
        (abs_of_nonneg hnonneg).symm
    _ ≤ (17 / 8) * (C / (n : ℝ) ^ 4) := hkey
    _ = ((17 / 8) * C) / (n : ℝ) ^ 4 := by ring

/-- **The covariance input gives the order-1 energy bound** `∑_{|S|=1} ‖f_S‖² ≤ C/n³`. -/
theorem p12Order1Energy_le_of_covInput (h : p12CovInput) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → p12Order1Energy n ≤ C / (n : ℝ) ^ 3 :=
  p12Order1Energy_le_of_input (p12Order1Input_of_covInput h)

end CovInput

/-! ## 5. The fourth-moment bound -/

section FourthMoment

/-- **The Cauchy–Schwarz (Lyapunov) corollary**: `Var ≤ E[gap²] ≤ √(E gap⁴)`. -/
theorem p12_variance_le_of_fourth (n : ℕ) (hn : 1 ≤ n) {C : ℝ} (hC : 0 ≤ C)
    (h4 : ∫ ω, (p12GapS n ω) ^ 4 ∂(cvmSampleMeasure 2 n) ≤ C / (n : ℝ) ^ 6) :
    Var[fun ω : Fin n → Fin 2 → ℝ => p12GapS n ω; cvmSampleMeasure 2 n]
      ≤ Real.sqrt C / (n : ℝ) ^ 3 := by
  have hf : BddMeas (ι := Fin n) (α := Fin 2 → ℝ) (p12GapS n) := p12GapS_bddMeas n
  have hmem : MemLp (fun ω : Fin n → Fin 2 → ℝ => p12GapS n ω) 2 (cvmSampleMeasure 2 n) :=
    hf.memLp_two
  have hsq_bdd : BddMeas (ι := Fin n) (α := Fin 2 → ℝ) (fun x => (p12GapS n x) ^ 2) := by
    simpa [sq] using BddMeas.mul hf hf
  have hmem2 : MemLp (fun x : Fin n → Fin 2 → ℝ => (p12GapS n x) ^ 2) 2
      (cvmSampleMeasure 2 n) := hsq_bdd.memLp_two
  have hvar : Var[fun ω : Fin n → Fin 2 → ℝ => p12GapS n ω; cvmSampleMeasure 2 n]
      ≤ ∫ x, (p12GapS n x) ^ 2 ∂(cvmSampleMeasure 2 n) := by
    rw [ProbabilityTheory.variance_eq_sub (μ := cvmSampleMeasure 2 n) hmem]
    simp only [Pi.pow_apply]
    linarith [sq_nonneg (∫ x, p12GapS n x ∂(cvmSampleMeasure 2 n))]
  have hcs : (∫ x, (p12GapS n x) ^ 2 ∂(cvmSampleMeasure 2 n)) ^ 2
      ≤ ∫ x, ((p12GapS n x) ^ 2) ^ 2 ∂(cvmSampleMeasure 2 n) := by
    have hv := ProbabilityTheory.variance_nonneg
      (fun x : Fin n → Fin 2 → ℝ => (p12GapS n x) ^ 2) (cvmSampleMeasure 2 n)
    rw [ProbabilityTheory.variance_eq_sub (μ := cvmSampleMeasure 2 n) hmem2] at hv
    simp only [Pi.pow_apply] at hv
    linarith
  have hfour : ∫ x, ((p12GapS n x) ^ 2) ^ 2 ∂(cvmSampleMeasure 2 n)
      = ∫ x, (p12GapS n x) ^ 4 ∂(cvmSampleMeasure 2 n) :=
    integral_congr_ae (Filter.Eventually.of_forall (fun x => by ring))
  have hnn : 0 ≤ ∫ x, (p12GapS n x) ^ 2 ∂(cvmSampleMeasure 2 n) :=
    integral_nonneg (fun x => sq_nonneg _)
  have hsqrt : ∫ x, (p12GapS n x) ^ 2 ∂(cvmSampleMeasure 2 n)
      ≤ Real.sqrt (∫ x, (p12GapS n x) ^ 4 ∂(cvmSampleMeasure 2 n)) := by
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    rw [← hfour]
    exact hcs
  have hfinal : Real.sqrt (C / (n : ℝ) ^ 6) = Real.sqrt C / (n : ℝ) ^ 3 := by
    have h6 : (n : ℝ) ^ 6 = ((n : ℝ) ^ 3) ^ 2 := by ring
    rw [h6, Real.sqrt_div hC, Real.sqrt_sq (by positivity)]
  calc Var[fun ω : Fin n → Fin 2 → ℝ => p12GapS n ω; cvmSampleMeasure 2 n]
      ≤ ∫ x, (p12GapS n x) ^ 2 ∂(cvmSampleMeasure 2 n) := hvar
    _ ≤ Real.sqrt (∫ x, (p12GapS n x) ^ 4 ∂(cvmSampleMeasure 2 n)) := hsqrt
    _ ≤ Real.sqrt (C / (n : ℝ) ^ 6) := Real.sqrt_le_sqrt h4
    _ = Real.sqrt C / (n : ℝ) ^ 3 := hfinal

/-- **The fourth-moment input gives `p12_projection_input`**, using the mean input from
`BivariateIndependenceCvMTier2` and `p12_variance_abs_le`. -/
theorem p12_projection_input_of_fourth
    (h4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n →
      ∫ ω, (p12GapS n ω) ^ 4 ∂(cvmSampleMeasure 2 n) ≤ C / (n : ℝ) ^ 6)
    (hmean : p12_gap_mean_input) : p12_projection_input := by
  obtain ⟨C, hC0, hC⟩ := h4
  obtain ⟨C', hC'0, hC'⟩ := hmean
  refine ⟨Real.sqrt C + C', by positivity, fun n hn => ?_⟩
  have hv := p12_variance_le_of_fourth n hn hC0 (hC n hn)
  have habs := p12_variance_abs_le n hn
  have hm := hC' n hn
  calc Var[p12AbsGap n; cvmSampleMeasure 2 n]
      ≤ Var[fun ω : Fin n → Fin 2 → ℝ => p12GapS n ω; cvmSampleMeasure 2 n]
        + (∫ ω, p12AbsGap n ω ∂(cvmSampleMeasure 2 n)) ^ 2 := habs
    _ ≤ Real.sqrt C / (n : ℝ) ^ 3 + C' / (n : ℝ) ^ 3 := add_le_add hv hm
    _ = (Real.sqrt C + C') / (n : ℝ) ^ 3 := by rw [add_div]

end FourthMoment

end SteinGate
