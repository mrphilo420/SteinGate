/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-MASSART-M2: the indicator filtration and the martingale step

**Source.** J.-Y. Le Boudec, *An Elementary Proof of the Dvoretzky–Kiefer–Wolfowitz–Massart
Inequality*, arXiv:2607.04387 (2026), §2.2–2.3; H. W. J. Reeve, *A short proof of the
Dvoretzky–Kiefer–Wolfowitz–Massart inequality*, arXiv:2403.16651 (2024). The theorem is
Massart (1990).

**What this file proves.** For two thresholds `u < v`, the conditional expectation of
`(1 + λ/(1-v))^{N_v}` given the vector of indicators `ι` of the points above `u` is
`(1 + λ/(1-u))^{|ι|}`. The proof factorizes over coordinates: the box
`{U | ∀ i, U i ∈ intervalOf u (ι i)}` is a product of intervals, and the conditional
expectation is a product of one-dimensional interval integrals. This is the martingale step
for the **indicator filtration**, avoiding the count-chain Markov property.

**Roadmap.**
- ✔ `intervalOf`, `indicatorBox` — the box atoms of the indicator filtration
- ✔ `integral_Ioc_pow_indicator`, `integral_Icc_pow_indicator` — one-dimensional integrals
- ✔ `integral_box_weight` — product-measure factorization over the box
- ✔ `prob_indicatorBox` — box probability
- ✔ `box_condExp_ratio` — the conditional-expectation ratio = `(1 + λ/(1-u))^{|ι|}`
- ⏳ package the filtration and the martingale `M_k`
- ⏳ Doob's maximal inequality and the final bound
-/
import SteinGate.MassartMartingale.MassartOccupancy

namespace SteinGate
open MeasureTheory ProbabilityTheory



lemma integral_Ioc_pow_indicator (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in Set.Ioc a 1, c ^ (if b < x then 1 else 0) ∂uniformOnUnitInterval
      = (b - a) + c * (1 - b) := by
  have hfun : ∀ᵐ x ∂uniformOnUnitInterval,
      (Set.Ioc a 1).indicator (fun x => c ^ (if b < x then 1 else 0)) x
        = (Set.Ioc a b).indicator (fun _ => (1 : ℝ)) x
          + c * (Set.Ioc b 1).indicator (fun _ => (1 : ℝ)) x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rcases hx with ⟨hx0, hx1⟩
    by_cases hxb : b < x
    · have hxa : a < x := lt_of_le_of_lt hab hxb
      have h1 : x ∉ Set.Ioc a b := by rintro ⟨_, hxb'⟩; linarith
      have h2 : x ∈ Set.Ioc b 1 := ⟨hxb, hx1⟩
      simp [Set.indicator, hxa, hxb, h1, h2, hx1]
    · have hxle : x ≤ b := le_of_not_gt hxb
      by_cases hxa : a < x
      · have h1 : x ∈ Set.Ioc a b := ⟨hxa, hxle⟩
        have h2 : x ∉ Set.Ioc b 1 := by rintro ⟨hxb', _⟩; linarith
        simp [Set.indicator, hxa, hxb, h1, h2, hx1]
      · have h1 : x ∉ Set.Ioc a b := by rintro ⟨hxa', _⟩; exact hxa hxa'
        have h2 : x ∉ Set.Ioc b 1 := by rintro ⟨hxb', _⟩; linarith
        simp [Set.indicator, hxa, h1, h2, hx1]
  rw [← integral_indicator (measurableSet_Ioc : MeasurableSet (Set.Ioc a 1))]
  rw [integral_congr_ae hfun]
  rw [integral_add]
  · rw [integral_const_mul]
    have h1 : ∫ x, (Set.Ioc a b).indicator (fun _ => (1 : ℝ)) x
        ∂uniformOnUnitInterval = b - a := by
      simpa [Set.indicator] using integral_indicator_Ioc a b ha hab hb
    have h2 : ∫ x, (Set.Ioc b 1).indicator (fun _ => (1 : ℝ)) x
        ∂uniformOnUnitInterval = 1 - b := by
      simpa [Set.indicator] using integral_indicator_Ioc b 1 (le_trans ha hab) hb le_rfl
    rw [h1, h2]
  · exact (integrable_const (1 : ℝ)).indicator (measurableSet_Ioc : MeasurableSet (Set.Ioc a b))
  · exact ((integrable_const (1 : ℝ)).indicator
      (measurableSet_Ioc : MeasurableSet (Set.Ioc b 1))).const_mul c

lemma integral_Icc_pow_indicator (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in Set.Icc 0 a, c ^ (if b < x then 1 else 0) ∂uniformOnUnitInterval = a := by
  have hfun : ∀ᵐ x ∂uniformOnUnitInterval,
      (Set.Icc 0 a).indicator (fun x => c ^ (if b < x then 1 else 0)) x
        = (Set.Icc 0 a).indicator (fun _ => (1 : ℝ)) x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rcases hx with ⟨hx0, hx1⟩
    by_cases hxa : x ∈ Set.Icc 0 a
    · have hxb : ¬ b < x := by
        rw [Set.mem_Icc] at hxa
        linarith [hxa.2]
      simp [Set.indicator, hxa, hxb]
    · simp [Set.indicator, hxa]
  rw [← integral_indicator (measurableSet_Icc : MeasurableSet (Set.Icc 0 a))]
  rw [integral_congr_ae hfun]
  have h := integral_indicator_Icc 0 a le_rfl ha (le_trans hab hb)
  simpa [Set.indicator] using h



noncomputable def intervalOf (u : ℝ) (b : Bool) : Set ℝ :=
  if b then Set.Ioc u 1 else Set.Icc 0 u

lemma measurableSet_intervalOf (u : ℝ) (b : Bool) : MeasurableSet (intervalOf u b) := by
  unfold intervalOf
  split_ifs <;> measurability

noncomputable def indicatorBox {n : ℕ} (u : ℝ) (ι : Fin n → Bool) : Set (Fin n → ℝ) :=
  {U | ∀ i, U i ∈ intervalOf u (ι i)}

lemma measurableSet_indicatorBox {n : ℕ} (u : ℝ) (ι : Fin n → Bool) :
    MeasurableSet (indicatorBox u ι) := by
  have h : MeasurableSet (⋂ i, (fun U : Fin n → ℝ => U i) ⁻¹' intervalOf u (ι i)) :=
    MeasurableSet.iInter (fun i =>
      (measurableSet_intervalOf u (ι i)).preimage (measurable_pi_apply i))
  rw [show indicatorBox u ι = ⋂ i, (fun U : Fin n → ℝ => U i) ⁻¹' intervalOf u (ι i) by
    ext U
    simp [indicatorBox]]
  exact h

lemma integral_box_weight {n : ℕ} (u v c : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1)
    (ι : Fin n → Bool) :
    ∫ U in indicatorBox u ι, ∏ i, c ^ (if v < U i then 1 else 0)
      ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval))
      = ∏ i, (if ι i then ((v - u) + c * (1 - v)) else u) := by
  classical
  have hv1 : v ≤ 1 := le_of_lt hv
  rw [← integral_indicator (measurableSet_indicatorBox u ι)]
  have hpoint : ∀ U : Fin n → ℝ,
      (indicatorBox u ι).indicator (fun U => ∏ i, c ^ (if v < U i then 1 else 0)) U
        = ∏ i, (intervalOf u (ι i)).indicator
            (fun x => c ^ (if v < x then 1 else 0)) (U i) := by
    intro U
    by_cases hU : U ∈ indicatorBox u ι
    · have hmem : ∀ i, U i ∈ intervalOf u (ι i) := hU
      simp [Set.indicator, hU, hmem]
    · have hnot : ∃ i, U i ∉ intervalOf u (ι i) := by
        by_contra h
        apply hU
        intro i
        by_contra hi
        exact h ⟨i, hi⟩
      obtain ⟨i, hi⟩ := hnot
      have hprod : (∏ j, (intervalOf u (ι j)).indicator
          (fun x => c ^ (if v < x then 1 else 0)) (U j)) = 0 := by
        apply Finset.prod_eq_zero (i := i) (by simp)
        simp [Set.indicator, hi]
      simp only [Set.indicator, hU]
      simpa [Set.indicator] using hprod.symm
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  rw [integral_fintype_prod_eq_prod]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hib : ι i
  · rw [ite_eq_left hib]
    rw [show intervalOf u (ι i) = Set.Ioc u 1 by simp [intervalOf, hib]]
    rw [integral_indicator (measurableSet_Ioc : MeasurableSet (Set.Ioc u 1))]
    exact integral_Ioc_pow_indicator u v c hu huv hv1
  · rw [ite_eq_right hib]
    rw [show intervalOf u (ι i) = Set.Icc 0 u by simp [intervalOf, hib]]
    rw [integral_indicator (measurableSet_Icc : MeasurableSet (Set.Icc 0 u))]
    exact integral_Icc_pow_indicator u v c hu huv hv1



lemma prob_indicatorBox {n : ℕ} (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1) (ι : Fin n → Bool) :
    (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)).real (indicatorBox u ι)
    = ∏ i, (if ι i then (1 - u) else u) := by
  have h := integral_box_weight u u 1 hu le_rfl hu1 ι
  simpa using h



theorem box_condExp_ratio {n : ℕ} (u v lam : ℝ)
    (hu0 : 0 < u) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1)
    (ι : Fin n → Bool) :
    (∫ U in indicatorBox u ι,
        ∏ i, (1 + lam / (1 - v)) ^ (if v < U i then 1 else 0)
      ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval)))
      / (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)).real (indicatorBox u ι)
      = (1 + lam / (1 - u)) ^ (Finset.univ.filter (fun i => ι i)).card := by
  rw [integral_box_weight u v (1 + lam / (1 - v)) hu huv hv ι]
  rw [prob_indicatorBox u hu (lt_of_le_of_lt huv hv) ι]
  rw [← Finset.prod_div_distrib]
  rw [show (∏ i, (if ι i then ((v - u) + (1 + lam / (1 - v)) * (1 - v)) else u)
        / (if ι i then (1 - u) else u))
      = ∏ i, (if ι i then (((v - u) + (1 + lam / (1 - v)) * (1 - v)) / (1 - u))
          else u / u) by
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : ι i <;> simp [h]]
  rw [Finset.prod_ite]
  have htrue : ∀ i ∈ Finset.univ.filter (fun i => ι i),
      (((v - u) + (1 + lam / (1 - v)) * (1 - v)) / (1 - u))
        = (1 + lam / (1 - u)) := by
    intro i hi
    have hu1 : (1 - u) ≠ 0 := by linarith
    have hv1 : (1 - v) ≠ 0 := by linarith
    field_simp [hu1, hv1]
    ring
  have hfalse : ∀ i ∈ Finset.univ.filter (fun i => ¬ ι i), u / u = (1 : ℝ) := by
    intro i hi
    field_simp [hu0.ne']
  rw [Finset.prod_congr rfl htrue, Finset.prod_congr rfl hfalse]
  rw [Finset.prod_const, Finset.prod_const]
  simp


end SteinGate
