/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-MASSART-M2B: joint box atoms and the general conditional expectation

**Source.** J.-Y. Le Boudec, *An Elementary Proof of the Dvoretzky–Kiefer–Wolfowitz–Massart
Inequality*, arXiv:2607.04387 (2026), §2.2–2.3; H. W. J. Reeve, *A short proof of the
Dvoretzky–Kiefer–Wolfowitz–Massart inequality*, arXiv:2403.16651 (2024). The theorem is
Massart (1990).

**What this file proves.** The single-vector box of `MassartIndicatorMartingale.lean` is
generalized to an arbitrary joint atom: each coordinate interval is either the above-`u`
interval `(u,1]` or an arbitrary subinterval of `[0,u]`. The conditional expectation of
`(1 + λ/(1-v))^{N_v}` given the joint atom is `(1 + λ/(1-u))` raised to the number of
above-`u` coordinates. The below-`u` intervals contribute a factor `1`.

This is the conditional-expectation identity needed for the joint indicator filtration.

**Roadmap.**
- ✔ `prob_box_gen` — probability of an arbitrary product box
- ✔ `integral_below` — integral over a below-`u` interval
- ✔ `integral_box_gen` — product-measure integral over an arbitrary joint atom
- ✔ `box_condExp_ratio_gen` — the joint-atom conditional expectation
- ⏳ package the joint filtration and the martingale `M_k`
- ⏳ Doob's maximal inequality and the final bound
-/
import SteinGate.MassartMartingale.MassartIndicatorMartingale

namespace SteinGate
open MeasureTheory ProbabilityTheory


theorem prob_box_gen {n : ℕ} (J : Fin n → Set ℝ) :
    (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)).real
      {U : Fin n → ℝ | ∀ i, U i ∈ J i}
    = ∏ i, uniformOnUnitInterval.real (J i) := by
  rw [show {U : Fin n → ℝ | ∀ i, U i ∈ J i} = Set.univ.pi J by
    ext U
    simp [Set.mem_pi]]
  rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

lemma integral_below {u v c : ℝ} (J : Set ℝ) (hJmeas : MeasurableSet J)
    (hJsub : J ⊆ Set.Icc 0 u) (huv : u ≤ v) :
    ∫ x in J, c ^ (if v < x then 1 else 0) ∂uniformOnUnitInterval
      = uniformOnUnitInterval.real J := by
  rw [← integral_indicator hJmeas]
  have h : ∀ᵐ x ∂uniformOnUnitInterval,
      J.indicator (fun x => c ^ (if v < x then 1 else 0)) x
        = J.indicator (1 : ℝ → ℝ) x := by
    filter_upwards with x
    by_cases hx : x ∈ J
    · have hx' : x ≤ u := (hJsub hx).2
      have hvx : ¬ v < x := not_lt.mpr (le_trans hx' huv)
      simp [Set.indicator, hx, hvx]
    · simp [Set.indicator, hx]
  rw [integral_congr_ae h, integral_indicator_one hJmeas]



theorem integral_box_gen {n : ℕ} (u v c : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1)
    (J : Fin n → Set ℝ) (hJmeas : ∀ i, MeasurableSet (J i))
    (hJabove : ∀ i, J i = Set.Ioc u 1 ∨ J i ⊆ Set.Icc 0 u) :
    ∫ U in {U : Fin n → ℝ | ∀ i, U i ∈ J i},
        ∏ i, c ^ (if v < U i then 1 else 0)
      ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval))
      = ∏ i, (if J i = Set.Ioc u 1 then ((v - u) + c * (1 - v))
          else uniformOnUnitInterval.real (J i)) := by
  classical
  rw [show {U : Fin n → ℝ | ∀ i, U i ∈ J i} = Set.univ.pi J by
    ext U
    simp [Set.mem_pi]]
  rw [← integral_indicator (MeasurableSet.pi Set.countable_univ (fun i _ => hJmeas i))]
  have hpoint : ∀ U : Fin n → ℝ,
      (Set.univ.pi J).indicator (fun U => ∏ i, c ^ (if v < U i then 1 else 0)) U
        = ∏ i, (J i).indicator (fun x => c ^ (if v < x then 1 else 0)) (U i) := by
    intro U
    by_cases hU : U ∈ Set.univ.pi J
    · have hmem : ∀ i, U i ∈ J i := by simpa [Set.mem_pi] using hU
      simp [Set.indicator, hU, hmem]
    · have hnot : ∃ i, U i ∉ J i := by
        by_contra h
        apply hU
        rw [Set.mem_pi]
        intro i _
        by_contra hji
        exact h ⟨i, hji⟩
      obtain ⟨i, hi⟩ := hnot
      have hprod : (∏ j, (J j).indicator
          (fun x => c ^ (if v < x then 1 else 0)) (U j)) = 0 := by
        apply Finset.prod_eq_zero (i := i) (by simp)
        simp [Set.indicator, hi]
      simp only [Set.indicator, hU]
      simpa [Set.indicator] using hprod.symm
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  rw [integral_fintype_prod_eq_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rcases hJabove i with h | h
  · rw [ite_eq_left h, h]
    rw [integral_indicator (measurableSet_Ioc : MeasurableSet (Set.Ioc u 1))]
    exact integral_Ioc_pow_indicator u v c hu huv (le_of_lt hv)
  · rw [ite_eq_right]
    · rw [integral_indicator (hJmeas i)]
      exact integral_below (J i) (hJmeas i) h huv
    · intro hEq
      have hx : (u + 1) / 2 ∈ Set.Ioc u 1 := ⟨by linarith, by linarith⟩
      have hx' : (u + 1) / 2 ∈ Set.Icc 0 u := h (by rw [hEq]; exact hx)
      linarith [hx'.2]



theorem box_condExp_ratio_gen {n : ℕ} (u v lam : ℝ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1)
    (J : Fin n → Set ℝ) (hJmeas : ∀ i, MeasurableSet (J i))
    (hJabove : ∀ i, J i = Set.Ioc u 1 ∨ J i ⊆ Set.Icc 0 u)
    (hJpos : ∀ i, 0 < uniformOnUnitInterval.real (J i)) :
    (∫ U in {U : Fin n → ℝ | ∀ i, U i ∈ J i},
        ∏ i, (1 + lam / (1 - v)) ^ (if v < U i then 1 else 0)
      ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval)))
      / (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)).real
          {U : Fin n → ℝ | ∀ i, U i ∈ J i}
      = (1 + lam / (1 - u)) ^
          (Finset.univ.filter (fun i => J i = Set.Ioc u 1)).card := by
  rw [integral_box_gen u v (1 + lam / (1 - v)) hu huv hv J hJmeas hJabove]
  rw [prob_box_gen J]
  rw [← Finset.prod_div_distrib]
  rw [show (∏ i, (if J i = Set.Ioc u 1 then
        ((v - u) + (1 + lam / (1 - v)) * (1 - v))
      else uniformOnUnitInterval.real (J i)) / uniformOnUnitInterval.real (J i))
      = ∏ i, (if J i = Set.Ioc u 1 then
          (((v - u) + (1 + lam / (1 - v)) * (1 - v)) / (1 - u)) else 1) by
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : J i = Set.Ioc u 1
    · rw [ite_eq_left h, ite_eq_left h, h,
        uniformOnUnitInterval_real_Ioc u 1 hu (le_of_lt (lt_of_le_of_lt huv hv)) le_rfl]
    · rw [ite_eq_right h, ite_eq_right h]
      field_simp [ne_of_gt (hJpos i)]]
  rw [Finset.prod_ite]
  have htrue : ∀ i ∈ Finset.univ.filter (fun i => J i = Set.Ioc u 1),
      (((v - u) + (1 + lam / (1 - v)) * (1 - v)) / (1 - u))
        = (1 + lam / (1 - u)) := by
    intro i hi
    have hu1 : (1 - u) ≠ 0 := by linarith
    have hv1 : (1 - v) ≠ 0 := by linarith
    field_simp [hu1, hv1]
    ring
  have hfalse : ∀ i ∈ Finset.univ.filter (fun i => ¬ J i = Set.Ioc u 1),
      (1 : ℝ) = 1 := by
    intro i hi
    rfl
  rw [Finset.prod_congr rfl htrue, Finset.prod_congr rfl hfalse]
  rw [Finset.prod_const, Finset.prod_const]
  simp


end SteinGate
