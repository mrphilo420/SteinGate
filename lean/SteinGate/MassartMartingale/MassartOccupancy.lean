/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-MASSART-M1: occupancy generating function for the forward martingale

**Source.** J.-Y. Le Boudec, *An Elementary Proof of the Dvoretzky–Kiefer–Wolfowitz–Massart
Inequality*, arXiv:2607.04387 (2026), §2.2–2.3; H. W. J. Reeve, *A short proof of the
Dvoretzky–Kiefer–Wolfowitz–Massart inequality*, arXiv:2403.16651 (2024). The theorem is
Massart (1990). Both proof papers are preprints.

**What this file proves.** For iid uniform `U : Fin n → [0,1]` and `0 ≤ u ≤ v ≤ 1`, with
`N_t = #{i : U_i > t}`,

    ∫ U, z ^ N_v(U) * 1{N_u(U) = m} dU
      = C(n,m) * ((v - u) + z * (1 - v))^m * u^(n - m).

This is the joint generating function behind the binomial thinning identity
`N_v | N_u = m ~ Binomial(m, (1-v)/(1-u))`. It yields the forward-martingale step
`E[(1 + λ/(1-v))^{N_v} | N_u = m] = (1 + λ/(1-u))^m` used in the full all-ε proof.

**Roadmap.**
- ✔ `countAbove`, `aboveSet`, `occWeight` — finite occupancy data
- ✔ `sum_occWeight_eq` — pointwise decomposition over `m`-subsets
- ✔ interval integrals on `uniformOnUnitInterval`
- ✔ `occupancy_integral` — the joint generating function
- ✔ `occupancy_marginal` — binomial marginal law
- ✔ `occupancy_setIntegral_martingale` — the set-integral martingale step
- ✔ `occupancy_condExp_ratio` — the one-step conditional-expectation ratio
- ⏳ forward martingale and Doob maximal inequality (M2–M3)
- ⏳ Sion, KL, Pinsker and the final theorem (M4–M6)
-/
import Mathlib
import SteinGate.OrderStatistics.OrderStatistics

namespace SteinGate
open MeasureTheory ProbabilityTheory

variable {n : ℕ}

noncomputable def countAbove (U : Fin n → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter (fun i => t < U i)).card

noncomputable def aboveSet (U : Fin n → ℝ) (t : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => t < U i)

noncomputable def occWeight (S : Finset (Fin n)) (u v z : ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  if i ∈ S then (if u < x then (if v < x then z else 1) else 0)
  else (if x ≤ u then 1 else 0)

lemma occWeight_prod_eq (U : Fin n → ℝ) (u v z : ℝ) (huv : u ≤ v) (S : Finset (Fin n)) :
    (∏ i, occWeight S u v z i (U i))
      = if S = aboveSet U u then z ^ (aboveSet U v).card else 0 := by
  classical
  by_cases hS : S = aboveSet U u
  · subst hS
    rw [ite_eq_left rfl]
    have hmem : ∀ i, i ∈ aboveSet U u ↔ u < U i := by
      intro i; simp [aboveSet]
    have hout : ∀ i, i ∉ aboveSet U u → U i ≤ u := by
      intro i hi
      have : ¬ u < U i := by simpa [aboveSet] using hi
      exact le_of_not_gt this
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
      (p := fun i => i ∈ aboveSet U u)]
    have hfilter : Finset.univ.filter (fun i => i ∈ aboveSet U u) = aboveSet U u := by
      ext i; simp
    have houtprod : (∏ i ∈ Finset.univ.filter (fun i => i ∉ aboveSet U u),
        occWeight (aboveSet U u) u v z i (U i)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hle : U i ≤ u := hout i hi
      simp [occWeight, hi, hle]
    rw [houtprod, mul_one, hfilter]
    have hprod : (∏ i ∈ aboveSet U u,
        occWeight (aboveSet U u) u v z i (U i))
        = ∏ i ∈ aboveSet U u, (if v < U i then z else 1) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hiu : u < U i := (hmem i).mp hi
      simp [occWeight, hi, hiu]
    rw [hprod]
    rw [Finset.prod_ite]
    have hcard : (aboveSet U u).filter (fun i => v < U i) = aboveSet U v := by
      ext i
      simp only [aboveSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨lt_of_le_of_lt huv h, h⟩⟩
    rw [hcard]
    simp
  · rw [ite_eq_right hS]
    have hne : ∃ i, (i ∈ S ∧ i ∉ aboveSet U u) ∨ (i ∉ S ∧ i ∈ aboveSet U u) := by
      by_contra h
      apply hS
      ext i
      constructor
      · intro hi
        by_contra hnot
        exact h ⟨i, Or.inl ⟨hi, hnot⟩⟩
      · intro hi
        by_contra hnot
        exact h ⟨i, Or.inr ⟨hnot, hi⟩⟩
    rcases hne with ⟨i, hi | hi⟩
    · have hle : U i ≤ u := by
        have : ¬ u < U i := by simpa [aboveSet] using hi.2
        exact le_of_not_gt this
      apply Finset.prod_eq_zero (i := i) (by simp)
      simp [occWeight, hi.1, hle]
    · have hlt : u < U i := by simpa [aboveSet] using hi.2
      have hnotle : ¬ U i ≤ u := not_le.mpr hlt
      apply Finset.prod_eq_zero (i := i) (by simp)
      simp [occWeight, hi.1, hnotle]

lemma sum_occWeight_eq (U : Fin n → ℝ) (u v z : ℝ) (huv : u ≤ v) (m : ℕ) :
    (∑ S ∈ Finset.powersetCard m Finset.univ, ∏ i, occWeight S u v z i (U i))
      = z ^ countAbove U v * (if countAbove U u = m then 1 else 0) := by
  classical
  set T := aboveSet U u with hT
  by_cases hTcard : T.card = m
  · have hTmem : T ∈ Finset.powersetCard m Finset.univ := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hTcard⟩
    rw [Finset.sum_eq_single T]
    · rw [occWeight_prod_eq U u v z huv T, ite_eq_left rfl]
      have hu_card : countAbove U u = m := by
        simpa [countAbove, aboveSet, hT] using hTcard
      rw [ite_eq_left hu_card, mul_one]
      simp [countAbove, aboveSet]
    · intro S hS hST
      rw [occWeight_prod_eq U u v z huv S, ite_eq_right]
      intro h
      exact hST h
    · intro hTnot
      exact absurd hTmem hTnot
  · have hTnot : T ∉ Finset.powersetCard m Finset.univ := by
      rw [Finset.mem_powersetCard]
      rintro ⟨_, hcard⟩
      exact hTcard hcard
    rw [Finset.sum_eq_zero]
    · have hu_card : countAbove U u ≠ m := by
        simpa [countAbove, aboveSet, hT] using hTcard
      simp [hu_card]
    · intro S hS
      have hST : S ≠ aboveSet U u := by
        intro h
        apply hTcard
        simpa [hT, h] using hS
      rw [occWeight_prod_eq U u v z huv S, ite_eq_right hST]

lemma uniformOnUnitInterval_real_Ioc (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    uniformOnUnitInterval.real (Set.Ioc a b) = b - a := by
  rw [uniformOnUnitInterval, Measure.real, Measure.restrict_apply measurableSet_Ioc]
  have hsub : Set.Ioc a b ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc a b := by
    ext x
    constructor
    · rintro ⟨hx, _⟩; exact hx
    · rintro hx; exact ⟨hx, ⟨le_trans ha hx.1.le, le_trans hx.2 hb⟩⟩
  rw [hsub, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]

lemma uniformOnUnitInterval_real_Icc (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    uniformOnUnitInterval.real (Set.Icc a b) = b - a := by
  rw [uniformOnUnitInterval, Measure.real, Measure.restrict_apply measurableSet_Icc]
  have hsub : Set.Icc a b ∩ Set.Icc (0 : ℝ) 1 = Set.Icc a b := by
    ext x
    constructor
    · rintro ⟨hx, _⟩; exact hx
    · rintro hx; exact ⟨hx, ⟨le_trans ha hx.1, le_trans hx.2 hb⟩⟩
  rw [hsub, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]

lemma integral_indicator_Ioc (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x, (if x ∈ Set.Ioc a b then (1 : ℝ) else 0) ∂uniformOnUnitInterval = b - a := by
  have h := integral_indicator_one (μ := uniformOnUnitInterval) measurableSet_Ioc
    (s := Set.Ioc a b)
  rw [show (fun x => if x ∈ Set.Ioc a b then (1 : ℝ) else 0)
      = (Set.Ioc a b).indicator (1 : ℝ → ℝ) by
    funext x; simp [Set.indicator]]
  rw [h]
  exact uniformOnUnitInterval_real_Ioc a b ha hab hb

lemma integral_indicator_Icc (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x, (if x ∈ Set.Icc a b then (1 : ℝ) else 0) ∂uniformOnUnitInterval = b - a := by
  have h := integral_indicator_one (μ := uniformOnUnitInterval) measurableSet_Icc
    (s := Set.Icc a b)
  rw [show (fun x => if x ∈ Set.Icc a b then (1 : ℝ) else 0)
      = (Set.Icc a b).indicator (1 : ℝ → ℝ) by
    funext x; simp [Set.indicator]]
  rw [h]
  exact uniformOnUnitInterval_real_Icc a b ha hab hb

lemma integral_occWeight_mem (u v z : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ∫ x, (if u < x then (if v < x then z else 1) else 0) ∂uniformOnUnitInterval
      = (v - u) + z * (1 - v) := by
  have hfun : ∀ᵐ x ∂uniformOnUnitInterval,
      (if u < x then (if v < x then z else 1) else 0)
        = (if x ∈ Set.Ioc u v then (1 : ℝ) else 0)
          + z * (if x ∈ Set.Ioc v 1 then (1 : ℝ) else 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rcases hx with ⟨hx0, hx1⟩
    by_cases hux : u < x
    · by_cases hvx : v < x
      · have h1 : x ∉ Set.Ioc u v := by rintro ⟨_, hxv⟩; linarith
        have h2 : x ∈ Set.Ioc v 1 := ⟨hvx, hx1⟩
        simp [hux, hvx, h1, h2]
      · have h1 : x ∈ Set.Ioc u v := ⟨hux, le_of_not_gt hvx⟩
        have h2 : x ∉ Set.Ioc v 1 := by rintro ⟨hvx', _⟩; linarith
        simp [hux, hvx, h1, h2]
    · have h1 : x ∉ Set.Ioc u v := by rintro ⟨hux', _⟩; exact hux hux'
      have h2 : x ∉ Set.Ioc v 1 := by rintro ⟨hvx', _⟩; linarith
      simp [hux, h1, h2]
  rw [integral_congr_ae hfun]
  have hbase : Integrable (fun _ : ℝ => (1 : ℝ)) uniformOnUnitInterval := integrable_const 1
  have h1 : Integrable (fun x => (if x ∈ Set.Ioc u v then (1 : ℝ) else 0))
      uniformOnUnitInterval := by
    rw [show (fun x => (if x ∈ Set.Ioc u v then (1 : ℝ) else 0))
        = (Set.Ioc u v).indicator (fun _ => (1 : ℝ)) by
      funext x
      by_cases hx : x ∈ Set.Ioc u v <;> simp [Set.indicator, hx]]
    exact hbase.indicator (measurableSet_Ioc : MeasurableSet (Set.Ioc u v))
  have h2 : Integrable (fun x => z * (if x ∈ Set.Ioc v 1 then (1 : ℝ) else 0))
      uniformOnUnitInterval := by
    have hbase2 : Integrable (fun x => (if x ∈ Set.Ioc v 1 then (1 : ℝ) else 0))
        uniformOnUnitInterval := by
      rw [show (fun x => (if x ∈ Set.Ioc v 1 then (1 : ℝ) else 0))
          = (Set.Ioc v 1).indicator (fun _ => (1 : ℝ)) by
        funext x
        by_cases hx : x ∈ Set.Ioc v 1 <;> simp [Set.indicator, hx]]
      exact hbase.indicator (measurableSet_Ioc : MeasurableSet (Set.Ioc v 1))
    exact hbase2.const_mul z
  rw [integral_add (μ := uniformOnUnitInterval) h1 h2,
    integral_const_mul (μ := uniformOnUnitInterval) z,
    integral_indicator_Ioc u v hu huv hv,
    integral_indicator_Ioc v 1 (le_trans hu huv) hv le_rfl]

lemma integral_occWeight_notMem (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    ∫ x, (if x ≤ u then (1 : ℝ) else 0) ∂uniformOnUnitInterval = u := by
  have hfun : ∀ᵐ x ∂uniformOnUnitInterval,
      (if x ≤ u then (1 : ℝ) else 0) = (if x ∈ Set.Icc 0 u then (1 : ℝ) else 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rcases hx with ⟨hx0, hx1⟩
    by_cases hxu : x ≤ u
    · have hxIcc : x ∈ Set.Icc 0 u := ⟨hx0, hxu⟩
      simp [hxu, hxIcc]
    · have hxIcc : x ∉ Set.Icc 0 u := by rintro ⟨_, hxu'⟩; exact hxu hxu'
      simp [hxu, hxIcc]
  rw [integral_congr_ae hfun, integral_indicator_Icc 0 u le_rfl hu hu1]
  ring

lemma occWeight_integrable (S : Finset (Fin n)) (u v z : ℝ) (i : Fin n) :
    Integrable (fun x => occWeight S u v z i x) uniformOnUnitInterval := by
  refine Integrable.of_bound ?_ (max 1 |z|) ?_
  · apply Measurable.aestronglyMeasurable
    unfold occWeight
    split_ifs
    · exact Measurable.ite measurableSet_Ioi
        (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
        measurable_const
    · exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  · filter_upwards with x
    unfold occWeight
    split_ifs <;> simp

theorem occupancy_integral (n m : ℕ) (u v z : ℝ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ∫ U : Fin n → ℝ, z ^ countAbove U v * (if countAbove U u = m then 1 else 0)
      ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval))
    = (n.choose m : ℝ) * ((v - u) + z * (1 - v)) ^ m * u ^ (n - m) := by
  classical
  have hpoint : ∀ U : Fin n → ℝ,
      z ^ countAbove U v * (if countAbove U u = m then 1 else 0)
        = ∑ S ∈ Finset.powersetCard m Finset.univ, ∏ i, occWeight S u v z i (U i) := by
    intro U
    exact (sum_occWeight_eq U u v z huv m).symm
  calc
    ∫ U : Fin n → ℝ, z ^ countAbove U v * (if countAbove U u = m then 1 else 0)
        ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval))
        = ∫ U : Fin n → ℝ, ∑ S ∈ Finset.powersetCard m Finset.univ,
            ∏ i, occWeight S u v z i (U i)
          ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval)) := by
          exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
    _ = ∑ S ∈ Finset.powersetCard m Finset.univ,
          ∫ U : Fin n → ℝ, ∏ i, occWeight S u v z i (U i)
            ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval)) := by
          rw [integral_finsetSum]
          intro S hS
          exact Integrable.fintype_prod (fun i => occWeight_integrable S u v z i)
    _ = ∑ S ∈ Finset.powersetCard m Finset.univ,
          ((v - u) + z * (1 - v)) ^ m * u ^ (n - m) := by
          apply Finset.sum_congr rfl
          intro S hS
          rw [integral_fintype_prod_eq_prod (f := fun i x => occWeight S u v z i x)]
          have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
          rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun i => i ∈ S)]
          have hmem : (∏ i ∈ Finset.univ.filter (fun i => i ∈ S),
              ∫ x, occWeight S u v z i x ∂uniformOnUnitInterval)
              = ((v - u) + z * (1 - v)) ^ m := by
            rw [show Finset.univ.filter (fun i => i ∈ S) = S by ext i; simp]
            have hcongr : ∀ i ∈ S,
                (∫ x, occWeight S u v z i x ∂uniformOnUnitInterval)
                  = ((v - u) + z * (1 - v)) := by
              intro i hi
              simp only [occWeight, hi, ite_true]
              exact integral_occWeight_mem u v z hu huv hv
            rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hScard]
          have hcomp : (∏ i ∈ Finset.univ.filter (fun i => i ∉ S),
              ∫ x, occWeight S u v z i x ∂uniformOnUnitInterval) = u ^ (n - m) := by
            have hcongr : ∀ i ∈ Finset.univ.filter (fun i => i ∉ S),
                (∫ x, occWeight S u v z i x ∂uniformOnUnitInterval) = u := by
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp only [occWeight, hi, ite_false]
              exact integral_occWeight_notMem u hu (le_trans huv hv)
            rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
            congr 1
            have hcompl : Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S := by
              ext i; simp
            rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ S)]
            simp [hScard]
          rw [hmem, hcomp]
    _ = (n.choose m : ℝ) * ((v - u) + z * (1 - v)) ^ m * u ^ (n - m) := by
          rw [Finset.sum_const, Finset.card_powersetCard]
          simp [mul_left_comm, mul_comm]

lemma measurable_countAbove {n : ℕ} (t : ℝ) :
    Measurable (fun U : Fin n → ℝ => countAbove U t) := by
  have h : (fun U : Fin n → ℝ => countAbove U t)
      = fun U => ∑ i : Fin n, if t < U i then 1 else 0 := by
    funext U
    rw [countAbove, Finset.card_filter]
  rw [h]
  exact Finset.measurable_sum _ (fun i _ =>
    Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
      measurable_const measurable_const)

lemma measurableSet_countAbove_eq {n : ℕ} (t : ℝ) (m : ℕ) :
    MeasurableSet {U : Fin n → ℝ | countAbove U t = m} :=
  measurable_countAbove t (measurableSet_singleton m)

theorem occupancy_marginal {n m : ℕ} (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)).real
      {U : Fin n → ℝ | countAbove U u = m}
    = (n.choose m : ℝ) * (1 - u) ^ m * u ^ (n - m) := by
  have h := occupancy_integral n m u u 1 hu le_rfl hu1
  simp only [one_pow, one_mul, sub_self, zero_add] at h
  rw [← h]
  rw [show (fun U : Fin n → ℝ => if countAbove U u = m then (1 : ℝ) else 0)
      = {U : Fin n → ℝ | countAbove U u = m}.indicator
          (1 : (Fin n → ℝ) → ℝ) by
    funext U
    by_cases hU : countAbove U u = m <;> simp [Set.indicator, hU]]
  rw [integral_indicator_one (measurableSet_countAbove_eq u m)]


theorem occupancy_setIntegral_martingale {n m : ℕ} (u v lam : ℝ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) :
    ∫ U in {U : Fin n → ℝ | countAbove U u = m},
        (1 + lam / (1 - v)) ^ countAbove U v
      ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval))
      = (1 + lam / (1 - u)) ^ m
          * (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)).real
              {U : Fin n → ℝ | countAbove U u = m} := by
  have hu1 : u ≤ 1 := le_trans huv hv.le
  have h := occupancy_integral n m u v (1 + lam / (1 - v)) hu huv hv.le
  have hzv : (v - u) + (1 + lam / (1 - v)) * (1 - v)
      = (1 - u) * (1 + lam / (1 - u)) := by
    have hv1 : (1 - v) ≠ 0 := by linarith
    have hu1' : (1 - u) ≠ 0 := by linarith
    field_simp [hv1, hu1']
    ring
  calc
    ∫ U in {U : Fin n → ℝ | countAbove U u = m},
        (1 + lam / (1 - v)) ^ countAbove U v
      ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval))
        = ∫ U : Fin n → ℝ,
            (1 + lam / (1 - v)) ^ countAbove U v
              * (if countAbove U u = m then 1 else 0)
          ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval)) := by
          rw [← integral_indicator (measurableSet_countAbove_eq u m)]
          apply integral_congr_ae
          filter_upwards with U
          by_cases hU : countAbove U u = m <;> simp [Set.indicator, hU]
    _ = (n.choose m : ℝ)
          * ((v - u) + (1 + lam / (1 - v)) * (1 - v)) ^ m * u ^ (n - m) := h
    _ = (1 + lam / (1 - u)) ^ m
          * (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)).real
              {U : Fin n → ℝ | countAbove U u = m} := by
          rw [hzv, mul_pow, occupancy_marginal u hu hu1]
          ring

theorem occupancy_condExp_ratio {n m : ℕ} (u v lam : ℝ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1)
    (hpos : 0 < (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)).real
      {U : Fin n → ℝ | countAbove U u = m}) :
    (∫ U in {U : Fin n → ℝ | countAbove U u = m},
        (1 + lam / (1 - v)) ^ countAbove U v
      ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval)))
      / (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)).real
          {U : Fin n → ℝ | countAbove U u = m}
      = (1 + lam / (1 - u)) ^ m := by
  rw [occupancy_setIntegral_martingale u v lam hu huv hv]
  field_simp [hpos.ne']


end SteinGate
