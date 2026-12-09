/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-MASSART-M3: the expectation and Doob's maximal inequality

**Source.** J.-Y. Le Boudec, *An Elementary Proof of the Dvoretzky–Kiefer–Wolfowitz–Massart
Inequality*, arXiv:2607.04387 (2026), §2.3–2.4; H. W. J. Reeve, *A short proof of the
Dvoretzky–Kiefer–Wolfowitz–Massart inequality*, arXiv:2403.16651 (2024). The theorem is
Massart (1990).

**What this file proves.** Two things.

1. The one-coordinate weight integral
   `∫ x, c ^ 1{ε < x} ∂uniformOnUnitInterval = ε + c * (1 - ε)`, and from it
   `∫ M_0 = (1+λ)^n`. The martingale of `MassartMartingaleStep.lean` then propagates this
   along the chain `∫ M_{k+1} = ∫ M_k` (`setIntegral_massartM_succ` at `s = univ`), and the
   process is constant after level `K`, giving `∫ M_n = (1+λ)^n`.

2. Doob's maximal inequality (`MeasureTheory.maximal_ineq`) applied to `M`: for every
   `δ > 0`,
   `μ {∃ k ≤ K, δ ≤ M_k} ≤ (1+λ)^n / δ`.
   The sup inside Doob's inequality is over `k ∈ {0,…,n}`; since `M` is constant after `K`
   and `K ≤ n`, the union event is contained in the sup event.

**Roadmap.**
- ✔ `integral_massartWeight` — the one-coordinate weight integral
- ✔ `integral_massartM_zero` — `∫ M_0 = (1+λ)^n`
- ✔ `integral_massartM_eq`, `integral_massartM_n` — the chain to `∫ M_n = (1+λ)^n`
- ✔ `massartM_doob` — Doob's inequality in sup form
- ✔ `massartM_union_bound` — the union bound over `k ≤ K`
- ⏳ the relaxed optimisation in `x` (M4)
- ⏳ the final `e^{-2nε²}` assembly (M6)
-/
import SteinGate.MassartMartingale.MassartMartingaleStep

open scoped NNReal ENNReal

namespace SteinGate
open MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory


lemma integral_massartWeight {ε c : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    ∫ x, c ^ (if ε < x then 1 else 0) ∂uniformOnUnitInterval = ε + c * (1 - ε) := by
  have hfun : (fun x : ℝ => c ^ (if ε < x then 1 else 0))
      = (fun x : ℝ => if ε < x then c else 1) := by
    funext x
    by_cases h : ε < x
    · rw [if_pos h, if_pos h, pow_one]
    · rw [if_neg h, if_neg h, pow_zero]
  have hsplit : Set.Icc (0:ℝ) 1 = Set.Icc 0 ε ∪ Set.Ioc ε 1 := by
    ext x
    constructor
    · rintro ⟨h0, h1⟩
      by_cases h : x ≤ ε
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨lt_of_not_ge h, h1⟩
    · rintro (⟨h0, h⟩ | ⟨h, h1⟩)
      · exact ⟨h0, le_trans h (le_of_lt hε1)⟩
      · exact ⟨le_trans hε0 (le_of_lt h), h1⟩
  have hdisj : Disjoint (Set.Icc (0:ℝ) ε) (Set.Ioc ε 1) := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact absurd hy.1 (not_lt.mpr hx.2)
  have hms : Measurable (fun x : ℝ => c ^ (if ε < x then 1 else 0)) := by
    rw [hfun]
    exact Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have hbound : ∀ x : ℝ, ‖c ^ (if ε < x then 1 else 0)‖ ≤ max 1 ‖c‖ := by
    intro x
    rw [congrFun hfun x]
    by_cases h : ε < x
    · rw [if_pos h]
      exact le_max_right _ _
    · rw [if_neg h]
      exact le_trans (le_of_eq (by simp)) (le_max_left _ _)
  have hint : IntegrableOn (fun x : ℝ => c ^ (if ε < x then 1 else 0)) (Set.Ioc ε 1)
      uniformOnUnitInterval :=
    (Integrable.of_bound hms.aestronglyMeasurable (max 1 ‖c‖)
      (Filter.Eventually.of_forall hbound)).integrableOn
  have hsupp : ∀ᵐ x ∂uniformOnUnitInterval, x ∈ Set.Icc (0:ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hstep : ∫ x, c ^ (if ε < x then 1 else 0) ∂uniformOnUnitInterval
      = ∫ x in Set.Icc (0:ℝ) 1, c ^ (if ε < x then 1 else 0) ∂uniformOnUnitInterval := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [hsupp] with x hx
    simp [Set.indicator, hx]
  rw [hstep, hsplit, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
    ((Integrable.of_bound hms.aestronglyMeasurable (max 1 ‖c‖)
      (Filter.Eventually.of_forall hbound)).integrableOn) hint]
  rw [integral_Icc_pow_indicator ε ε c hε0 le_rfl (le_of_lt hε1),
    integral_Ioc_pow_indicator ε ε c hε0 le_rfl (le_of_lt hε1)]
  ring


open MeasureTheory ProbabilityTheory


lemma integral_massartM_zero {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {lam : ℝ} (hlam : 0 < lam) (K : ℕ) :
    ∫ U, massartM n ε lam K 0 U ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval))
      = (1 + lam) ^ n := by
  have hc : 0 < 1 + lam / (1 - ε) := by
    have h1 : (0:ℝ) < 1 - ε := by linarith
    have h2 : 0 < lam / (1 - ε) := div_pos hlam h1
    linarith
  have hMeq : ∀ U : Fin n → ℝ, massartM n ε lam K 0 U =
      ∏ i, (1 + lam / (1 - ε)) ^ (if ε < U i then 1 else 0) := by
    intro U
    unfold massartM
    rw [show min 0 K = 0 from rfl]
    rw [show massartU n ε 0 = ε from by unfold massartU; simp]
    rw [max_eq_left (le_of_lt hc)]
  simp_rw [hMeq]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun _ x => (1 + lam / (1 - ε)) ^ (if ε < x then 1 else 0))
    (μ := fun _ => uniformOnUnitInterval)]
  rw [Finset.prod_const]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [integral_massartWeight hε0 hε1]
  congr 1
  have h1 : (1:ℝ) - ε ≠ 0 := by linarith
  field_simp
  ring

lemma integral_massartM_eq {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {lam : ℝ} (hlam : 0 < lam) {K : ℕ} (hK1 : massartU n ε K < 1) :
    ∀ k ≤ K, ∫ U, massartM n ε lam K k U ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval))
      = (1 + lam) ^ n := by
  intro k hk
  induction k with
  | zero => exact integral_massartM_zero hn hε0 hε1 hlam K
  | succ j ih =>
    have hj : j ≤ K := by omega
    have hstep := setIntegral_massartM_succ hn hε0 hlam (K := K) (k := j) hk hK1 (Set.univ)
      (MeasurableSet.univ : MeasurableSet[MeasurableSpace.comap (massartBits n ε j) ⊤] Set.univ)
    simp only [MeasureTheory.setIntegral_univ] at hstep
    rw [hstep, ih hj]

lemma integral_massartM_n {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {lam : ℝ} (hlam : 0 < lam) {K : ℕ} (hK1 : massartU n ε K < 1) :
    ∫ U, massartM n ε lam K n U ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval))
      = (1 + lam) ^ n := by
  by_cases h : n ≤ K
  · exact integral_massartM_eq hn hε0 hε1 hlam hK1 n h
  · have hK : K < n := Nat.lt_of_not_le h
    have hMn : massartM n ε lam K n = massartM n ε lam K K := by
      funext U
      unfold massartM
      rw [min_eq_right (le_of_lt hK), min_eq_right le_rfl]
    rw [hMn]
    exact integral_massartM_eq hn hε0 hε1 hlam hK1 K le_rfl


open MeasureTheory ProbabilityTheory

theorem massartM_doob {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {lam : ℝ} (hlam : 0 < lam) {K : ℕ} (hK1 : massartU n ε K < 1) {δ : NNReal} (hδ : δ ≠ 0) :
    (Measure.pi (fun _ : Fin n => uniformOnUnitInterval))
        {U | (δ : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun k => massartM n ε lam K k U)}
      ≤ ENNReal.ofReal ((1 + lam) ^ n / (δ : ℝ)) := by
  have hδpos : (0:ℝ) < (δ:ℝ) := by
    have h0 : (0:NNReal) < δ := lt_of_le_of_ne (zero_le : (0:NNReal) ≤ δ) (Ne.symm hδ)
    exact_mod_cast h0
  have hsub : Submartingale (massartM n ε lam K) (massartFiltration n ε K)
      (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)) :=
    (massartM_martingale hn hε0 hlam hK1).submartingale
  have hnonneg : 0 ≤ massartM n ε lam K := fun k => massartM_nonneg n ε lam K k
  have hmain := MeasureTheory.maximal_ineq hsub hnonneg (ε := δ) n
  have hInt : ∫ U in {U : Fin n → ℝ | (δ : ℝ) ≤ (Finset.range (n + 1)).sup'
        Finset.nonempty_range_add_one (fun k => massartM n ε lam K k U)},
      massartM n ε lam K n U ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval))
      ≤ (1 + lam) ^ n :=
    le_trans (MeasureTheory.setIntegral_le_integral
      (massartM_integrable n ε lam K n)
      (Filter.Eventually.of_forall fun U => massartM_nonneg n ε lam K n U))
      (le_of_eq (integral_massartM_n hn hε0 hε1 hlam hK1))
  rw [ENNReal.ofReal_div_of_pos hδpos, ENNReal.ofReal_coe_nnreal]
  refine (ENNReal.le_div_iff_mul_le (Or.inl ?_) (Or.inl ?_)).mpr ?_
  · exact ne_of_gt (ENNReal.coe_pos.mpr hδpos)
  · exact ENNReal.coe_ne_top
  · rw [mul_comm]
    exact hmain.trans (ENNReal.ofReal_le_ofReal hInt)

theorem massartM_union_bound {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {lam : ℝ} (hlam : 0 < lam) {K : ℕ} (hK1 : massartU n ε K < 1) (hKn : K ≤ n)
    {δ : NNReal} (hδ : δ ≠ 0) :
    (Measure.pi (fun _ : Fin n => uniformOnUnitInterval))
        {U | ∃ k ≤ K, (δ : ℝ) ≤ massartM n ε lam K k U}
      ≤ ENNReal.ofReal ((1 + lam) ^ n / (δ : ℝ)) := by
  refine le_trans (MeasureTheory.measure_mono ?_) (massartM_doob hn hε0 hε1 hlam hK1 hδ)
  rintro U ⟨k, hk, hkδ⟩
  exact hkδ.trans
    (Finset.le_sup' (fun k => massartM n ε lam K k U)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans hk hKn))))

end SteinGate
