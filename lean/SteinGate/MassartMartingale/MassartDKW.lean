/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-MASSART-M6D: the DKW–Massart counting bound and the level bridge

**Source.** J.-Y. Le Boudec, *An Elementary Proof of the Dvoretzky–Kiefer–Wolfowitz–Massart
Inequality*, arXiv:2607.04387 (2026), §2.2–2.4; H. W. J. Reeve, *A short proof of the
Dvoretzky–Kiefer–Wolfowitz–Massart inequality*, arXiv:2403.16651 (2024). The theorem is
Massart (1990).

**What this file proves.** `MassartMinimax.exists_lam_massartG_lt` produces, for every `η > 0`,
a single `λ > 0` with `g(k, λ) < -2 n ε² + η` at every integer level `k ≤ K`. Feeding this into
`massartM_count_bound` with `δ = (1+λ)^n e^{2nε²-η}` gives the counting bound
`q ≤ e^{-2nε²+η}`; letting `η → 0` gives the sharp constant `e^{-2nε²}`.

The second half converts the counting event into the level-crossing event of the
Kolmogorov–Smirnov statistic, which is the form Massart's theorem is stated in:

- `not_hittingEvent_iff`: `¬ hittingEvent f ε k ↔ n - k ≤ #{i : u_k < f i}`, purely
  combinatorial (rank counting plus `Finset.card_filter_add_card_filter_not`);
- `counting_event_eq`: over the box `[0,1]^n`, the existential over `Fin n` collapses to the
  existential over `k ≤ K`, because `u_k ≥ 1` for `k > K`;
- `pi_event_eq`: the two events agree almost surely under the product uniform law;
- `massart_pi_bound`: the DKW–Massart bound for the product measure.

**Roadmap.**
- ✔ `exists_exp_add_le` — an `η` small enough that `e^{a+η} ≤ e^a + δ`
- ✔ `massart_counting_bound_eta` — the counting bound at fixed `η > 0`
- ✔ `massart_counting_bound` — the sharp constant after `η → 0`
- ✔ `not_hittingEvent_iff` — the rank-counting bridge
- ✔ `counting_event_eq` — truncation at `K = n - ⌊nε⌋ - 1`
- ✔ `pi_event_eq` — almost-sure agreement on the product space
- ✔ `massart_pi_bound` — the product-measure DKW–Massart bound
-/
import SteinGate.MassartMartingale.MassartMinimax
import SteinGate.MassartMartingale.MassartPinsker
import SteinGate.MassartMartingale.MassartCounting
import SteinGate.OrderStatistics.OrderStatistics

open scoped NNReal ENNReal

namespace SteinGate
open Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology

/-! ## Part 1: from the saddle point to the counting bound -/

/-- For every `δ > 0` there is `η > 0` with `e^{a+η} ≤ e^a + δ`. -/
lemma exists_exp_add_le {a δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ Real.exp (a + η) ≤ Real.exp a + δ := by
  have htend : Tendsto (fun η : ℝ => Real.exp (a + η)) (𝓝 0) (𝓝 (Real.exp a)) := by
    have h : Tendsto (fun η : ℝ => a + η) (𝓝 (0 : ℝ)) (𝓝 (a + 0)) :=
      tendsto_const_nhds.add tendsto_id
    simpa only [Function.comp_def, add_zero] using (Real.continuous_exp.tendsto (a + 0)).comp h
  have hev : ∀ᶠ η : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Real.exp (a + η) < Real.exp a + δ :=
    (tendsto_order.1 (htend.mono_left inf_le_left)).2 _ (by linarith)
  have hpos : ∀ᶠ η : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < η := self_mem_nhdsWithin
  obtain ⟨η, h1, h2⟩ := (hev.and hpos).exists
  exact ⟨η, h2, h1.le⟩

/-- The counting bound at fixed `η > 0`. -/
theorem massart_counting_bound_eta {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {η : ℝ} (hη : 0 < η) :
    (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)).real
      {U | ∃ k ≤ massartK n ε, n - k ≤
        (Finset.univ.filter (fun i => massartU n ε k < U i)).card}
      ≤ Real.exp (-2 * (n : ℝ) * ε ^ 2 + η) := by
  obtain ⟨lam, hlam, hgl⟩ := exists_lam_massartG_lt hn hε0 hε1 hη
  set δ : ℝ := (1 + lam) ^ n * Real.exp (2 * (n : ℝ) * ε ^ 2 - η) with hδdef
  have h1lam : (0 : ℝ) < 1 + lam := by linarith
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact mul_pos (pow_pos h1lam _) (Real.exp_pos _)
  have hKn : massartK n ε ≤ n := by
    have := floor_mul_add_one_le_self n hn hε0.le hε1
    unfold massartK
    omega
  have hδk : ∀ k ≤ massartK n ε,
      δ ≤ (1 + lam / (1 - massartU n ε k)) ^ (n - k) := by
    intro k hk
    have huk : massartU n ε k < 1 := by
      have hmono : massartU n ε k ≤ massartU n ε (massartK n ε) := massartU_mono hn ε hk
      have := massartK_lt_one hn hε0.le hε1
      linarith
    have hkn : k ≤ n := le_trans hk hKn
    have hden_pos : 0 < 1 - massartU n ε k := by linarith
    set c : ℝ := 1 + lam / (1 - massartU n ε k) with hcdef
    have hcpos : 0 < c := by
      rw [hcdef]
      have : 0 ≤ lam / (1 - massartU n ε k) := div_nonneg hlam.le hden_pos.le
      linarith
    have harg : 1 - ε - (k : ℝ) / (n : ℝ) = 1 - massartU n ε k := by
      unfold massartU
      ring
    have hg := hgl k hk
    unfold massartG at hg
    rw [harg] at hg
    have hlogδ : Real.log δ = (n : ℝ) * Real.log (1 + lam)
        + (2 * (n : ℝ) * ε ^ 2 - η) := by
      rw [hδdef, Real.log_mul (pow_pos h1lam n).ne' (Real.exp_pos _).ne', Real.log_pow,
        Real.log_exp]
    have hlogc : Real.log (c ^ (n - k)) = ((n : ℝ) - (k : ℝ)) * Real.log c := by
      rw [Real.log_pow]
      rw [Nat.cast_sub hkn]
    have hltlog : Real.log δ < Real.log (c ^ (n - k)) := by
      rw [hlogδ, hlogc]
      linarith
    exact (Real.log_le_log_iff hδpos (pow_pos hcpos _)).mp hltlog.le
  have hmain := massartM_count_bound hn hε0.le hε1 hlam
    (massartK_lt_one hn hε0.le hε1) hKn hδpos hδk
  have hratio : (1 + lam) ^ n / δ = Real.exp (-2 * (n : ℝ) * ε ^ 2 + η) := by
    rw [hδdef]
    have hpow : (1 + lam) ^ n ≠ 0 := (pow_pos h1lam n).ne'
    have hexp : Real.exp (2 * (n : ℝ) * ε ^ 2 - η) ≠ 0 := (Real.exp_pos _).ne'
    rw [div_eq_iff (mul_ne_zero hpow hexp)]
    have hone : Real.exp (-2 * (n : ℝ) * ε ^ 2 + η) *
        Real.exp (2 * (n : ℝ) * ε ^ 2 - η) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      simp
    calc (1 + lam) ^ n = (1 + lam) ^ n * 1 := by ring
      _ = (1 + lam) ^ n * (Real.exp (-2 * (n : ℝ) * ε ^ 2 + η) *
            Real.exp (2 * (n : ℝ) * ε ^ 2 - η)) := by rw [hone]
      _ = Real.exp (-2 * (n : ℝ) * ε ^ 2 + η) * ((1 + lam) ^ n *
            Real.exp (2 * (n : ℝ) * ε ^ 2 - η)) := by ring
  rw [hratio] at hmain
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain
  rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2

/-- The sharp counting bound: `q ≤ e^{-2nε²}`. -/
theorem massart_counting_bound {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)).real
      {U | ∃ k ≤ massartK n ε, n - k ≤
        (Finset.univ.filter (fun i => massartU n ε k < U i)).card}
      ≤ Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨η, hη, hsmall⟩ := exists_exp_add_le (a := -2 * (n : ℝ) * ε ^ 2) hδ
  exact (massart_counting_bound_eta hn hε0 hε1 hη).trans hsmall

/-! ## Part 2: the level-crossing bridge -/

/-- Rank counting: failing the `k`-th hitting event is the same as having at least `n - k`
sample points above the level `u_k = ε + k/n`. -/
lemma not_hittingEvent_iff {n : ℕ} {f : Fin n → ℝ} (hf : Function.Injective f)
    (ε : ℝ) (k : Fin n) :
    ¬ hittingEvent f ε k ↔
      n - (k : ℕ) ≤ (Finset.univ.filter (fun i => massartU n ε (k : ℕ) < f i)).card := by
  have hrankle : rankAt f (massartU n ε (k : ℕ)) ≤ n := by
    unfold rankAt
    simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => orderStat f i ≤ massartU n ε (k : ℕ))
  have hcard : (Finset.univ.filter (fun i => massartU n ε (k : ℕ) < f i)).card
      = n - rankAt f (massartU n ε (k : ℕ)) := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i => f i ≤ massartU n ε (k : ℕ))
    simp only [Finset.card_univ, Fintype.card_fin] at hsplit
    have hcompl : (Finset.univ.filter (fun i => ¬ f i ≤ massartU n ε (k : ℕ))).card
        = (Finset.univ.filter (fun i => massartU n ε (k : ℕ) < f i)).card := by
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    have hrank : rankAt f (massartU n ε (k : ℕ))
        = (Finset.univ.filter (fun i => f i ≤ massartU n ε (k : ℕ))).card := by
      unfold rankAt
      exact (card_filter_le_orderStat (f := f) (t := massartU n ε (k : ℕ))).symm
    rw [← hcompl, hrank]
    omega
  have hnk : ¬ (orderStat f k ≤ massartU n ε (k : ℕ)) ↔
      rankAt f (massartU n ε (k : ℕ)) ≤ (k : ℕ) := by
    rw [orderStat_le_iff_lt_rank hf]
    omega
  have harg : ε + (k : ℝ) / (n : ℝ) = massartU n ε (k : ℕ) := rfl
  rw [hittingEvent, harg, hnk, hcard]
  omega

/-- The last admissible level `K` really is the last one: `massartK n ε < n`. -/
lemma massartK_lt_n {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    massartK n ε < n := by
  have := floor_mul_add_one_le_self n hn hε0 hε1
  unfold massartK
  omega

/-- Over the box `[0,1]^n`, the existential over all `k : Fin n` collapses to the existential
over `k ≤ K`: for `k > K` the level `u_k` is at least `1`, so the hitting event is automatic. -/
lemma counting_event_eq {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {U : Fin n → ℝ} (hU : Function.Injective U) (hbox : ∀ i, U i ∈ Set.Icc (0 : ℝ) 1) :
    (∃ k : Fin n, ¬ hittingEvent U ε k) ↔
      ∃ k ≤ massartK n ε, n - k ≤
        (Finset.univ.filter (fun i => massartU n ε k < U i)).card := by
  constructor
  · rintro ⟨k, hk⟩
    have hlt : massartU n ε (k : ℕ) < orderStat U k := by
      have h := hk
      unfold hittingEvent at h
      have harg : ε + (k : ℝ) / (n : ℝ) = massartU n ε (k : ℕ) := rfl
      rw [harg] at h
      exact not_le.mp h
    have hord1 : orderStat U k ≤ 1 := by
      have heq : orderStat U k = U (Tuple.sort U k) := rfl
      rw [heq]
      exact (hbox (Tuple.sort U k)).2
    have huk : massartU n ε (k : ℕ) < 1 := lt_of_lt_of_le hlt hord1
    have hkK : (k : ℕ) ≤ massartK n ε := by
      by_contra hcon
      push Not at hcon
      have hle := one_le_massartU_of_K_lt hn hε0.le hε1 hcon
      linarith
    exact ⟨(k : ℕ), hkK, (not_hittingEvent_iff hU ε k).mp hk⟩
  · rintro ⟨k, hkK, hkc⟩
    have hkn : k < n := lt_of_le_of_lt hkK (massartK_lt_n hn hε0.le hε1)
    exact ⟨⟨k, hkn⟩, (not_hittingEvent_iff hU ε ⟨k, hkn⟩).mpr hkc⟩

/-- Under the product uniform law the two events agree almost surely. -/
lemma pi_event_eq {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    {U : Fin n → ℝ | ∃ k : Fin n, ¬ hittingEvent U ε k}
      =ᵐ[Measure.pi (fun _ : Fin n => uniformOnUnitInterval)]
    {U : Fin n → ℝ | ∃ k ≤ massartK n ε, n - k ≤
      (Finset.univ.filter (fun i => massartU n ε k < U i)).card} := by
  have hindep : iIndepFun (fun (i : Fin n) (U : Fin n → ℝ) => U i)
      (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hlaw : ∀ i : Fin n,
      (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)).map (fun U => U i)
        = uniformOnUnitInterval :=
    fun i => (measurePreserving_eval _ i).map_eq
  have hinj : ∀ᵐ U ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval)),
      Function.Injective U :=
    ae_injective_of_atomless hindep (fun i => measurable_pi_apply i) hlaw
  filter_upwards [hinj, ae_mem_massartBox n] with U hU hbox
  have hbox' : ∀ i, U i ∈ Set.Icc (0 : ℝ) 1 := fun i => hbox i (Set.mem_univ i)
  exact counting_event_eq hn hε0 hε1 hU hbox'

/-! ## Part 3: measurability and the product-measure bound -/

lemma measurableSet_countingEvent (n : ℕ) (ε : ℝ) (K : ℕ) :
    MeasurableSet {U : Fin n → ℝ | ∃ k ≤ K, n - k ≤
      (Finset.univ.filter (fun i => massartU n ε k < U i)).card} := by
  have hfs : ∀ k : ℕ, MeasurableSet {U : Fin n → ℝ | n - k ≤
      (Finset.univ.filter (fun i => massartU n ε k < U i)).card} := by
    intro k
    have hcard : Measurable (fun U : Fin n → ℝ =>
        (Finset.univ.filter (fun i => massartU n ε k < U i)).card) := by
      have hsum : (fun U : Fin n → ℝ =>
          (Finset.univ.filter (fun i => massartU n ε k < U i)).card)
          = fun U => ∑ i : Fin n, if massartU n ε k < U i then (1 : ℕ) else 0 := by
        funext U
        rw [Finset.card_filter]
      rw [hsum]
      exact Finset.measurable_sum _ (fun i _ => Measurable.ite
        (measurableSet_Ioi.preimage (measurable_pi_apply i)) measurable_const measurable_const)
    exact measurableSet_le measurable_const hcard
  have heq : {U : Fin n → ℝ | ∃ k ≤ K, n - k ≤
        (Finset.univ.filter (fun i => massartU n ε k < U i)).card}
      = ⋃ k ∈ Finset.range (K + 1), {U : Fin n → ℝ | n - k ≤
        (Finset.univ.filter (fun i => massartU n ε k < U i)).card} := by
    ext U
    simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ (fun k _ => hfs k)

/-- **The DKW–Massart bound for the product uniform law.** -/
theorem massart_pi_bound {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)).real
      {U | ∃ k : Fin n, ¬ hittingEvent U ε k}
      ≤ Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  rw [measureReal_congr (pi_event_eq hn hε0 hε1)]
  exact massart_counting_bound hn hε0 hε1

end SteinGate
