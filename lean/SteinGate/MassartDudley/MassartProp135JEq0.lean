/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Proposition 1.35, the `j = 0` case: `Pr(τₙ = ε) = (1-ε)^n`

R.M. Dudley, *Uniform Central Limit Theorems* (2nd ed.), §1.5, Proposition 1.35, states
separately (printed p. 41): for `j = 0`, `Pr(τₙ = ε) = p_{λ,n}(0) := (1-ε)^n`.

**Why this case is far easier than `j ≥ 1`.** Setting `m = 0` in the already-closed
`levelCrossingTime_eq_iff`, the hitting-event conjunction's first clause (`∀ k, (k:ℕ) < 0 → …`)
is vacuously true, leaving `{τₙ = ε} = A'_0ᶜ = \{orderStat f 0 > ε\}` — i.e. the event that the
*minimum* order statistic exceeds `ε`. But the minimum of `n` iid samples exceeds `ε` **iff every
sample exceeds `ε`** (`orderStat_zero_gt_iff` below) — a purely combinatorial fact about
`Tuple.sort`, no order-statistics *density* theory needed. The probability of "every sample
exceeds `ε`" is then a direct independence computation: `{ω | ∀i, ε<Xᵢω}` is the preimage of the
RECTANGULAR box `Set.univ.pi (fun _ => Set.Ioi ε)` under the iid tuple map, whose measure factors
via `MeasureTheory.Measure.pi_pi` (a Mathlib primitive for rectangular boxes — no Fubini-peel of
a non-rectangular region needed, unlike the `j ≥ 1` case's `VolumeOfHittingRegion`) into
`∏ᵢ Pr(Xᵢ>ε) = (1-ε)^n`. -/
import SteinGate.OrderStatistics.OrderStatistics

namespace SteinGate

open MeasureTheory ProbabilityTheory

/-- **The minimum order statistic is a lower bound for every sample value.** -/
theorem orderStat_zero_le {n : ℕ} (f : Fin n → ℝ) (hn : 0 < n) (i : Fin n) :
    orderStat f ⟨0, hn⟩ ≤ f i := by
  haveI : NeZero n := ⟨hn.ne'⟩
  have hmono : Monotone (f ∘ Tuple.sort f) := Tuple.monotone_sort f
  have h0le : (⟨0, hn⟩ : Fin n) ≤ (Tuple.sort f).symm i := Fin.zero_le _
  have hstep := hmono h0le
  simp only [Function.comp_apply] at hstep
  rwa [Equiv.apply_symm_apply] at hstep

/-- **The minimum-exceeds-threshold characterization**: `orderStat f 0 > ε` iff every sample
value exceeds `ε`. The forward direction uses `orderStat_zero_le`; the reverse direction uses
that `orderStat f 0` is itself one of the sample values (`f (Tuple.sort f 0)`), definitionally. -/
theorem orderStat_zero_gt_iff {n : ℕ} (f : Fin n → ℝ) (hn : 0 < n) (ε : ℝ) :
    ε < orderStat f ⟨0, hn⟩ ↔ ∀ i, ε < f i := by
  constructor
  · intro h i
    exact lt_of_lt_of_le h (orderStat_zero_le f hn i)
  · intro h
    exact h _

/-- **`Pr(∀i, εᵢ<Xᵢ) = (1-ε)^n`**, for `X` iid `uniformOnUnitInterval`: the independence
computation via `Measure.pi_pi` on the rectangular box `Set.univ.pi (fun _ => Ioi ε)`. -/
theorem massart_prob_all_gt {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (X : Fin n → Ω → ℝ) (hX_indep : iIndepFun X μ)
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, μ.map (X i) = uniformOnUnitInterval)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    μ.real {ω | ∀ i, ε < X i ω} = (1 - ε) ^ n := by
  have hset : {ω | ∀ i, ε < X i ω}
      = (fun ω i => X i ω) ⁻¹' (Set.univ.pi (fun _ : Fin n => Set.Ioi ε)) := by
    ext ω; simp [Set.mem_pi]
  rw [hset]
  have hprodlaw : μ.map (fun ω i => X i ω)
      = Measure.pi (fun _ : Fin n => uniformOnUnitInterval) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX_meas i).aemeasurable)).mp hX_indep]
    congr 1; funext i; exact hX_law i
  have hmeasf : Measurable (fun ω i => X i ω) := Measurable.of_eval hX_meas
  have hRmeas : MeasurableSet (Set.univ.pi (fun _ : Fin n => Set.Ioi ε)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)
  have hIoiVal : uniformOnUnitInterval (Set.Ioi ε) = ENNReal.ofReal (1 - ε) := by
    unfold uniformOnUnitInterval
    rw [Measure.restrict_apply measurableSet_Ioi]
    rw [show Set.Ioi ε ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc ε 1 from by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun ⟨h3, _, h2⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith, h2⟩⟩]
    rw [Real.volume_Ioc]
  rw [Measure.real, Measure.map_apply hmeasf hRmeas |>.symm, hprodlaw,
    Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hIoiVal,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 1 - ε)]

/-- **Proposition 1.35, `j = 0`**: `Pr(τₙ = ε) = (1-ε)^n`, for `X` iid `uniformOnUnitInterval`.
Combines the already-closed `levelCrossingTime_eq_iff` (at `m = 0`, using
`ae_injective_of_atomless` for a.e. injectivity and the same `hex_ae` non-degeneracy hypothesis
`massart_prob135_levelCrossing` needs — see that theorem's docstring) with
`orderStat_zero_gt_iff` and `massart_prob_all_gt`. -/
theorem massart_prob135_jeq0 {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ) (hX_indep : iIndepFun X μ)
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, μ.map (X i) = uniformOnUnitInterval)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hbound : ε + ((n : ℝ) - 1) / n ≤ 1)
    (hex_ae : ∀ᵐ ω ∂μ, ∃ k : Fin n, ¬ hittingEvent (fun i => X i ω) ε k) :
    μ.real {ω | levelCrossingTime (fun i => X i ω) ε = ε} = (1 - ε) ^ n := by
  have hinj : ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω) :=
    ae_injective_of_atomless hX_indep hX_meas hX_law
  have hset : {ω | levelCrossingTime (fun i => X i ω) ε = ε}
      =ᵐ[μ] {ω | ∀ i, ε < X i ω} := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hinj, hex_ae] with ω hω hexω
    have hiff := levelCrossingTime_eq_iff hω hn ε hε0 0 hn
      (by simpa using hε1) hbound hexω
    simp only [Nat.cast_zero, zero_div, add_zero] at hiff
    rw [hiff]
    constructor
    · rintro ⟨-, hAc⟩
      rw [← orderStat_zero_gt_iff (fun i => X i ω) hn ε]
      simpa [hittingEvent] using hAc
    · intro h
      refine ⟨fun k hk => absurd hk (by omega), ?_⟩
      have := (orderStat_zero_gt_iff (fun i => X i ω) hn ε).mpr h
      simpa [hittingEvent] using this
  rw [measureReal_congr hset]
  exact massart_prob_all_gt μ n X hX_indep hX_meas hX_law ε hε0.le hε1

end SteinGate
