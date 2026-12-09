/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Massart 1990 Theorem 1: the sharp sup-norm DKW constant

**Scope.** This file assembles the final theorem — Massart (1990) Theorem 1, the sharp
sup-norm DKW constant:

    P(∃ x ∈ [0,1], ε ≤ F_n(x) − F(x)) ≤ exp(−2nε²)

for an iid sample `X_1, …, X_n ~ Uniform(0,1)` with empirical CDF `F_n`.

This file contains two independent things.

**1. The theorem, via the forward-martingale route (the proof used).** The headline
`massart_theorem1_all_eps` proves the statement for every `ε > 0`, with no `hbound`, by
the Reeve (2024) / Le Boudec (2026) argument assembled in
`SteinGate.MassartMartingale.MassartDKW`:
1. For `ε ≥ 1`, `oneSidedKS_le_one` makes the event empty.
2. For `0 < ε < 1`, a.e. injectivity and a.e. `[0,1]`-membership convert `oneSidedKS > ε`
   into the counting event `∃ k ≤ K, n-k ≤ #{i : u_k < X_i}` via
   `oneSidedKS_gt_iff_exists_not_hittingEvent` and
   `MassartMartingale.counting_event_eq`.
3. `Measure.map_apply` and the iid joint law transport the event to the product law.
4. `MassartMartingale.massart_counting_bound` gives `exp(-2nε²)`.

`massart_theorem1` keeps its historical signature and is a one-line corollary; its
`stirling17` and `massartEq` parameters are retained but no longer consumed.

**2. The Dudley level-crossing chain (independent, not used above).** The file also
formalizes Dudley's §1.5 route:
1. **Level-crossing decomposition**: `{D_n > ε} = ⋃_{j=0}^{J} {τₙ = ε+j/n}` (disjoint union)
2. **Proposition 1.35** (Smirnov): `Pr(τₙ = ε+j/n) = p_{λ,n}(j)` — proved
3. **Proposition 1.36**: `p_{λ,n}(j) ≤ (1/n)·(corrections)·f_λ(s_j)` — proved in
   `MassartProp136JGe1Full`/`MassartProp136JEq0Full`
4. **Sum-to-integral**: not assembled here, because the old `hbound` range is disjoint from
   the `2 ≤ nε` range of Proposition 1.36. The martingale route above replaces it.

**Status (2026-10-30).** `massart_theorem1_all_eps` and `massart_theorem1` are proved;
this file has 0 `sorry`.

**Named hypotheses retained in `massart_theorem1`** (vestigial, not consumed):
- `DudleyTheorem117` (Stirling's formula, cited from Feller 1968)
- `MassartEq1112` (the Csáki-density integral, cited from Dudley's Theorem 1.5)

**References.** P. Massart (1990), *Ann. Probab.* **18**(3), 1269–1283, Theorem 1 (p. 1270);
R.M. Dudley, *Uniform Central Limit Theorems* (2nd ed.), §1.5, Theorem 1.5 (p. 52) and
Proposition 1.34–1.36 (pp. 47–50).
-/
import SteinGate.MassartDudley.MassartProp136JGe1Full
import SteinGate.MassartDudley.MassartProp136JEq0Full
import SteinGate.MassartDudley.MassartProp135JEq0
import SteinGate.MassartDudley.MassartProp135Assembly
import SteinGate.MassartDudley.MassartLemma141
import SteinGate.MassartDudley.MassartStirlingChooseBound
import SteinGate.MassartMartingale.MassartDKW
import SteinGate.OrderStatistics.OrderStatistics

namespace SteinGate

open MeasureTheory ProbabilityTheory Real Set Filter Finset
open scoped ENNReal

/-! ## The one-sided KS statistic

Dudley's `D_n^-` (the one-sided Kolmogorov–Smirnov statistic): the supremum of
`t - U_n(t)` over `t ∈ [0,1]`, where `U_n(t)` is the empirical CDF. -/

/-- The one-sided KS statistic `D_n^-(f) := sSup_{t ∈ [0,1]} (t - empiricalCdf f t)`.
This is Dudley's `D_n^-` and Massart's sup-norm deviation for the one-sided case. -/
noncomputable def oneSidedKS (f : Fin n → ℝ) : ℝ :=
  sSup (Set.image (fun t => t - empiricalCdf f t) (Set.Icc (0 : ℝ) 1))

theorem orderStat_mem_Icc {n : ℕ} {f : Fin n → ℝ}
    (hf01 : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) (k : Fin n) :
    orderStat f k ∈ Set.Icc (0 : ℝ) 1 := by
  simpa [orderStat] using hf01 (Tuple.sort f k)

theorem oneSidedKS_gt_iff_exists_not_hittingEvent {n : ℕ} {f : Fin n → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hf : Function.Injective f) (hn : 0 < n)
    (hf01 : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    oneSidedKS f > ε ↔ ∃ k : Fin n, ¬ hittingEvent f ε k := by
  classical
  have hbdd : BddAbove (Set.image (fun t : ℝ => t - empiricalCdf f t)
      (Set.Icc (0 : ℝ) 1)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hcdf0 : 0 ≤ empiricalCdf f t := by
      unfold empiricalCdf
      positivity
    linarith [ht.2]
  have hne : (Set.image (fun t : ℝ => t - empiricalCdf f t)
      (Set.Icc (0 : ℝ) 1)).Nonempty := by
    refine ⟨0 - empiricalCdf f 0, ?_⟩
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  constructor
  · intro h
    change ε < sSup ((fun t : ℝ => t - empiricalCdf f t) '' Set.Icc (0 : ℝ) 1) at h
    rw [lt_csSup_iff hbdd hne] at h
    rcases h with ⟨v, ⟨t, ht, rfl⟩, hgt⟩
    set k := rankAt f t with hk
    have hk_le : k ≤ n := by
      rw [hk]
      change (Finset.univ.filter (fun k : Fin n => orderStat f k ≤ t)).card ≤ n
      simpa using (Finset.card_filter_le (s := (Finset.univ : Finset (Fin n)))
        (p := fun k => orderStat f k ≤ t))
    have hk_lt : k < n := by
      by_contra hnot
      have hk_eq : k = n := le_antisymm hk_le (by omega)
      have hrank : rankAt f t = n := hk_eq
      have hfilter : (Finset.univ.filter (fun k : Fin n => orderStat f k ≤ t)) = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hklt : (k : ℕ) < rankAt f t := by
          rw [hrank]
          exact k.isLt
        exact (orderStat_le_iff_lt_rank hf t k).mpr hklt
      have hcdf : empiricalCdf f t = 1 := by
        rw [empiricalCdf_eq_card, hfilter]
        simp [Nat.cast_ne_zero.mpr hn.ne']
      have : t - empiricalCdf f t ≤ 0 := by
        rw [hcdf]
        linarith [ht.2]
      linarith
    refine ⟨⟨k, hk_lt⟩, ?_⟩
    have hrank : empiricalCdf f t = (k : ℝ) / n := by
      rw [empiricalCdf_eq_card]
      rfl
    have ht_gt : t > ε + (k : ℝ) / n := by
      change ε < t - empiricalCdf f t at hgt
      rw [hrank] at hgt
      linarith
    have horder_gt : t < orderStat f ⟨k, hk_lt⟩ := by
      by_contra hle
      have hle' : orderStat f ⟨k, hk_lt⟩ ≤ t := le_of_not_gt hle
      have hlt := (orderStat_le_iff_lt_rank hf t ⟨k, hk_lt⟩).mp hle'
      simp [hk] at hlt
    unfold hittingEvent
    exact not_le_of_gt (lt_trans ht_gt horder_gt)
  · rintro ⟨k, hk⟩
    have hk_gt : ε + (k : ℝ) / n < orderStat f k := lt_of_not_ge hk
    let t : ℝ := (ε + (k : ℝ) / n + orderStat f k) / 2
    have ht_lower : ε + (k : ℝ) / n < t := by
      dsimp [t]
      linarith
    have ht_upper : t < orderStat f k := by
      dsimp [t]
      linarith
    have ht0 : 0 ≤ t := by
      have h0 : 0 ≤ ε + (k : ℝ) / n := by positivity
      dsimp [t]
      linarith
    have ht1 : t ≤ 1 := by
      have hk1 : orderStat f k ≤ 1 := (orderStat_mem_Icc hf01 k).2
      dsimp [t]
      linarith
    have hmem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
    have hnot_rank : ¬ (k : ℕ) < rankAt f t := by
      intro hlt
      have hle := (orderStat_le_iff_lt_rank hf t k).mpr hlt
      linarith
    have hrank_le : rankAt f t ≤ (k : ℕ) := le_of_not_gt hnot_rank
    have hcdf : empiricalCdf f t = (rankAt f t : ℝ) / n := by
      rw [empiricalCdf_eq_card]
      rfl
    have hcdf_le : empiricalCdf f t ≤ (k : ℝ) / n := by
      rw [hcdf]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hrank_le) (by positivity)
    have hval : ε < t - empiricalCdf f t := by
      linarith
    change ε < sSup ((fun t : ℝ => t - empiricalCdf f t) '' Set.Icc (0 : ℝ) 1)
    rw [lt_csSup_iff hbdd hne]
    exact ⟨t - empiricalCdf f t, ⟨t, hmem, rfl⟩, hval⟩

/-- The event `{D_n^- > ε}` expressed via the level-crossing time: `D_n^- > ε` iff the
hitting time `τₙ` exists (i.e., `levelCrossingTime f ε ≤ 1`).

The hypothesis `hf01 : ∀ i, f i ∈ Set.Icc 0 1` rules out the boundary degeneracy where
the supremum of `t - empiricalCdf f t` is *attained exactly at `t = 1`* without ever
exceeding `ε` from the left. For uniform-on-`[0,1]` samples (the case used downstream in
`oneSidedKS_eq_sum_levelCrossing` and `massart_theorem1`), this hypothesis is automatic. -/
theorem levelCrossingTime_le_one_iff_exists_not_hittingEvent {n : ℕ} {f : Fin n → ℝ} {ε : ℝ}
    (hf : Function.Injective f) (hn : 0 < n) (hε : 0 < ε)
    (hbound : ε + ((n : ℝ) - 1) / (n : ℝ) ≤ 1) :
    levelCrossingTime f ε ≤ 1 ↔ ∃ k : Fin n, ¬ hittingEvent f ε k := by
  classical
  constructor
  · intro hle
    by_contra hno
    push Not at hno
    have hnoSol : ¬ ∃ t ∈ Set.Icc (0 : ℝ) 1, t - empiricalCdf f t = ε := by
      rintro ⟨t, ht, heq⟩
      set k := rankAt f t with hk
      have hk_le : k ≤ n := by
        rw [hk]
        change (Finset.univ.filter (fun k : Fin n => orderStat f k ≤ t)).card ≤ n
        simpa using (Finset.card_filter_le (s := (Finset.univ : Finset (Fin n)))
          (p := fun k => orderStat f k ≤ t))
      by_cases hklt : k < n
      · have hrank : empiricalCdf f t = (k : ℝ) / n := by
          rw [empiricalCdf_eq_card]
          rfl
        have horder_gt : t < orderStat f ⟨k, hklt⟩ := by
          by_contra hle'
          have hle'' : orderStat f ⟨k, hklt⟩ ≤ t := le_of_not_gt hle'
          have hlt := (orderStat_le_iff_lt_rank hf t ⟨k, hklt⟩).mp hle''
          simp [hk] at hlt
        have hhit : hittingEvent f ε ⟨k, hklt⟩ := by
          by_contra hfail
          exact hfail (hno ⟨k, hklt⟩)
        have hle_order : orderStat f ⟨k, hklt⟩ ≤ ε + (k : ℝ) / n := hhit
        have ht_eq : t = ε + (k : ℝ) / n := by
          rw [hrank] at heq
          linarith
        linarith
      · have hk_eq : k = n := le_antisymm hk_le (by omega)
        have hrank : rankAt f t = n := by
          rw [← hk, hk_eq]
        have hfilter : (Finset.univ.filter (fun k : Fin n => orderStat f k ≤ t)) = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hklt : (k : ℕ) < rankAt f t := by
            rw [hrank]
            exact k.isLt
          exact (orderStat_le_iff_lt_rank hf t k).mpr hklt
        have hcdf : empiricalCdf f t = 1 := by
          rw [empiricalCdf_eq_card, hfilter]
          simp [Nat.cast_ne_zero.mpr hn.ne']
        rw [hcdf] at heq
        linarith [ht.2]
    have h2 : levelCrossingTime f ε = 2 := by
      unfold levelCrossingTime
      rw [dif_neg hnoSol]
    rw [h2] at hle
    norm_num at hle
  · rintro ⟨k, hk⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun k => ¬ hittingEvent f ε k)
    have hSne : S.Nonempty := ⟨k, by simp [S, hk]⟩
    set m0 : Fin n := S.min' hSne with hm0def
    have hm0mem : m0 ∈ S := S.min'_mem hSne
    have hm0fail : ¬ hittingEvent f ε m0 := by
      have hmem := hm0mem
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem
    have hm0min : ∀ k : Fin n, (k : ℕ) < (m0 : ℕ) → hittingEvent f ε k := by
      intro k hklt
      by_contra hfail
      have hkS : k ∈ S := by simp [S, hfail]
      have hle := S.min'_le k hkS
      rw [← hm0def] at hle
      have hle' : (m0 : ℕ) ≤ (k : ℕ) := hle
      omega
    have hbound_m0 : ε + ((m0 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      have hle : ((m0 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
        have hlt := m0.isLt
        have hle' : (m0 : ℕ) ≤ n - 1 := by omega
        calc ((m0 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hle'
          _ = (n : ℝ) - 1 := by
            have h1n : (1:ℕ) ≤ n := hn
            push_cast [Nat.cast_sub h1n]
            ring
      have hn0 : (0:ℝ) ≤ (n:ℝ) := by positivity
      have hdiv : ((m0 : ℕ):ℝ) / (n:ℝ) ≤ ((n:ℝ)-1)/(n:ℝ) := by
        apply div_le_div_of_nonneg_right hle hn0
      linarith [hbound, hdiv]
    have heq := levelCrossingTime_eq_of_hittingEvent hf hn ε hε (m0 : ℕ) m0.isLt
      hbound_m0 hm0min (by simpa using hm0fail)
    rw [heq]
    exact hbound_m0

theorem oneSidedKS_gt_iff_levelCrossing {f : Fin n → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : Function.Injective f) (hn : 0 < n)
    (hf01 : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1)
    (hbound : ε + ((n : ℝ) - 1) / n ≤ 1) :
    oneSidedKS f > ε ↔ levelCrossingTime f ε ≤ 1 := by
  rw [oneSidedKS_gt_iff_exists_not_hittingEvent hε hf hn hf01]
  exact (levelCrossingTime_le_one_iff_exists_not_hittingEvent hf hn hε hbound).symm

/-! ## The level-crossing decomposition

The key identity connecting the sup-norm to the level-crossing probabilities:
`{D_n^- > ε}` is the disjoint union of `{τₙ = ε + j/n}` over `j = 0, …, J`. -/

/-- The maximal index `J` in the level-crossing decomposition. -/
noncomputable def massartJ (n : ℕ) (ε : ℝ) : ℕ :=
  ⌊(n : ℝ) * (1 - ε)⌋.natAbs

theorem ae_forall_mem_Icc_of_uniform {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (X : Fin n → Ω → ℝ)
    (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, μ.map (X i) = uniformOnUnitInterval) :
    ∀ᵐ ω ∂μ, ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have hpre : {ω | ¬ X i ω ∈ Set.Icc (0 : ℝ) 1} = X i ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := rfl
  rw [hpre, ← Measure.map_apply (hX_meas i) measurableSet_Icc.compl, hX_law i]
  unfold uniformOnUnitInterval
  rw [Measure.restrict_apply measurableSet_Icc.compl]
  simp

theorem massartJ_eq_natFloor {n : ℕ} {ε : ℝ} (hε1 : ε ≤ 1) :
    massartJ n ε = ⌊(n : ℝ) * (1 - ε)⌋₊ := by
  unfold massartJ
  have ha : 0 ≤ (n : ℝ) * (1 - ε) := by
    have h1 : 0 ≤ (1 - ε) := by linarith
    positivity
  have hnonneg : 0 ≤ ⌊(n : ℝ) * (1 - ε)⌋ := Int.floor_nonneg.mpr ha
  have h1 : ((⌊(n : ℝ) * (1 - ε)⌋.natAbs : ℕ) : ℤ) = ⌊(n : ℝ) * (1 - ε)⌋ :=
    Int.natAbs_of_nonneg hnonneg
  have h2 : ((⌊(n : ℝ) * (1 - ε)⌋.toNat : ℕ) : ℤ) = ⌊(n : ℝ) * (1 - ε)⌋ :=
    Int.toNat_of_nonneg hnonneg
  have h3 : ⌊(n : ℝ) * (1 - ε)⌋.natAbs = ⌊(n : ℝ) * (1 - ε)⌋.toNat := by
    exact_mod_cast (h1.trans h2.symm)
  rw [h3, Int.floor_toNat]

theorem levelCrossingTime_le_one_iff_exists_j {n : ℕ} {f : Fin n → ℝ} {ε : ℝ}
    (hf : Function.Injective f) (hn : 0 < n) (hε : 0 < ε)
    (hbound : ε + ((n : ℝ) - 1) / (n : ℝ) ≤ 1) :
    levelCrossingTime f ε ≤ 1 ↔
      ∃ j : ℕ, j ≤ massartJ n ε ∧ levelCrossingTime f ε = ε + (j : ℝ) / n := by
  classical
  have hε1 : ε ≤ 1 := by
    have hnum : 0 ≤ (n : ℝ) - 1 := by
      exact sub_nonneg.mpr (by exact_mod_cast hn)
    have hden : 0 ≤ (n : ℝ) := by positivity
    have hnonneg : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg hnum hden
    linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hJeq : massartJ n ε = ⌊(n : ℝ) * (1 - ε)⌋₊ := massartJ_eq_natFloor hε1
  constructor
  · intro hle
    have hex : ∃ k : Fin n, ¬ hittingEvent f ε k :=
      (levelCrossingTime_le_one_iff_exists_not_hittingEvent hf hn hε hbound).mp hle
    let S : Finset (Fin n) := Finset.univ.filter (fun k => ¬ hittingEvent f ε k)
    have hSne : S.Nonempty := by
      obtain ⟨k, hk⟩ := hex
      exact ⟨k, by simp [S, hk]⟩
    set m0 : Fin n := S.min' hSne with hm0def
    have hm0mem : m0 ∈ S := S.min'_mem hSne
    have hm0fail : ¬ hittingEvent f ε m0 := by
      have hmem := hm0mem
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem
    have hm0min : ∀ k : Fin n, (k : ℕ) < (m0 : ℕ) → hittingEvent f ε k := by
      intro k hklt
      by_contra hfail
      have hkS : k ∈ S := by simp [S, hfail]
      have hle := S.min'_le k hkS
      rw [← hm0def] at hle
      have hle' : (m0 : ℕ) ≤ (k : ℕ) := hle
      omega
    have hbound_m0 : ε + ((m0 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      have hle : ((m0 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
        have hlt := m0.isLt
        have hle' : (m0 : ℕ) ≤ n - 1 := by omega
        calc ((m0 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hle'
          _ = (n : ℝ) - 1 := by
            have h1n : (1:ℕ) ≤ n := hn
            push_cast [Nat.cast_sub h1n]
            ring
      have hn0 : (0:ℝ) ≤ (n:ℝ) := by positivity
      have hdiv : ((m0 : ℕ):ℝ) / (n:ℝ) ≤ ((n:ℝ)-1)/(n:ℝ) := by
        apply div_le_div_of_nonneg_right hle hn0
      linarith [hbound, hdiv]
    have heq := levelCrossingTime_eq_of_hittingEvent hf hn ε hε (m0 : ℕ) m0.isLt
      hbound_m0 hm0min (by simpa using hm0fail)
    refine ⟨(m0 : ℕ), ?_, heq⟩
    have hm0le : ((m0 : ℕ) : ℝ) ≤ (n : ℝ) * (1 - ε) := by
      have : ((m0 : ℕ) : ℝ) / (n : ℝ) ≤ 1 - ε := by linarith
      have hmul := mul_le_mul_of_nonneg_left this (le_of_lt hnR)
      field_simp [hnR.ne'] at hmul ⊢
      linarith
    have := Nat.le_floor hm0le
    rwa [hJeq]
  · rintro ⟨j, hj, heq⟩
    have hjle : (j : ℝ) ≤ (n : ℝ) * (1 - ε) := by
      have := Nat.floor_le (show 0 ≤ (n : ℝ) * (1 - ε) by
        have h1 : 0 ≤ (1 - ε) := by linarith
        positivity)
      rw [← hJeq] at this
      exact (Nat.cast_le.mpr hj).trans this
    have hjn : (j : ℝ) / (n : ℝ) ≤ 1 - ε := by
      have hdiv := div_le_div_of_nonneg_right hjle (le_of_lt hnR)
      field_simp [hnR.ne'] at hdiv ⊢
      linarith
    rw [heq]
    linarith

theorem levelCrossingTime_eq_iff_hittingEvent_of_le {n : ℕ} {f : Fin n → ℝ} {ε : ℝ}
    (hf : Function.Injective f) (hn : 0 < n) (hε : 0 < ε)
    (hbound : ε + ((n : ℝ) - 1) / (n : ℝ) ≤ 1)
    (j : Fin n) (hhi : ε + (j : ℝ) / (n : ℝ) ≤ 1) :
    levelCrossingTime f ε = ε + (j : ℝ) / (n : ℝ) ↔
      (∀ k : Fin n, (k : ℕ) < (j : ℕ) → hittingEvent f ε k) ∧ ¬ hittingEvent f ε j := by
  classical
  by_cases hex : ∃ k : Fin n, ¬ hittingEvent f ε k
  · exact levelCrossingTime_eq_iff hf hn ε hε (j : ℕ) j.isLt hhi hbound hex
  · push Not at hex
    have hno : levelCrossingTime f ε ≠ ε + (j : ℝ) / (n : ℝ) := by
      intro heq
      have hle : levelCrossingTime f ε ≤ 1 := by rw [heq]; exact hhi
      obtain ⟨k, hk⟩ :=
        (levelCrossingTime_le_one_iff_exists_not_hittingEvent hf hn hε hbound).mp hle
      exact hk (hex k)
    have hrhs : ¬ ((∀ k : Fin n, (k : ℕ) < (j : ℕ) → hittingEvent f ε k)
        ∧ ¬ hittingEvent f ε j) := by
      rintro ⟨_, hfail⟩
      exact hfail (hex j)
    exact ⟨fun h => (hno h).elim, fun h => (hrhs h).elim⟩

theorem measurableSet_hittingEvent {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ i, Measurable (X i)) (k : Fin n) (ε : ℝ) :
    MeasurableSet {ω | hittingEvent (fun i => X i ω) ε k} := by
  unfold hittingEvent
  exact measurableSet_le
    ((measurable_pi_apply k).comp (measurable_orderStat_of_iIndepFun hX_meas))
    measurable_const

/-- **Level-crossing decomposition (the "sum over j" step).** For iid `X_1, …, X_n ~ Uniform(0,1)`
with `0 < ε` and `ε + (n-1)/n ≤ 1`:

    P(D_n^- > ε) = Σ_{j=0}^{J} Pr(τₙ = ε + j/n)

where `J = ⌊n(1-ε)⌋`. The union is disjoint since `levelCrossingTime` is single-valued. -/
theorem oneSidedKS_eq_sum_levelCrossing
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (hX_indep : iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, μ.map (X i) = uniformOnUnitInterval)
    (ε : ℝ) (hε : 0 < ε)
    (hbound : ε + ((n : ℝ) - 1) / (n : ℝ) ≤ 1) :
    μ.real {ω | oneSidedKS (fun i => X i ω) > ε} =
    ∑ j ∈ Finset.range (massartJ n ε + 1),
      μ.real {ω | levelCrossingTime (fun i => X i ω) ε = ε + (j : ℝ) / n} := by
  classical
  let J : ℕ := massartJ n ε
  have hε1 : ε ≤ 1 := by
    have hnum : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
    have hden : 0 ≤ (n : ℝ) := by positivity
    have hnonneg : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg hnum hden
    linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hJlt : J < n := by
    dsimp [J]
    rw [massartJ_eq_natFloor hε1]
    apply (Nat.floor_lt (show 0 ≤ (n : ℝ) * (1 - ε) by
      have h1 : 0 ≤ (1 - ε) := by linarith
      positivity)).mpr
    nlinarith [hε, hnR]
  let jFin : Fin (J + 1) → Fin n := fun j => ⟨j, by have := j.isLt; omega⟩
  have hhi : ∀ j : Fin (J + 1), ε + (j : ℝ) / (n : ℝ) ≤ 1 := by
    intro j
    have hjJ : (j : ℕ) ≤ J := Nat.le_of_lt_succ j.isLt
    have hjle : (j : ℝ) ≤ (n : ℝ) * (1 - ε) := by
      have hJeq : (J : ℝ) ≤ (n : ℝ) * (1 - ε) := by
        dsimp [J]
        rw [massartJ_eq_natFloor hε1]
        exact Nat.floor_le (show 0 ≤ (n : ℝ) * (1 - ε) by
          have h1 : 0 ≤ (1 - ε) := by linarith
          positivity)
      exact (Nat.cast_le.mpr hjJ).trans hJeq
    have hdiv : (j : ℝ) / (n : ℝ) ≤ 1 - ε := by
      have hmul := div_le_div_of_nonneg_right hjle (le_of_lt hnR)
      field_simp [hnR.ne'] at hmul ⊢
      linarith
    linarith
  let A : Fin (J + 1) → Set Ω := fun j =>
    {ω | (∀ k : Fin n, (k : ℕ) < (j : ℕ) → hittingEvent (fun i => X i ω) ε k)
        ∧ ¬ hittingEvent (fun i => X i ω) ε (jFin j)}
  let B : Fin (J + 1) → Set Ω := fun j =>
    {ω | levelCrossingTime (fun i => X i ω) ε = ε + (j : ℝ) / (n : ℝ)}
  have hA_meas : ∀ j, MeasurableSet (A j) := by
    intro j
    have h1 : MeasurableSet {ω | ∀ k : Fin n, (k : ℕ) < (j : ℕ) →
        hittingEvent (fun i => X i ω) ε k} := by
      have h : MeasurableSet (⋂ k : Fin n,
            {ω | (k : ℕ) < (j : ℕ) → hittingEvent (fun i => X i ω) ε k}) := by
        apply MeasurableSet.iInter
        intro k
        by_cases hk : (k : ℕ) < (j : ℕ)
        · convert measurableSet_hittingEvent hX_meas k ε using 1
          ext ω; simp [hk]
        · simp [hk]
      convert h using 1
      ext ω; simp
    have h2 : MeasurableSet {ω | ¬ hittingEvent (fun i => X i ω) ε (jFin j)} :=
      (measurableSet_hittingEvent hX_meas (jFin j) ε).compl
    convert h1.inter h2 using 1
    ext ω; simp [A]
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin (J + 1))) : Set (Fin (J + 1))) A := by
    intro j _ k _ hjk
    apply Set.disjoint_left.mpr
    intro ω hj hk
    by_cases hlt : (j : ℕ) < (k : ℕ)
    · have hkj : hittingEvent (fun i => X i ω) ε (jFin j) := hk.1 (jFin j) (by simpa [jFin] using hlt)
      exact hj.2 hkj
    · have hlt' : (k : ℕ) < (j : ℕ) := by omega
      have hjk' : hittingEvent (fun i => X i ω) ε (jFin k) := hj.1 (jFin k) (by simpa [jFin] using hlt')
      exact hk.2 hjk'
  have hae_inj : ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω) :=
    ae_injective_of_atomless hX_indep hX_meas hX_law (ν := uniformOnUnitInterval)
  have hae_mem : ∀ᵐ ω ∂μ, ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
    ae_forall_mem_Icc_of_uniform μ n X hX_meas hX_law
  have hAB : ∀ j, A j =ᵐ[μ] B j := by
    intro j
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hae_inj, hae_mem] with ω hfω hmemω
    exact (levelCrossingTime_eq_iff_hittingEvent_of_le hfω hn hε hbound (jFin j) (hhi j)).symm
  have hUnion : {ω | oneSidedKS (fun i => X i ω) > ε} =ᵐ[μ] ⋃ j : Fin (J + 1), A j := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hae_inj, hae_mem] with ω hfω hmemω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hD
      have hle : levelCrossingTime (fun i => X i ω) ε ≤ 1 :=
        (oneSidedKS_gt_iff_levelCrossing hε hfω hn hmemω hbound).mp hD
      obtain ⟨j, hjJ, hjτ⟩ :=
        (levelCrossingTime_le_one_iff_exists_j hfω hn hε hbound).mp hle
      let j' : Fin (J + 1) := ⟨j, Nat.lt_succ_of_le hjJ⟩
      have hj' : (j' : ℕ) = j := rfl
      have hhi' : ε + (j' : ℝ) / (n : ℝ) ≤ 1 := hhi j'
      refine ⟨j', ?_⟩
      have hiff := levelCrossingTime_eq_iff_hittingEvent_of_le hfω hn hε hbound (jFin j') hhi'
      exact hiff.mp (by simpa [j', hj'] using hjτ)
    · rintro ⟨j, hjA⟩
      have hiff := levelCrossingTime_eq_iff_hittingEvent_of_le hfω hn hε hbound (jFin j) (hhi j)
      have hτ : levelCrossingTime (fun i => X i ω) ε = ε + (j : ℝ) / (n : ℝ) :=
        hiff.mpr hjA
      have hle : levelCrossingTime (fun i => X i ω) ε ≤ 1 := by
        rw [hτ]; exact hhi j
      exact (oneSidedKS_gt_iff_levelCrossing hε hfω hn hmemω hbound).mpr hle
  calc
    μ.real {ω | oneSidedKS (fun i => X i ω) > ε}
        = μ.real (⋃ j : Fin (J + 1), A j) := measureReal_congr hUnion
    _ = ∑ j : Fin (J + 1), μ.real (A j) := by
          rw [show (⋃ j : Fin (J + 1), A j)
              = ⋃ j ∈ (Finset.univ : Finset (Fin (J + 1))), A j by simp]
          rw [measureReal_biUnion_finset hdisj (fun j _ => hA_meas j)
            (fun j _ => measure_ne_top μ (A j))]
    _ = ∑ j : Fin (J + 1), μ.real (B j) := by
          apply Finset.sum_congr rfl
          intro j _
          exact measureReal_congr (hAB j)
    _ = ∑ j ∈ Finset.range (J + 1),
          (if h : j < J + 1 then μ.real (B ⟨j, h⟩) else 0) := by
          rw [Finset.sum_fin_eq_sum_range]
    _ = ∑ j ∈ Finset.range (massartJ n ε + 1),
          μ.real {ω | levelCrossingTime (fun i => X i ω) ε = ε + (j : ℝ) / n} := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [dif_pos (Finset.mem_range.mp hj)]

/-! ## The full all-ε theorem: the forward-martingale route

The `hbound`-free statement below is proved by the Reeve/Le Boudec forward-martingale
argument (see `SteinGate.MassartMartingale.MassartDKW`).  It supersedes the Dudley
level-crossing chain for this theorem: the two named hypotheses `DudleyTheorem117` and
`MassartEq1112` are retained in `massart_theorem1` only for signature compatibility and are
no longer consumed. -/

/-- The one-sided KS statistic never exceeds `1`: on `t ∈ [0,1]` one has
`t - F_n(t) ≤ t ≤ 1`, and the image is nonempty. -/
lemma oneSidedKS_le_one (f : Fin n → ℝ) : oneSidedKS f ≤ 1 := by
  refine csSup_le ⟨0 - empiricalCdf f 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have hcdf0 : 0 ≤ empiricalCdf f t := by
    unfold empiricalCdf
    positivity
  linarith [ht.2]

/-- **Massart 1990, Theorem 1 (sharp sup-norm DKW constant), all `ε > 0`.** For an iid
sample `X_1, …, X_n ~ Uniform(0,1)` and every `ε > 0`:

    P(∃ x ∈ [0,1], ε ≤ F_n(x) − F(x)) ≤ exp(−2nε²).

The proof is the forward-martingale argument of Reeve (2024) and Le Boudec (2026).
For `ε ≥ 1` the event is empty (`oneSidedKS_le_one`); for `0 < ε < 1` the event is
transported to the product law, where `massart_counting_bound` gives the sharp constant. -/
theorem massart_theorem1_all_eps
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (hX_indep : iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, μ.map (X i) = uniformOnUnitInterval)
    (ε : ℝ) (hε : 0 < ε) :
    μ.real {ω | oneSidedKS (fun i => X i ω) > ε}
      ≤ Real.exp (-(n : ℝ) * ε ^ 2 * 2) := by
  rcases lt_or_ge ε 1 with hε1 | hε1
  · have hinj : ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω) :=
      ae_injective_of_atomless hX_indep hX_meas hX_law
    have hbox : ∀ᵐ ω ∂μ, ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
      ae_forall_mem_Icc_of_uniform μ n X hX_meas hX_law
    have hbridge : {ω | oneSidedKS (fun i => X i ω) > ε}
        =ᵐ[μ] (fun ω i => X i ω) ⁻¹'
          {U : Fin n → ℝ | ∃ k ≤ massartK n ε, n - k ≤
            (Finset.univ.filter (fun i => massartU n ε k < U i)).card} := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [hinj, hbox] with ω hω hb
      simpa using (oneSidedKS_gt_iff_exists_not_hittingEvent hε hω hn hb).trans
        (counting_event_eq hn hε hε1 hω hb)
    rw [measureReal_congr hbridge]
    have hprodlaw : μ.map (fun ω i => X i ω)
        = Measure.pi (fun _ : Fin n => uniformOnUnitInterval) := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX_meas i).aemeasurable)).mp hX_indep]
      congr 1; funext i; exact hX_law i
    have hmeasf : Measurable (fun ω i => X i ω) := Measurable.of_eval hX_meas
    rw [Measure.real,
      Measure.map_apply hmeasf (measurableSet_countingEvent n ε (massartK n ε)) |>.symm,
      hprodlaw]
    have h := massart_counting_bound hn hε hε1
    rw [Measure.real] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    ring
  · have hempty : {ω | oneSidedKS (fun i => X i ω) > ε} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (oneSidedKS_le_one (fun i => X i ω)).trans hε1
    rw [hempty, Measure.real, measure_empty, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le


/-- **Massart 1990, Theorem 1 (the sharp sup-norm DKW constant).** For an iid sample
`X_1, …, X_n ~ Uniform(0,1)` with `n ≥ 2` and `0 < ε` with `ε + (n-1)/n ≤ 1`:

    P(∃ x ∈ [0,1], ε ≤ F_n(x) − F(x)) ≤ exp(−2nε²).

Given `DudleyTheorem117` (Stirling's formula, cited) and `MassartEq1112` (the Csáki-density
integral identity, cited). -/
theorem massart_theorem1
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 2 ≤ n) (X : Fin n → Ω → ℝ)
    (hX_indep : iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, μ.map (X i) = uniformOnUnitInterval)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hbound : ε + ((n : ℝ) - 1) / (n : ℝ) ≤ 1)
    (stirling17 : DudleyTheorem117)
    (massartEq : ∀ l, MassartEq1112 l) :
    μ.real {ω | oneSidedKS (fun i => X i ω) > ε}
      ≤ Real.exp (-(n : ℝ) * ε ^ 2 * 2) :=
  massart_theorem1_all_eps μ n (by omega) X hX_indep hX_meas hX_law ε hε

end SteinGate
