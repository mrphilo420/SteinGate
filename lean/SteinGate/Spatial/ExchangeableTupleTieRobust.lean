/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Generic tie-robust Monte Carlo p-value bound for exchangeable finite tuples

Plan-id: SB-SAC-HYBRID-1 (hybrid block-spatial randomization plan, Phase I)

**Purpose.** Extract the deterministic-rank + swap-invariance argument that powers
`finiteCube_randomization_valid` (`ThreeDShiftAtomless.lean`) into a generic,
group-free statement about an arbitrary finite tuple of real-valued statistics
`T : Fin m → Ω → ℝ`. This file mentions no blocks, no spatial shifts, and no
CvM statistic: it is pure combinatorics (`card_tupleUpperRank_le_K_bound`) plus
measure theory (`tuplePValue_size_control_of_swap_invariant`). Every later
finite-group Monte Carlo calibration theorem in the hybrid block-spatial
randomization development (toroidal bootstrap, block permutation, cyclic
calibration, hybrid wreath-product action) should terminate at this theorem.

The key structural difference from `card_rankOfOrbit_le_K_bound` is that no
group structure on the index type is required: swap invariance with coordinate
`0` (`Equiv.swap 0 i`) is a strictly weaker hypothesis than translation
invariance under a group action, and it is exactly what independent uniform
Monte Carlo draws `H_1, …, H_B` (adjoined to the observed statistic as
coordinate `0`) actually produce.

## Roadmap
* `tupleUpperRankFn` — deterministic rank of `t 0` in `t : Fin m → ℝ` (upper rank, ties counted for)
* `card_tupleUpperRankFn_le_K_bound` — deterministic conservative rank bound (≤ K), group-free
* `tupleUpperRank`, `tuplePValue` — random versions and the p-value
* `tuplePValue_size_control_of_swap_invariant` — the headline theorem: `P(p ≤ a) ≤ a` for swap-invariant tuples, no no-ties hypothesis
-/
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SteinGate

variable {m : ℕ}

/-! ### Deterministic rank on a fixed tuple -/

/-- The upper rank of index `i` in the tuple `t : Fin m → ℝ`: the number of
coordinates `j` with `t j ≥ t i`. Ties are counted in favour of `i`, matching
the raw exceedance-count Monte Carlo p-value. -/
noncomputable def tupleUpperRankFn (t : Fin m → ℝ) (i : Fin m) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter (fun j => t j ≥ t i)).card

/-- **Deterministic conservative rank bound**, group-free.
For any tuple `t : Fin m → ℝ` and `K : ℕ`, at most `K` indices have rank `≤ K`.

Proof: identical to `card_rankOfOrbit_le_K_bound` in `ThreeDShiftAtomless.lean` —
the group structure on the index type was never used there either. Let
`S = {i | rank(i) ≤ K}`. If nonempty, pick `i*` minimizing `t` on `S`; every
`j ∈ S` then satisfies `t j ≥ t i*`, so `S` embeds into the rank-`i*` filter
set, whose cardinality is `rank(i*) ≤ K`. -/
theorem card_tupleUpperRankFn_le_K_bound (t : Fin m → ℝ) (K : ℕ) :
    ((Finset.univ : Finset (Fin m)).filter (fun i => tupleUpperRankFn t i ≤ K)).card ≤ K := by
  set S := (Finset.univ : Finset (Fin m)).filter (fun i => tupleUpperRankFn t i ≤ K) with hS
  by_cases hS_nonempty : S.Nonempty
  · obtain ⟨i_star, hi_star, hi_star_min⟩ := Finset.exists_min_image S t hS_nonempty
    have hi_star_rank_le : tupleUpperRankFn t i_star ≤ K :=
      (Finset.mem_filter.mp hi_star).2
    have h_sub : S ⊆ (Finset.univ : Finset (Fin m)).filter (fun j => t j ≥ t i_star) := by
      intro j hj
      have hjz : t i_star ≤ t j := hi_star_min j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjz⟩
    have h_card_le : S.card ≤
        ((Finset.univ : Finset (Fin m)).filter (fun j => t j ≥ t i_star)).card :=
      Finset.card_le_card h_sub
    calc
      S.card ≤ ((Finset.univ : Finset (Fin m)).filter (fun j => t j ≥ t i_star)).card :=
        h_card_le
      _ = tupleUpperRankFn t i_star := rfl
      _ ≤ K := hi_star_rank_le
  · have h_card_zero : S.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS_nonempty)
    omega

/-! ### Random tuple, upper rank, and the Monte Carlo p-value -/

variable {Ω : Type*} [MeasurableSpace Ω] [NeZero m]

/-- The random upper rank of coordinate `i` in `T : Fin m → Ω → ℝ` at `ω`. -/
noncomputable def tupleUpperRank (T : Fin m → Ω → ℝ) (i : Fin m) (ω : Ω) : ℕ :=
  tupleUpperRankFn (fun j => T j ω) i

/-- The raw exceedance-count Monte Carlo p-value for coordinate `i`. -/
noncomputable def tuplePValue (T : Fin m → Ω → ℝ) (i : Fin m) (ω : Ω) : ℝ :=
  (tupleUpperRank T i ω : ℝ) / (m : ℝ)

omit [MeasurableSpace Ω] [NeZero m] in
lemma tupleUpperRank_eq_rankFn (T : Fin m → Ω → ℝ) (i : Fin m) (ω : Ω) :
    tupleUpperRank T i ω = tupleUpperRankFn (fun j => T j ω) i := rfl

/-- Reindexing identity: the rank of coordinate `i` in `T` at `ω` equals the
rank at `0` of the tuple reindexed by `Equiv.swap 0 i`. Both `Equiv.swap 0 i`
sends `0 ↦ i` (so the pivot value matches) and is a bijection of `Fin m` (so
the filtered cardinality is preserved by reindexing the sum). -/
lemma tupleUpperRankFn_swap (t : Fin m → ℝ) (i : Fin m) :
    tupleUpperRankFn (fun j => t (Equiv.swap 0 i j)) 0 = tupleUpperRankFn t i := by
  unfold tupleUpperRankFn
  have hpivot : (fun j => t (Equiv.swap 0 i j)) 0 = t i := by
    show t (Equiv.swap 0 i 0) = t i
    rw [Equiv.swap_apply_left]
  simp only [hpivot]
  apply Finset.card_bij (fun j (_ : j ∈ (Finset.univ : Finset (Fin m)).filter
      (fun j => t (Equiv.swap 0 i j) ≥ t i)) => Equiv.swap 0 i j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro j1 hj1 j2 hj2 heq
    exact (Equiv.swap 0 i).injective heq
  · intro k hk
    refine ⟨(Equiv.swap 0 i).symm k, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rwa [Equiv.apply_symm_apply]
    · rw [Equiv.apply_symm_apply]

/-- **Tie-robust Monte Carlo p-value control for a swap-invariant tuple.**
If the tuple's law is invariant under reindexing by every transposition
`Equiv.swap 0 i`, the raw exceedance-count p-value for coordinate `0` is
conservative at every level `a ∈ [0,1]`, with no no-ties hypothesis. -/
theorem tuplePValue_size_control_of_swap_invariant
    {P : Measure Ω} [IsProbabilityMeasure P]
    (T : Fin m → Ω → ℝ)
    (hTmeas : ∀ i, Measurable (T i))
    (hSwap : ∀ i : Fin m,
      P.map (fun ω j => T j ω) = P.map (fun ω j => T (Equiv.swap 0 i j) ω))
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    P {ω | tuplePValue T 0 ω ≤ a} ≤ ENNReal.ofReal a := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmpos_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos

  -- Global measurability of the tuple map.
  have hTuple_meas : Measurable (fun ω j => T j ω) :=
    Measurable.of_eval (fun j => hTmeas j)

  -- Deterministic rank-at-0 function on tuples.
  let F : (Fin m → ℝ) → ℕ := fun t => tupleUpperRankFn t 0

  have hF_meas : Measurable (fun t : Fin m → ℝ => (F t : ℝ)) := by
    have h_eq : (fun t : Fin m → ℝ => (F t : ℝ)) =
        (fun t => (∑ j : Fin m, if t j ≥ t 0 then (1 : ℝ) else 0)) := by
      ext t; simp [F, tupleUpperRankFn]
    rw [h_eq]
    refine Finset.measurable_sum _ (fun j _ => ?_)
    exact Measurable.ite
      (measurableSet_le (measurable_pi_apply 0) (measurable_pi_apply j))
      measurable_const measurable_const

  have h_set_meas (K : ℕ) : MeasurableSet {t : Fin m → ℝ | (F t : ℝ) ≤ (K : ℝ)} :=
    measurableSet_le hF_meas measurable_const

  -- The rank at coordinate i equals F evaluated on the swapped tuple.
  have hR_eq (i : Fin m) (ω : Ω) :
      tupleUpperRank T i ω = F (fun j => T (Equiv.swap 0 i j) ω) := by
    show tupleUpperRankFn (fun j => T j ω) i = tupleUpperRankFn (fun j => T (Equiv.swap 0 i j) ω) 0
    exact (tupleUpperRankFn_swap (fun j => T j ω) i).symm

  have hR0_eq (ω : Ω) : tupleUpperRank T 0 ω = F (fun j => T j ω) := by
    have := hR_eq 0 ω
    simpa using this

  set K := Nat.floor ((m : ℝ) * a) with hK_def
  have hMval_nonneg : (0 : ℝ) ≤ (m : ℝ) * a := mul_nonneg hmpos_real.le ha0
  have hK_le_Mval : (K : ℝ) ≤ (m : ℝ) * a := Nat.floor_le hMval_nonneg
  have hMval_lt_Kp1 : (m : ℝ) * a < (K : ℝ) + 1 := by
    linarith [Nat.lt_floor_add_one ((m : ℝ) * a)]

  -- p ≤ a ↔ rank at 0 ≤ K
  have hpval_le_iff (ω : Ω) : tuplePValue T 0 ω ≤ a ↔ tupleUpperRank T 0 ω ≤ K := by
    unfold tuplePValue
    have hm_ne : (m : ℝ) ≠ 0 := hmpos_real.ne'
    constructor
    · intro hdiv
      have h_mul : (tupleUpperRank T 0 ω : ℝ) ≤ (m : ℝ) * a := by
        have hthis := (div_le_iff₀ hmpos_real).mp hdiv
        linarith [hthis, mul_comm a (m : ℝ)]
      by_contra! hgt
      have hgt_real : (K : ℝ) + 1 ≤ (tupleUpperRank T 0 ω : ℝ) := by
        have hk_real : (K : ℕ) + 1 ≤ tupleUpperRank T 0 ω := by omega
        exact_mod_cast hk_real
      nlinarith
    · intro hle
      have hR0_cast_le : (tupleUpperRank T 0 ω : ℝ) ≤ (K : ℝ) := by exact_mod_cast hle
      calc
        (tupleUpperRank T 0 ω : ℝ) / (m : ℝ) ≤ (K : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right hR0_cast_le hmpos_real.le
        _ ≤ ((m : ℝ) * a) / (m : ℝ) :=
          div_le_div_of_nonneg_right hK_le_Mval hmpos_real.le
        _ = a := by field_simp

  -- Equal probabilities of the rank-≤-K events, via swap invariance.
  have h_prob_eq (i : Fin m) : P {ω | tupleUpperRank T i ω ≤ K} = P {ω | tupleUpperRank T 0 ω ≤ K} := by
    have hswap_meas : Measurable (fun ω j => T (Equiv.swap 0 i j) ω) :=
      Measurable.of_eval (fun j => hTmeas (Equiv.swap 0 i j))
    calc
      P {ω | tupleUpperRank T i ω ≤ K}
          = P {ω | (F (fun j => T (Equiv.swap 0 i j) ω) : ℝ) ≤ (K : ℝ)} := by
            congr 1; ext ω
            simp only [Set.mem_ofPred_eq, hR_eq i ω]
            exact_mod_cast Iff.rfl
      _ = (P.map (fun ω j => T (Equiv.swap 0 i j) ω)) {t | (F t : ℝ) ≤ (K : ℝ)} := by
            rw [Measure.map_apply hswap_meas (h_set_meas K)]; rfl
      _ = (P.map (fun ω j => T j ω)) {t | (F t : ℝ) ≤ (K : ℝ)} := by
            rw [← hSwap i]
      _ = P {ω | (F (fun j => T j ω) : ℝ) ≤ (K : ℝ)} := by
            rw [Measure.map_apply hTuple_meas (h_set_meas K)]; rfl
      _ = P {ω | tupleUpperRank T 0 ω ≤ K} := by
            congr 1; ext ω
            simp only [Set.mem_ofPred_eq, hR0_eq ω]
            exact_mod_cast Iff.rfl

  -- Measurability of each rank event.
  have hR_meas (i : Fin m) : Measurable (fun ω => (tupleUpperRank T i ω : ℝ)) := by
    have h_sum_eq : (fun ω => (tupleUpperRank T i ω : ℝ)) =
        (fun ω => (∑ j : Fin m, if T j ω ≥ T i ω then (1 : ℝ) else 0)) := by
      ext ω; simp [tupleUpperRank, tupleUpperRankFn]
    rw [h_sum_eq]
    refine Finset.measurable_sum _ (fun j _ => ?_)
    exact Measurable.ite
      (measurableSet_le (hTmeas i) (hTmeas j))
      measurable_const measurable_const

  have hA_meas (i : Fin m) : MeasurableSet {ω | tupleUpperRank T i ω ≤ K} := by
    have h_eq : {ω | tupleUpperRank T i ω ≤ K} =
        (fun ω => (tupleUpperRank T i ω : ℝ)) ⁻¹' {x | x ≤ (K : ℝ)} := by
      ext ω; simp
    rw [h_eq]
    exact (hR_meas i) (measurableSet_le measurable_id measurable_const)

  -- Pointwise deterministic bound: Σ_i 1{rank_i(ω) ≤ K} ≤ K, as ENNReal.
  have h_ptwise_ennreal (ω : Ω) :
      (∑ i : Fin m, if tupleUpperRank T i ω ≤ K then (1 : ENNReal) else 0) ≤ (K : ENNReal) := by
    have h_card_bound := card_tupleUpperRankFn_le_K_bound (fun j => T j ω) K
    have h_sum_eq_card : (∑ i : Fin m, if tupleUpperRankFn (fun j => T j ω) i ≤ K
        then (1 : ENNReal) else 0) =
        (((Finset.univ : Finset (Fin m)).filter
          (fun i => tupleUpperRankFn (fun j => T j ω) i ≤ K)).card : ENNReal) := by
      simp
    have h_card_le : (((Finset.univ : Finset (Fin m)).filter
        (fun i => tupleUpperRankFn (fun j => T j ω) i ≤ K)).card : ENNReal) ≤ (K : ENNReal) := by
      exact_mod_cast h_card_bound
    calc
      (∑ i : Fin m, if tupleUpperRank T i ω ≤ K then (1 : ENNReal) else 0)
          = (∑ i : Fin m, if tupleUpperRankFn (fun j => T j ω) i ≤ K then (1 : ENNReal) else 0) := rfl
      _ = (((Finset.univ : Finset (Fin m)).filter
          (fun i => tupleUpperRankFn (fun j => T j ω) i ≤ K)).card : ENNReal) := h_sum_eq_card
      _ ≤ (K : ENNReal) := h_card_le

  have h_sum_lintegral : (∑ i : Fin m, P {ω | tupleUpperRank T i ω ≤ K}) =
      ∫⁻ ω, (∑ i : Fin m, if tupleUpperRank T i ω ≤ K then (1 : ENNReal) else 0) ∂P := by
    have hstep : ∀ i : Fin m, P {ω | tupleUpperRank T i ω ≤ K} =
        ∫⁻ ω, (if tupleUpperRank T i ω ≤ K then (1 : ENNReal) else 0) ∂P := by
      intro i
      rw [← lintegral_indicator_one (hA_meas i)]
      congr 1
      ext ω
      simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
    simp_rw [hstep]
    rw [lintegral_finsetSum]
    intro i _
    exact Measurable.ite (hA_meas i) measurable_const measurable_const

  have h_mul : (m : ENNReal) * P {ω | tupleUpperRank T 0 ω ≤ K} ≤ (K : ENNReal) := by
    calc
      (m : ENNReal) * P {ω | tupleUpperRank T 0 ω ≤ K}
          = (∑ _i : Fin m, P {ω | tupleUpperRank T 0 ω ≤ K}) := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (∑ i : Fin m, P {ω | tupleUpperRank T i ω ≤ K}) :=
        Finset.sum_congr rfl (fun i _ => (h_prob_eq i).symm)
      _ = ∫⁻ ω, (∑ i : Fin m, if tupleUpperRank T i ω ≤ K then (1 : ENNReal) else 0) ∂P :=
        h_sum_lintegral
      _ ≤ ∫⁻ _ω, (K : ENNReal) ∂P := lintegral_mono (fun ω => h_ptwise_ennreal ω)
      _ = (K : ENNReal) := by simp

  have hmpos_enn : (m : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
  have hmne_top : (m : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hK_le_ma : (K : ENNReal) ≤ (m : ENNReal) * ENNReal.ofReal a := by
    calc
      (K : ENNReal) = ENNReal.ofReal (K : ℝ) := by simp
      _ ≤ ENNReal.ofReal ((m : ℝ) * a) := ENNReal.ofReal_le_ofReal hK_le_Mval
      _ = ENNReal.ofReal (m : ℝ) * ENNReal.ofReal a := by rw [ENNReal.ofReal_mul (by positivity)]
      _ = (m : ENNReal) * ENNReal.ofReal a := by simp

  have h_cancel : P {ω | tupleUpperRank T 0 ω ≤ K} ≤ ENNReal.ofReal a := by
    have hchain : (m : ENNReal) * P {ω | tupleUpperRank T 0 ω ≤ K} ≤
        (m : ENNReal) * ENNReal.ofReal a := le_trans h_mul hK_le_ma
    rw [mul_comm (m : ENNReal) (P {ω | tupleUpperRank T 0 ω ≤ K}),
      mul_comm (m : ENNReal) (ENNReal.ofReal a)] at hchain
    exact (ENNReal.mul_le_mul_iff_left hmpos_enn hmne_top).mp hchain

  calc
    P {ω | tuplePValue T 0 ω ≤ a}
        = P {ω | tupleUpperRank T 0 ω ≤ K} := by
          congr 1; ext ω; exact hpval_le_iff ω
    _ ≤ ENNReal.ofReal a := h_cancel

end SteinGate
