/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The general-`ℓ` cell-count tail, with the factorial denominator

`CvMResidualCount.lean` proves the `ℓ = 3` cell-count tail, which suffices when the
residual level is very fine (`m ≳ n²`). The assembly analysis (design doc
`2026-07-21-obligation11-steps23-fixed-net-design.md`, as corrected by the post-part-2
scratch pass recorded in `OPEN_OBLIGATOINS.md`/ledger) shows the residual level must
instead sit at a *moderate* scale (`m(n) ~ n/log n`, the deepest level the middle-link
empirical-variance control can reach) — where the per-cell mean count is `~ log n`, so
the count threshold must grow like `ℓ(n) ~ C·log n` and the crude `(n/m)^ℓ` bound
diverges: the `1/ℓ!` factor (giving `≈ (e·n/(m·ℓ))^ℓ`) is then load-bearing, not a
convenience. This file supplies exactly that:

- `cellCount_ge_tail` — `P(ℓ ≤ cellCount) ≤ d·(m+1)·n^ℓ/(ℓ!·m^ℓ)` for any `ℓ ≥ 1`;
- `cvmResidual_uniform_tail_general` — on its complement, the jump from **every** `q`
  simultaneously to its level-`m` rounding is `≤ d·(ℓ−1)/√n + √n·(d/m)`.

The proofs are the `ℓ = 3` proofs of `CvMResidualCount.lean` with the count made
parametric and the factorial kept.
-/
import Mathlib
import SteinGate.CvM.CvMResidualCount

namespace SteinGate

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Classical

/-- **The general-`ℓ` binomial cell-count tail**:
`P(ℓ ≤ cellCount) ≤ d·(m+1)·n^ℓ/(ℓ!·m^ℓ)`. -/
theorem cellCount_ge_tail {d n m : ℕ} (hm : 0 < m) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (cvmSampleMeasure d n) {ω | ℓ ≤ cellCount d n m ω}
      ≤ ENNReal.ofReal (d * (m + 1) * n ^ ℓ / (Nat.factorial ℓ * m ^ ℓ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hfac : (0 : ℝ) < (Nat.factorial ℓ : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
  classical
  have hbot : (⊥ : ℕ) < ℓ := lt_of_lt_of_le (by norm_num) hℓ
  -- Reduce to a union over cells.
  have hdecomp : {ω : Fin n → (Fin d → ℝ) | ℓ ≤ cellCount d n m ω}
      ⊆ ⋃ p ∈ (Finset.univ : Finset (Fin d × Fin (m + 1))),
        {ω : Fin n → (Fin d → ℝ) | ℓ ≤ (Finset.univ.filter
          (fun i : Fin n => ω i p.1 ∈ Set.Icc (((p.2 : ℕ) : ℝ) / m)
            ((((p.2 : ℕ) : ℝ) + 1) / m))).card} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, cellCount] at hω
    rw [Finset.le_sup_iff hbot] at hω
    obtain ⟨p, hp, hcard⟩ := hω
    simp only [Set.mem_iUnion]
    exact ⟨p, hp, hcard⟩
  -- Per-cell bound.
  have hcell : ∀ p : Fin d × Fin (m + 1),
      (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | ℓ ≤ (Finset.univ.filter
          (fun i : Fin n => ω i p.1 ∈ Set.Icc (((p.2 : ℕ) : ℝ) / m)
            ((((p.2 : ℕ) : ℝ) + 1) / m))).card}
        ≤ ENNReal.ofReal ((n : ℝ) ^ ℓ / (Nat.factorial ℓ : ℝ) * (1 / m) ^ ℓ) := by
    intro ⟨k, g⟩
    set C : Set ℝ := Set.Icc (((g : ℕ) : ℝ) / m) ((((g : ℕ) : ℝ) + 1) / m) with hC
    set B : Set (Fin d → ℝ) := (fun x : Fin d → ℝ => x k) ⁻¹' C with hB
    have hCmeas : MeasurableSet C := measurableSet_Icc
    have hBmeas : MeasurableSet B := (measurable_pi_apply k) hCmeas
    -- The one-sample cell probability is at most `1/m`.
    have hBprob : (cvmP d) B ≤ ENNReal.ofReal (1 / m) := by
      have hpres := measurePreserving_eval_cvmP d k
      rw [hB, hpres.measure_preimage hCmeas.nullMeasurableSet]
      calc ((volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) C
          ≤ volume C := Measure.restrict_le_self C
        _ = ENNReal.ofReal ((((g : ℕ) : ℝ) + 1) / m - ((g : ℕ) : ℝ) / m) := by
            rw [hC, Real.volume_Icc]
        _ = ENNReal.ofReal (1 / m) := by
            congr 1
            field_simp
            ring
    -- Union bound over `ℓ`-subsets of samples.
    have hsubU : {ω : Fin n → (Fin d → ℝ) | ℓ ≤ (Finset.univ.filter
          (fun i : Fin n => ω i k ∈ C)).card}
        ⊆ ⋃ S ∈ Finset.powersetCard ℓ (Finset.univ : Finset (Fin n)),
          {ω : Fin n → (Fin d → ℝ) | ∀ i ∈ S, ω i ∈ B} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hω
      simp only [Set.mem_iUnion]
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
      intro i hi
      have := hSsub hi
      simp only [Finset.mem_filter] at this
      exact this.2
    -- Each `ℓ`-subset cylinder has probability at most `(1/m)^ℓ`.
    have hcyl : ∀ S ∈ Finset.powersetCard ℓ (Finset.univ : Finset (Fin n)),
        (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | ∀ i ∈ S, ω i ∈ B}
          ≤ ENNReal.ofReal ((1 / m) ^ ℓ) := by
      intro S hS
      have hScard : S.card = ℓ := (Finset.mem_powersetCard.mp hS).2
      have hseteq : {ω : Fin n → (Fin d → ℝ) | ∀ i ∈ S, ω i ∈ B}
          = Set.pi Set.univ (fun i : Fin n => if i ∈ S then B else Set.univ) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
        constructor
        · intro h i
          by_cases hi : i ∈ S
          · rw [ite_eq_left hi]; exact h i hi
          · rw [ite_eq_right hi]; exact Set.mem_univ _
        · intro h i hi
          have := h i
          rwa [ite_eq_left hi] at this
      rw [hseteq, cvmSampleMeasure, Measure.pi_pi]
      have hprodeq : (fun i : Fin n => (cvmP d) (if i ∈ S then B else Set.univ))
          = fun i : Fin n => if i ∈ S then (cvmP d) B else 1 := by
        funext i
        by_cases hi : i ∈ S
        · rw [ite_eq_left hi, ite_eq_left hi]
        · rw [ite_eq_right hi, ite_eq_right hi, measure_univ]
      rw [hprodeq, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hScard]
      calc (cvmP d) B ^ ℓ ≤ ENNReal.ofReal (1 / m) ^ ℓ := pow_le_pow_left' hBprob ℓ
        _ = ENNReal.ofReal ((1 / m) ^ ℓ) := by
            rw [ENNReal.ofReal_pow (by positivity)]
    calc (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | ℓ ≤ (Finset.univ.filter
          (fun i : Fin n => ω i k ∈ C)).card}
        ≤ (cvmSampleMeasure d n) (⋃ S ∈ Finset.powersetCard ℓ (Finset.univ : Finset (Fin n)),
            {ω : Fin n → (Fin d → ℝ) | ∀ i ∈ S, ω i ∈ B}) := measure_mono hsubU
      _ ≤ ∑ S ∈ Finset.powersetCard ℓ (Finset.univ : Finset (Fin n)),
            (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | ∀ i ∈ S, ω i ∈ B} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _S ∈ Finset.powersetCard ℓ (Finset.univ : Finset (Fin n)),
            ENNReal.ofReal ((1 / m) ^ ℓ) := Finset.sum_le_sum hcyl
      _ = ((n.choose ℓ : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((1 / m) ^ ℓ) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ ℓ / (Nat.factorial ℓ : ℝ) * (1 / m) ^ ℓ) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact Nat.choose_le_pow_div ℓ n
  -- Sum over cells.
  calc (cvmSampleMeasure d n) {ω | ℓ ≤ cellCount d n m ω}
      ≤ (cvmSampleMeasure d n) (⋃ p ∈ (Finset.univ : Finset (Fin d × Fin (m + 1))),
          {ω : Fin n → (Fin d → ℝ) | ℓ ≤ (Finset.univ.filter
            (fun i : Fin n => ω i p.1 ∈ Set.Icc (((p.2 : ℕ) : ℝ) / m)
              ((((p.2 : ℕ) : ℝ) + 1) / m))).card}) := measure_mono hdecomp
    _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin d × Fin (m + 1))),
          (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | ℓ ≤ (Finset.univ.filter
            (fun i : Fin n => ω i p.1 ∈ Set.Icc (((p.2 : ℕ) : ℝ) / m)
              ((((p.2 : ℕ) : ℝ) + 1) / m))).card} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin d × Fin (m + 1))),
          ENNReal.ofReal ((n : ℝ) ^ ℓ / (Nat.factorial ℓ : ℝ) * (1 / m) ^ ℓ) :=
        Finset.sum_le_sum (fun p _ => hcell p)
    _ = ((d * (m + 1) : ℕ) : ℝ≥0∞)
          * ENNReal.ofReal ((n : ℝ) ^ ℓ / (Nat.factorial ℓ : ℝ) * (1 / m) ^ ℓ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
    _ = ENNReal.ofReal (d * (m + 1) * n ^ ℓ / (Nat.factorial ℓ * m ^ ℓ)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        field_simp
        rw [mul_assoc ((d : ℝ) * (n : ℝ) ^ ℓ), ← mul_pow, one_div_mul_cancel hm'.ne', one_pow,
          mul_one]

/-- **The general-`ℓ` uniform residual tail**: with probability at least
`1 − d·(m+1)·n^ℓ/(ℓ!·m^ℓ)`, the jump from **every** index `q` simultaneously to its
level-`m` rounding is at most `d·(ℓ−1)/√n + √n·(d/m)`. -/
theorem cvmResidual_uniform_tail_general {d m n : ℕ} (hm : 0 < m) (hn : 1 ≤ n)
    (l0 : CvMIndex d) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (cvmSampleMeasure d n) {ω | ∃ q : CvMIndex d,
        (d * ((ℓ - 1 : ℕ) : ℝ)) / Real.sqrt n + Real.sqrt n * (d / m)
          < |cvmProcessRel l0 n q ω - cvmProcessRel l0 n (fixedRound m q) ω|}
      ≤ ENNReal.ofReal (d * (m + 1) * n ^ ℓ / (Nat.factorial ℓ * m ^ ℓ)) := by
  refine le_trans (measure_mono ?_) (cellCount_ge_tail (n := n) hm hℓ)
  intro ω hω
  obtain ⟨q, hq⟩ := hω
  simp only [Set.mem_ofPred_eq]
  by_contra hcc
  push Not at hcc
  have hcc2 : cellCount d n m ω ≤ ℓ - 1 := by omega
  have hres := cvmProcessRel_fixedRound_residual_le hm hn l0 q ω
  have hccR : (d * cellCount d n m ω : ℝ) ≤ d * ((ℓ - 1 : ℕ) : ℝ) := by
    have hle : (cellCount d n m ω : ℝ) ≤ ((ℓ - 1 : ℕ) : ℝ) := by exact_mod_cast hcc2
    have hd0 : (0 : ℝ) ≤ d := by positivity
    nlinarith
  have hsq : (0 : ℝ) < Real.sqrt n :=
    Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have : |cvmProcessRel l0 n q ω - cvmProcessRel l0 n (fixedRound m q) ω|
      ≤ (d * ((ℓ - 1 : ℕ) : ℝ)) / Real.sqrt n + Real.sqrt n * (d / m) := by
    calc |cvmProcessRel l0 n q ω - cvmProcessRel l0 n (fixedRound m q) ω|
        ≤ (d * cellCount d n m ω) / Real.sqrt n + Real.sqrt n * (d / m) := hres
      _ ≤ (d * ((ℓ - 1 : ℕ) : ℝ)) / Real.sqrt n + Real.sqrt n * (d / m) :=
          add_le_add_left (div_le_div_of_nonneg_right hccR hsq.le) _
  linarith

end SteinGate
