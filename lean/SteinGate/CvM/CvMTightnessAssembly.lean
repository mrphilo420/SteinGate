/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The three-regime tightness assembly for the rational-pair oscillation sup

Step G2 of the Obligation #11 steps 2-3 design (design doc
`2026-07-21-obligation11-steps23-fixed-net-design.md`, §8): the master tail bound on
`cvmRatPairSup l0 δ` — the countable δ-pair oscillation sup that
`cvmOscillationModulus_eq_cvmRatPairSup` proves equal to the continuum modulus.

Structure (all index sets fixed and sample-independent):

- **pathwise** (`cvmPair_telescope_bound`, deterministic, per `ω`): for any two indices
  within `cvmDist < δ`, telescoping both down the nested fixed nets `H_{4^k}`
  (`fixedRound_fixedRound`) from the residual level `K` to the coarse level `k₀`,
  `|X(q) − X(q')|` is at most twice the residual + twice the per-level link maxima +
  one coarse δ'-close net-pair term;
- **link tails** (`cvmLink_tail_bernstein`): `CvMLinkTail.lean`'s atomic estimate with
  the Chebyshev variance-failure term upgraded to `CvMBernsteinTails.lean`'s
  exponential one;
- **master bound** (`cvmRatPairSup_tail_master`): the union-bound composition — the
  δ-pair sup exceeds its threshold budget only if the residual event, some per-level
  link event, or the coarse-pair event fires, each bounded by its exponential tail
  times its fixed net cardinality.

`CvMTightness.lean` (step H) instantiates the thresholds and takes the `δ → 0`,
`n → ∞` limits.
-/
import Mathlib
import SteinGate.CvM.CvMBernsteinTails
import SteinGate.CvM.CvMLinkTail
import SteinGate.CvM.CvMOscillationModulus

namespace SteinGate

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Classical

set_option maxHeartbeats 3200000

/-! ## The Bernstein-upgraded atomic link tail -/

/-- **The atomic per-link tail with the exponential variance-failure term**: the
`cvmLink_tail` estimate with `CvMEmpiricalVariance.lean`'s Chebyshev bad-event bound
replaced by `empVarSq_bernstein_tail`'s exponential one. -/
theorem cvmLink_tail_bernstein {d : ℕ} (a b : CvMIndex d) {n : ℕ} (hn : 1 ≤ n)
    {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ)
    (hdist : cvmDistSq a b ≤ ρ ^ 2)
    (hcheby : cvmDistSq a b ≤ (t / 2) ^ 2 / 2) :
    (cvmSampleMeasure d n) {ω | t < |cvmProcessRel b n a ω|}
      ≤ 4 * (ENNReal.ofReal (Real.exp (-(n : ℝ) * ρ ^ 2 / 32))
          + ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (64 * ρ ^ 2)))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hchebydist : ∀ j ∈ ({a} : Finset (CvMIndex d)), cvmDist j b ^ 2 ≤ (t / 2) ^ 2 / 2 := by
    intro j hj
    rw [Finset.mem_singleton] at hj
    rw [hj, show cvmDist a b = Real.sqrt (cvmDistSq a b) from rfl,
      Real.sq_sqrt (cvmDistSq_nonneg a b)]
    exact hcheby
  have hbridge := cvmProcessRel_finiteSup_le_radCvmProcessRel b hn
    ({a} : Finset (CvMIndex d)) t ht hchebydist
  have hset1 : {ω | ∃ j ∈ ({a} : Finset (CvMIndex d)), t < |cvmProcessRel b n j ω|}
      = {ω | t < |cvmProcessRel b n a ω|} := by
    ext ω; simp
  have hset2 : {r : (Fin n → (Fin d → ℝ)) × (Fin n → Bool) |
        ∃ j ∈ ({a} : Finset (CvMIndex d)), t / 4 < |radCvmProcessRel b j r.1 r.2|}
      = {r : (Fin n → (Fin d → ℝ)) × (Fin n → Bool) |
        t / 4 < |radCvmProcessRel b a r.1 r.2|} := by
    ext r; simp
  rw [hset1, hset2] at hbridge
  simp only [Finset.card_singleton, Nat.cast_one, mul_one] at hbridge
  have hSmeas : MeasurableSet {r : (Fin n → (Fin d → ℝ)) × (Fin n → Bool) |
      t / 4 < |radCvmProcessRel b a r.1 r.2|} :=
    measurableSet_lt measurable_const (radCvmProcessRel_meas b a).abs
  set A : Set (Fin n → (Fin d → ℝ)) := {ω | 2 * ρ ^ 2 < empVarSq a b n ω} with hA
  have hjoint : ((cvmSampleMeasure d n).prod (radSampleMeasure n))
        {r : (Fin n → (Fin d → ℝ)) × (Fin n → Bool) |
          t / 4 < |radCvmProcessRel b a r.1 r.2|}
      ≤ (cvmSampleMeasure d n) A
        + ENNReal.ofReal (2 * Real.exp (-(t / 4) ^ 2 / (2 * (2 * ρ ^ 2)))) := by
    apply prod_measure_le_add_of_measure_le_on _ hSmeas
    intro ω hω
    have hle : empVarSq a b n ω ≤ 2 * ρ ^ 2 := by
      simp only [hA, Set.mem_ofPred_eq, not_lt] at hω
      exact hω
    exact radCvmProcessRel_abs_tail_of_varLe b a ω (by positivity) hle (by linarith : 0 < t / 4)
  have hbad : (cvmSampleMeasure d n) A
      ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * ρ ^ 2 / 32)) := by
    have hsubA : A ⊆ {ω | 2 * ρ ^ 2 ≤ empVarSq a b n ω} := by
      intro ω hω
      simp only [hA, Set.mem_ofPred_eq] at hω
      exact le_of_lt hω
    exact (measure_mono hsubA).trans (empVarSq_bernstein_tail a b hn hρ hdist)
  have hexp_eq : -(t / 4) ^ 2 / (2 * (2 * ρ ^ 2)) = -t ^ 2 / (64 * ρ ^ 2) := by
    field_simp
    ring
  rw [hexp_eq] at hjoint
  calc (cvmSampleMeasure d n) {ω | t < |cvmProcessRel b n a ω|}
      ≤ 4 * ((cvmSampleMeasure d n).prod (radSampleMeasure n))
          {r : (Fin n → (Fin d → ℝ)) × (Fin n → Bool) |
            t / 4 < |radCvmProcessRel b a r.1 r.2|} := hbridge
    _ ≤ 4 * ((cvmSampleMeasure d n) A
          + ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (64 * ρ ^ 2)))) :=
        mul_le_mul_right hjoint 4
    _ ≤ 4 * (ENNReal.ofReal (Real.exp (-(n : ℝ) * ρ ^ 2 / 32))
          + ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (64 * ρ ^ 2)))) :=
        mul_le_mul_right (add_le_add_left hbad _) 4

/-! ## The nested-net telescope -/

/-- Nesting across the power-of-4 levels: `π_{4^j} ∘ π_{4^k} = π_{4^j}` for `j ≤ k`. -/
theorem fixedRound_pow_nested {d : ℕ} {j k : ℕ} (hjk : j ≤ k) (q : CvMIndex d) :
    fixedRound (4 ^ j) (fixedRound (4 ^ k) q) = fixedRound (4 ^ j) q := by
  obtain ⟨s, rfl⟩ := Nat.le.dest hjk
  rw [pow_add]
  exact fixedRound_fixedRound (pow_pos (by norm_num : (0:ℕ) < 4) j)
    (pow_pos (by norm_num : (0:ℕ) < 4) s) q

/-- **The telescope bound**: if at every level `k ∈ [k₀, K)` every level-`(k+1)` net
point is within `tk k` of its level-`k` rounding (in process value), then the process
gap from the level-`K` rounding down to the level-`k₀` rounding of any index is at most
`∑_{k ∈ [k₀, K)} tk k`. -/
theorem cvmPair_telescope_bound {d n : ℕ} (l0 : CvMIndex d) (ω : Fin n → (Fin d → ℝ))
    (tk : ℕ → ℝ) {k₀ K : ℕ} (hkK : k₀ ≤ K)
    (hgood : ∀ k ∈ Finset.Ico k₀ K, ∀ a ∈ fixedNet d (4 ^ (k + 1)),
      |cvmProcessRel l0 n a ω - cvmProcessRel l0 n (fixedRound (4 ^ k) a) ω| ≤ tk k)
    (q : CvMIndex d) :
    |cvmProcessRel l0 n (fixedRound (4 ^ K) q) ω
        - cvmProcessRel l0 n (fixedRound (4 ^ k₀) q) ω|
      ≤ ∑ k ∈ Finset.Ico k₀ K, tk k := by
  induction K, hkK using Nat.le_induction with
  | base =>
    simp
  | succ K hkK ih =>
    have hgood' : ∀ k ∈ Finset.Ico k₀ K, ∀ a ∈ fixedNet d (4 ^ (k + 1)),
        |cvmProcessRel l0 n a ω - cvmProcessRel l0 n (fixedRound (4 ^ k) a) ω| ≤ tk k := by
      intro k hk a ha
      apply hgood k _ a ha
      rw [Finset.mem_Ico] at hk ⊢
      omega
    have hIH := ih hgood'
    have hmem : fixedRound (4 ^ (K + 1)) q ∈ fixedNet d (4 ^ (K + 1)) :=
      fixedRound_mem_fixedNet _ q
    have hKmem : K ∈ Finset.Ico k₀ (K + 1) := by
      rw [Finset.mem_Ico]; omega
    have hlink := hgood K hKmem (fixedRound (4 ^ (K + 1)) q) hmem
    have hnest : fixedRound (4 ^ K) (fixedRound (4 ^ (K + 1)) q) = fixedRound (4 ^ K) q :=
      fixedRound_pow_nested (Nat.le_succ K) q
    rw [hnest] at hlink
    have hsum : ∑ k ∈ Finset.Ico k₀ (K + 1), tk k
        = (∑ k ∈ Finset.Ico k₀ K, tk k) + tk K := by
      rw [Finset.sum_Ico_succ_top hkK]
    rw [hsum]
    calc |cvmProcessRel l0 n (fixedRound (4 ^ (K + 1)) q) ω
            - cvmProcessRel l0 n (fixedRound (4 ^ k₀) q) ω|
        ≤ |cvmProcessRel l0 n (fixedRound (4 ^ (K + 1)) q) ω
            - cvmProcessRel l0 n (fixedRound (4 ^ K) q) ω|
          + |cvmProcessRel l0 n (fixedRound (4 ^ K) q) ω
            - cvmProcessRel l0 n (fixedRound (4 ^ k₀) q) ω| := abs_sub_le _ _ _
      _ ≤ tk K + ∑ k ∈ Finset.Ico k₀ K, tk k := add_le_add hlink hIH
      _ = (∑ k ∈ Finset.Ico k₀ K, tk k) + tk K := by ring

/-! ## The master tail bound -/

/-- **The master tail bound for the rational-pair oscillation sup.** With all levels,
thresholds, and slack parameters free (their required inequalities carried as
hypotheses), the probability that `cvmRatPairSup l0 δ` exceeds the total budget
`2·tR + 2·∑ tk + tC` is at most the sum of the residual, per-level link, and
coarse-pair exponential tails, each times its fixed net cardinality. -/
theorem cvmRatPairSup_tail_master {d n : ℕ} (hd : 0 < d) (hn : 1 ≤ n) (l0 : CvMIndex d)
    {δ : ℝ} (hδ : 0 < δ) (k₀ K : ℕ) (hkK : k₀ ≤ K)
    (tR tC : ℝ) (tk : ℕ → ℝ) (htR : 0 ≤ tR) (htC : 0 < tC) (htk : ∀ k, 0 < tk k)
    (hchebyC : (δ + 2 * Real.sqrt ((d : ℝ) / 4 ^ k₀)) ^ 2 ≤ (tC / 2) ^ 2 / 2)
    (hchebyL : ∀ k ∈ Finset.Ico k₀ K, (d : ℝ) / 4 ^ k ≤ (tk k / 2) ^ 2 / 2)
    {ℓ : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hℓ : 3 * (n : ℝ) / (4 ^ K) + lam ≤ ℓ) (hℓ1 : 1 ≤ ℓ)
    (htRdef : (d * ((ℓ - 1 : ℕ) : ℝ)) / Real.sqrt n
        + Real.sqrt n * ((d : ℝ) / 4 ^ K) ≤ tR) :
    (cvmSampleMeasure d n)
        {ω | 2 * tR + 2 * (∑ k ∈ Finset.Ico k₀ K, tk k) + tC
          < cvmRatPairSup l0 δ hδ.le ω}
      ≤ ((d * (4 ^ K + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-lam))
        + (∑ k ∈ Finset.Ico k₀ K, ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ≥0∞)
            * (4 * (ENNReal.ofReal (Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32))
              + ENNReal.ofReal (2 * Real.exp (-(tk k) ^ 2 / (64 * ((d : ℝ) / 4 ^ k)))))))
        + ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ≥0∞) ^ 2
            * (4 * (ENNReal.ofReal
                (Real.exp (-(n : ℝ) * (δ + 2 * Real.sqrt ((d : ℝ) / 4 ^ k₀)) ^ 2 / 32))
              + ENNReal.ofReal (2 * Real.exp
                (-tC ^ 2 / (64 * (δ + 2 * Real.sqrt ((d : ℝ) / 4 ^ k₀)) ^ 2))))) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set δ' : ℝ := δ + 2 * Real.sqrt ((d : ℝ) / 4 ^ k₀) with hδ'def
  have hδ'pos : 0 < δ' := by
    have h0 : 0 ≤ Real.sqrt ((d : ℝ) / 4 ^ k₀) := Real.sqrt_nonneg _
    rw [hδ'def]; linarith
  set BadR : Set (Fin n → (Fin d → ℝ)) := {ω | ∃ q : CvMIndex d,
      (d * ((ℓ - 1 : ℕ) : ℝ)) / Real.sqrt n + Real.sqrt n * ((d : ℝ) / 4 ^ K)
        < |cvmProcessRel l0 n q ω - cvmProcessRel l0 n (fixedRound (4 ^ K) q) ω|}
    with hBadR
  set BadL : ℕ → Set (Fin n → (Fin d → ℝ)) := fun k => {ω | ∃ a ∈ fixedNet d (4 ^ (k + 1)),
      tk k < |cvmProcessRel l0 n a ω - cvmProcessRel l0 n (fixedRound (4 ^ k) a) ω|}
    with hBadL
  set BadC : Set (Fin n → (Fin d → ℝ)) := {ω | ∃ b ∈ fixedNet d (4 ^ k₀),
      ∃ b' ∈ fixedNet d (4 ^ k₀), cvmDist b b' ≤ δ' ∧
        tC < |cvmProcessRel l0 n b ω - cvmProcessRel l0 n b' ω|}
    with hBadC
  have hincl : {ω | 2 * tR + 2 * (∑ k ∈ Finset.Ico k₀ K, tk k) + tC
        < cvmRatPairSup l0 δ hδ.le ω}
      ⊆ BadR ∪ (⋃ k ∈ Finset.Ico k₀ K, BadL k) ∪ BadC := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hgood
    simp only [Set.mem_union, not_or] at hgood
    obtain ⟨⟨hgoodR, hgoodL⟩, hgoodC⟩ := hgood
    have hR : ∀ q : CvMIndex d,
        |cvmProcessRel l0 n q ω - cvmProcessRel l0 n (fixedRound (4 ^ K) q) ω| ≤ tR := by
      intro q
      rw [hBadR] at hgoodR
      simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hgoodR
      exact (hgoodR q).trans htRdef
    have hL : ∀ k ∈ Finset.Ico k₀ K, ∀ a ∈ fixedNet d (4 ^ (k + 1)),
        |cvmProcessRel l0 n a ω - cvmProcessRel l0 n (fixedRound (4 ^ k) a) ω| ≤ tk k := by
      intro k hk a ha
      have hnotmem : ω ∉ BadL k := by
        intro hmem
        exact absurd (Set.mem_biUnion hk hmem) hgoodL
      rw [hBadL] at hnotmem
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hnotmem
      exact hnotmem a ha
    have hC : ∀ b ∈ fixedNet d (4 ^ k₀), ∀ b' ∈ fixedNet d (4 ^ k₀),
        cvmDist b b' ≤ δ' →
        |cvmProcessRel l0 n b ω - cvmProcessRel l0 n b' ω| ≤ tC := by
      intro b hb b' hb' hdist
      rw [hBadC] at hgoodC
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hgoodC
      exact hgoodC b hb b' hb' hdist
    have hpair : ∀ q q' : CvMIndex d, cvmDist q q' < δ →
        |cvmProcessRel l0 n q ω - cvmProcessRel l0 n q' ω|
          ≤ 2 * tR + 2 * (∑ k ∈ Finset.Ico k₀ K, tk k) + tC := by
      intro q q' hqq'
      have h1 := hR q
      have h2 := hR q'
      have h3 := cvmPair_telescope_bound l0 ω tk hkK hL q
      have h4 := cvmPair_telescope_bound l0 ω tk hkK hL q'
      have hcoarse_dist : cvmDist (fixedRound (4 ^ k₀) q) (fixedRound (4 ^ k₀) q') ≤ δ' := by
        have hmesh1 := fixedRound_cvmDist_le (pow_pos (by norm_num : (0:ℕ) < 4) k₀) q
        have hmesh2 := fixedRound_cvmDist_le (pow_pos (by norm_num : (0:ℕ) < 4) k₀) q'
        have hcast : (((4 : ℕ) ^ k₀ : ℕ) : ℝ) = (4 : ℝ) ^ k₀ := by push_cast; ring
        rw [hcast] at hmesh1 hmesh2
        calc cvmDist (fixedRound (4 ^ k₀) q) (fixedRound (4 ^ k₀) q')
            ≤ cvmDist (fixedRound (4 ^ k₀) q) q
              + cvmDist q (fixedRound (4 ^ k₀) q') := cvmDist_triangle _ _ _
          _ ≤ cvmDist (fixedRound (4 ^ k₀) q) q
              + (cvmDist q q' + cvmDist q' (fixedRound (4 ^ k₀) q')) := by
              have := cvmDist_triangle q q' (fixedRound (4 ^ k₀) q')
              linarith
          _ ≤ Real.sqrt ((d : ℝ) / 4 ^ k₀) + (δ + Real.sqrt ((d : ℝ) / 4 ^ k₀)) := by
              have hc1 : cvmDist (fixedRound (4 ^ k₀) q) q
                  ≤ Real.sqrt ((d : ℝ) / 4 ^ k₀) := by
                rw [cvmDist_comm]; exact hmesh1
              have hc2 : cvmDist q' (fixedRound (4 ^ k₀) q')
                  ≤ Real.sqrt ((d : ℝ) / 4 ^ k₀) := hmesh2
              linarith [hqq'.le]
          _ = δ' := by rw [hδ'def]; ring
      have h5 := hC (fixedRound (4 ^ k₀) q) (fixedRound_mem_fixedNet _ q)
        (fixedRound (4 ^ k₀) q') (fixedRound_mem_fixedNet _ q') hcoarse_dist
      set Xq := cvmProcessRel l0 n q ω
      set Xq' := cvmProcessRel l0 n q' ω
      set XKq := cvmProcessRel l0 n (fixedRound (4 ^ K) q) ω
      set XKq' := cvmProcessRel l0 n (fixedRound (4 ^ K) q') ω
      set X0q := cvmProcessRel l0 n (fixedRound (4 ^ k₀) q) ω
      set X0q' := cvmProcessRel l0 n (fixedRound (4 ^ k₀) q') ω
      calc |Xq - Xq'|
          ≤ |Xq - XKq| + |XKq - X0q| + |X0q - X0q'| + |X0q' - XKq'| + |XKq' - Xq'| := by
            have t1 : |Xq - Xq'| ≤ |Xq - XKq| + |XKq - Xq'| := abs_sub_le _ _ _
            have t2 : |XKq - Xq'| ≤ |XKq - X0q| + |X0q - Xq'| := abs_sub_le _ _ _
            have t3 : |X0q - Xq'| ≤ |X0q - X0q'| + |X0q' - Xq'| := abs_sub_le _ _ _
            have t4 : |X0q' - Xq'| ≤ |X0q' - XKq'| + |XKq' - Xq'| := abs_sub_le _ _ _
            linarith
        _ ≤ tR + (∑ k ∈ Finset.Ico k₀ K, tk k) + tC
            + (∑ k ∈ Finset.Ico k₀ K, tk k) + tR := by
            have e2 : |XKq - X0q| ≤ ∑ k ∈ Finset.Ico k₀ K, tk k := h3
            have e4 : |X0q' - XKq'| ≤ ∑ k ∈ Finset.Ico k₀ K, tk k := by
              rw [abs_sub_comm]; exact h4
            have e5 : |XKq' - Xq'| ≤ tR := by rw [abs_sub_comm]; exact h2
            linarith [h1, h5]
        _ = 2 * tR + 2 * (∑ k ∈ Finset.Ico k₀ K, tk k) + tC := by ring
    have hbudget_nonneg : 0 ≤ 2 * tR + 2 * (∑ k ∈ Finset.Ico k₀ K, tk k) + tC := by
      have hsumnn : 0 ≤ ∑ k ∈ Finset.Ico k₀ K, tk k :=
        Finset.sum_nonneg (fun k _ => (htk k).le)
      linarith [htC.le]
    have hsup_le : cvmRatPairSup l0 δ hδ.le ω
        ≤ 2 * tR + 2 * (∑ k ∈ Finset.Ico k₀ K, tk k) + tC := by
      unfold cvmRatPairSup
      apply Real.iSup_le _ hbudget_nonneg
      intro p
      exact hpair _ _ p.2
    linarith
  have hmR : (cvmSampleMeasure d n) BadR
      ≤ ((d * (4 ^ K + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-lam)) := by
    have hcast4 : (((4 : ℕ) ^ K : ℕ) : ℝ) = (4 : ℝ) ^ K := by push_cast; ring
    have hℓ' : 3 * (n : ℝ) / ((4 ^ K : ℕ) : ℝ) + lam ≤ ℓ := by rw [hcast4]; exact hℓ
    rw [hBadR, show ((d : ℝ) / (4 : ℝ) ^ K) = ((d : ℝ) / (((4 : ℕ) ^ K : ℕ) : ℝ)) by
      rw [hcast4]]
    exact cvmResidual_uniform_tail_chernoff (m := 4 ^ K)
      (pow_pos (by norm_num : (0:ℕ) < 4) K) hn l0 hlam hℓ' hℓ1
  have hmL : ∀ k ∈ Finset.Ico k₀ K, (cvmSampleMeasure d n) (BadL k)
      ≤ ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ≥0∞)
          * (4 * (ENNReal.ofReal (Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32))
            + ENNReal.ofReal (2 * Real.exp (-(tk k) ^ 2 / (64 * ((d : ℝ) / 4 ^ k)))))) := by
    intro k hk
    have hρk : (0 : ℝ) < Real.sqrt ((d : ℝ) / 4 ^ k) := by
      apply Real.sqrt_pos.mpr
      positivity
    have hρksq : Real.sqrt ((d : ℝ) / 4 ^ k) ^ 2 = (d : ℝ) / 4 ^ k :=
      Real.sq_sqrt (by positivity)
    have hsubL : BadL k ⊆ ⋃ a ∈ fixedNet d (4 ^ (k + 1)),
        {ω : Fin n → (Fin d → ℝ) | tk k < |cvmProcessRel l0 n a ω
          - cvmProcessRel l0 n (fixedRound (4 ^ k) a) ω|} := by
      intro ω hω
      rw [hBadL] at hω
      obtain ⟨a, ha, hgt⟩ := hω
      exact Set.mem_biUnion ha hgt
    have hper : ∀ a ∈ fixedNet d (4 ^ (k + 1)),
        (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | tk k < |cvmProcessRel l0 n a ω
            - cvmProcessRel l0 n (fixedRound (4 ^ k) a) ω|}
          ≤ 4 * (ENNReal.ofReal (Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32))
            + ENNReal.ofReal (2 * Real.exp (-(tk k) ^ 2 / (64 * ((d : ℝ) / 4 ^ k))))) := by
      intro a ha
      have hcoc : ∀ ω : Fin n → (Fin d → ℝ),
          cvmProcessRel l0 n a ω - cvmProcessRel l0 n (fixedRound (4 ^ k) a) ω
          = cvmProcessRel (fixedRound (4 ^ k) a) n a ω := by
        intro ω
        have := cvmProcessRel_cocycle l0 (fixedRound (4 ^ k) a) a n ω
        linarith
      have hseteq : {ω : Fin n → (Fin d → ℝ) | tk k < |cvmProcessRel l0 n a ω
            - cvmProcessRel l0 n (fixedRound (4 ^ k) a) ω|}
          = {ω | tk k < |cvmProcessRel (fixedRound (4 ^ k) a) n a ω|} := by
        ext ω
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hcoc ω]
      rw [hseteq]
      have hmesh : cvmDistSq a (fixedRound (4 ^ k) a)
          ≤ Real.sqrt ((d : ℝ) / 4 ^ k) ^ 2 := by
        rw [hρksq]
        have hb := fixedRound_cvmDistSq_le (pow_pos (by norm_num : (0:ℕ) < 4) k) a
        have hcast : (((4 : ℕ) ^ k : ℕ) : ℝ) = (4 : ℝ) ^ k := by push_cast; ring
        rwa [hcast] at hb
      have hcheby : cvmDistSq a (fixedRound (4 ^ k) a) ≤ (tk k / 2) ^ 2 / 2 := by
        calc cvmDistSq a (fixedRound (4 ^ k) a) ≤ (d : ℝ) / 4 ^ k := by
              rw [← hρksq]; exact hmesh
          _ ≤ (tk k / 2) ^ 2 / 2 := hchebyL k hk
      have hlt := cvmLink_tail_bernstein a (fixedRound (4 ^ k) a) hn (htk k) hρk hmesh hcheby
      rwa [hρksq] at hlt
    calc (cvmSampleMeasure d n) (BadL k)
        ≤ (cvmSampleMeasure d n) (⋃ a ∈ fixedNet d (4 ^ (k + 1)),
            {ω : Fin n → (Fin d → ℝ) | tk k < |cvmProcessRel l0 n a ω
              - cvmProcessRel l0 n (fixedRound (4 ^ k) a) ω|}) := measure_mono hsubL
      _ ≤ ∑ a ∈ fixedNet d (4 ^ (k + 1)),
            (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | tk k < |cvmProcessRel l0 n a ω
              - cvmProcessRel l0 n (fixedRound (4 ^ k) a) ω|} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _a ∈ fixedNet d (4 ^ (k + 1)),
            (4 * (ENNReal.ofReal (Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32))
              + ENNReal.ofReal (2 * Real.exp (-(tk k) ^ 2 / (64 * ((d : ℝ) / 4 ^ k)))))) :=
          Finset.sum_le_sum hper
      _ = ((fixedNet d (4 ^ (k + 1))).card : ℝ≥0∞)
            * (4 * (ENNReal.ofReal (Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32))
              + ENNReal.ofReal (2 * Real.exp (-(tk k) ^ 2 / (64 * ((d : ℝ) / 4 ^ k)))))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ≥0∞)
            * (4 * (ENNReal.ofReal (Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32))
              + ENNReal.ofReal (2 * Real.exp (-(tk k) ^ 2 / (64 * ((d : ℝ) / 4 ^ k)))))) := by
          apply mul_le_mul_left
          exact_mod_cast Nat.cast_le.mpr (fixedNet_card_le d (4 ^ (k + 1)))
  have hmC : (cvmSampleMeasure d n) BadC
      ≤ ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ≥0∞) ^ 2
          * (4 * (ENNReal.ofReal (Real.exp (-(n : ℝ) * δ' ^ 2 / 32))
            + ENNReal.ofReal (2 * Real.exp (-tC ^ 2 / (64 * δ' ^ 2))))) := by
    have hsubC : BadC ⊆ ⋃ p ∈ (fixedNet d (4 ^ k₀)) ×ˢ (fixedNet d (4 ^ k₀)),
        {ω : Fin n → (Fin d → ℝ) | cvmDist p.1 p.2 ≤ δ' ∧
          tC < |cvmProcessRel l0 n p.1 ω - cvmProcessRel l0 n p.2 ω|} := by
      intro ω hω
      rw [hBadC] at hω
      obtain ⟨b, hb, b', hb', hdist, hgt⟩ := hω
      simp only [Set.mem_iUnion]
      exact ⟨(b, b'), Finset.mem_product.mpr ⟨hb, hb'⟩, hdist, hgt⟩
    have hper : ∀ p ∈ (fixedNet d (4 ^ k₀)) ×ˢ (fixedNet d (4 ^ k₀)),
        (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | cvmDist p.1 p.2 ≤ δ' ∧
            tC < |cvmProcessRel l0 n p.1 ω - cvmProcessRel l0 n p.2 ω|}
          ≤ 4 * (ENNReal.ofReal (Real.exp (-(n : ℝ) * δ' ^ 2 / 32))
            + ENNReal.ofReal (2 * Real.exp (-tC ^ 2 / (64 * δ' ^ 2)))) := by
      intro p hp
      obtain ⟨b, b'⟩ := p
      by_cases hdist : cvmDist b b' ≤ δ'
      · have hcoc : ∀ ω : Fin n → (Fin d → ℝ),
            cvmProcessRel l0 n b ω - cvmProcessRel l0 n b' ω = cvmProcessRel b' n b ω := by
          intro ω
          have := cvmProcessRel_cocycle l0 b' b n ω
          linarith
        have hsub2 : {ω : Fin n → (Fin d → ℝ) | cvmDist b b' ≤ δ' ∧
              tC < |cvmProcessRel l0 n b ω - cvmProcessRel l0 n b' ω|}
            ⊆ {ω | tC < |cvmProcessRel b' n b ω|} := by
          intro ω hω
          rw [Set.mem_ofPred_eq] at hω ⊢
          rw [← hcoc ω]
          exact hω.2
        have hdsq : cvmDistSq b b' ≤ δ' ^ 2 := by
          have h1 : cvmDistSq b b' = cvmDist b b' ^ 2 :=
            (Real.sq_sqrt (cvmDistSq_nonneg b b')).symm
          rw [h1]
          apply pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
        have hcheby2 : cvmDistSq b b' ≤ (tC / 2) ^ 2 / 2 := hdsq.trans hchebyC
        calc (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | cvmDist b b' ≤ δ' ∧
              tC < |cvmProcessRel l0 n b ω - cvmProcessRel l0 n b' ω|}
            ≤ (cvmSampleMeasure d n) {ω | tC < |cvmProcessRel b' n b ω|} :=
              measure_mono hsub2
          _ ≤ 4 * (ENNReal.ofReal (Real.exp (-(n : ℝ) * δ' ^ 2 / 32))
              + ENNReal.ofReal (2 * Real.exp (-tC ^ 2 / (64 * δ' ^ 2)))) :=
              cvmLink_tail_bernstein b b' hn htC hδ'pos hdsq hcheby2
      · have hempty : {ω : Fin n → (Fin d → ℝ) | cvmDist b b' ≤ δ' ∧
              tC < |cvmProcessRel l0 n b ω - cvmProcessRel l0 n b' ω|} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro h
          exact absurd h hdist
        rw [hempty]
        simp
    calc (cvmSampleMeasure d n) BadC
        ≤ (cvmSampleMeasure d n) (⋃ p ∈ (fixedNet d (4 ^ k₀)) ×ˢ (fixedNet d (4 ^ k₀)),
            {ω : Fin n → (Fin d → ℝ) | cvmDist p.1 p.2 ≤ δ' ∧
              tC < |cvmProcessRel l0 n p.1 ω - cvmProcessRel l0 n p.2 ω|}) :=
          measure_mono hsubC
      _ ≤ ∑ p ∈ (fixedNet d (4 ^ k₀)) ×ˢ (fixedNet d (4 ^ k₀)),
            (cvmSampleMeasure d n) {ω : Fin n → (Fin d → ℝ) | cvmDist p.1 p.2 ≤ δ' ∧
              tC < |cvmProcessRel l0 n p.1 ω - cvmProcessRel l0 n p.2 ω|} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ (fixedNet d (4 ^ k₀)) ×ˢ (fixedNet d (4 ^ k₀)),
            (4 * (ENNReal.ofReal (Real.exp (-(n : ℝ) * δ' ^ 2 / 32))
              + ENNReal.ofReal (2 * Real.exp (-tC ^ 2 / (64 * δ' ^ 2))))) :=
          Finset.sum_le_sum hper
      _ = (((fixedNet d (4 ^ k₀)) ×ˢ (fixedNet d (4 ^ k₀))).card : ℝ≥0∞)
            * (4 * (ENNReal.ofReal (Real.exp (-(n : ℝ) * δ' ^ 2 / 32))
              + ENNReal.ofReal (2 * Real.exp (-tC ^ 2 / (64 * δ' ^ 2))))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ≥0∞) ^ 2
            * (4 * (ENNReal.ofReal (Real.exp (-(n : ℝ) * δ' ^ 2 / 32))
              + ENNReal.ofReal (2 * Real.exp (-tC ^ 2 / (64 * δ' ^ 2))))) := by
          apply mul_le_mul_left
          rw [Finset.card_product]
          have hcard := fixedNet_card_le d (4 ^ k₀)
          calc (((fixedNet d (4 ^ k₀)).card * (fixedNet d (4 ^ k₀)).card : ℕ) : ℝ≥0∞)
              ≤ (((2 ^ d * (4 ^ k₀ + 1) ^ d) * (2 ^ d * (4 ^ k₀ + 1) ^ d) : ℕ) : ℝ≥0∞) := by
                exact_mod_cast Nat.cast_le.mpr (Nat.mul_le_mul hcard hcard)
            _ = ((2 ^ d * (4 ^ k₀ + 1) ^ d : ℕ) : ℝ≥0∞) ^ 2 := by
                rw [sq]
                push_cast
                ring
  calc (cvmSampleMeasure d n)
        {ω | 2 * tR + 2 * (∑ k ∈ Finset.Ico k₀ K, tk k) + tC
          < cvmRatPairSup l0 δ hδ.le ω}
      ≤ (cvmSampleMeasure d n)
          (BadR ∪ (⋃ k ∈ Finset.Ico k₀ K, BadL k) ∪ BadC) := measure_mono hincl
    _ ≤ (cvmSampleMeasure d n) (BadR ∪ (⋃ k ∈ Finset.Ico k₀ K, BadL k))
        + (cvmSampleMeasure d n) BadC := measure_union_le _ _
    _ ≤ ((cvmSampleMeasure d n) BadR
          + (cvmSampleMeasure d n) (⋃ k ∈ Finset.Ico k₀ K, BadL k))
        + (cvmSampleMeasure d n) BadC :=
        add_le_add_left (measure_union_le _ _) _
    _ ≤ _ := by
        apply add_le_add _ hmC
        apply add_le_add hmR
        calc (cvmSampleMeasure d n) (⋃ k ∈ Finset.Ico k₀ K, BadL k)
            ≤ ∑ k ∈ Finset.Ico k₀ K, (cvmSampleMeasure d n) (BadL k) :=
              measure_biUnion_finset_le _ _
          _ ≤ ∑ k ∈ Finset.Ico k₀ K, ((2 ^ d * (4 ^ (k + 1) + 1) ^ d : ℕ) : ℝ≥0∞)
              * (4 * (ENNReal.ofReal (Real.exp (-(n : ℝ) * ((d : ℝ) / 4 ^ k) / 32))
                + ENNReal.ofReal (2 * Real.exp
                  (-(tk k) ^ 2 / (64 * ((d : ℝ) / 4 ^ k)))))) :=
              Finset.sum_le_sum hmL

end SteinGate
