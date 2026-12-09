/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-MASSART-M6B: from the martingale bound to the counting events

**Source.** J.-Y. Le Boudec, *An Elementary Proof of the Dvoretzky–Kiefer–Wolfowitz–Massart
Inequality*, arXiv:2607.04387 (2026), §2.3; H. W. J. Reeve, *A short proof of the
Dvoretzky–Kiefer–Wolfowitz–Massart inequality*, arXiv:2403.16651 (2024). The theorem is
Massart (1990).

**What this file proves.** `massartM_union_bound` bounds `μ {∃ k ≤ K, δ ≤ M_k}`. The event the
DKW inequality cares about is a counting event, `N_k ≥ n - k` where
`N_k U = #{i : u_k < U_i}`. This file bridges the two.

- `massartM_eq_pow_card`: the process is `M_k = c_k ^ (N_k)`, with
  `c_k = 1 + λ/(1-u_k)`, so the pointwise comparison `c_k ^ (n-k) ≤ M_k` on
  `{N_k ≥ n-k}` is a power-monotonicity step.
- `massartM_count_bound`: for any `δ > 0` with `δ ≤ c_k ^ (n-k)` for every `k ≤ K`,
  `μ {∃ k ≤ K, n - k ≤ N_k} ≤ (1+λ)^n / δ`.

Choosing `δ = min_{k ≤ K} c_k ^ (n-k)` gives the λ-parametrised DKW bound
`q ≤ (1+λ)^n / min_k c_k^{n-k}`; the remaining work is the optimisation in `λ`.

**Roadmap.**
- ✔ `massartM_eq_pow_card` — the process is a power of the occupancy count
- ✔ `massartM_count_bound` — the counting-event bound for an arbitrary admissible `δ`
- ⏳ the optimisation `∃ λ, (1+λ)^n / min_k c_k^{n-k} ≤ exp (-2 n ε²)`
- ⏳ transfer from the product space to an abstract iid sequence
-/
import SteinGate.MassartMartingale.MassartDoob

open scoped NNReal ENNReal

namespace SteinGate
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

open MeasureTheory ProbabilityTheory

lemma massartM_eq_pow_card (n : ℕ) (ε lam : ℝ) (K k : ℕ) (U : Fin n → ℝ) :
    massartM n ε lam K k U =
      (max (1 + lam / (1 - massartU n ε (min k K))) 0)
        ^ (Finset.univ.filter (fun i => massartU n ε (min k K) < U i)).card := by
  classical
  unfold massartM
  rw [show (∏ i : Fin n, (max (1 + lam / (1 - massartU n ε (min k K))) 0) ^
        (if massartU n ε (min k K) < U i then (1:ℕ) else 0))
      = (max (1 + lam / (1 - massartU n ε (min k K))) 0) ^
        (∑ i : Fin n, if massartU n ε (min k K) < U i then (1:ℕ) else 0) from
    Finset.prod_pow_eq_pow_sum _ _ _]
  congr 1
  rw [Finset.sum_boole]
  simp

theorem massartM_count_bound {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {lam : ℝ} (hlam : 0 < lam) {K : ℕ} (hK1 : massartU n ε K < 1) (hKn : K ≤ n)
    {δ : ℝ} (hδ : 0 < δ)
    (hδk : ∀ k ≤ K, δ ≤ (1 + lam / (1 - massartU n ε k)) ^ (n - k)) :
    (Measure.pi (fun _ : Fin n => uniformOnUnitInterval))
        {U | ∃ k ≤ K, n - k ≤
          (Finset.univ.filter (fun i => massartU n ε k < U i)).card}
      ≤ ENNReal.ofReal ((1 + lam) ^ n / δ) := by
  classical
  refine le_trans (MeasureTheory.measure_mono ?_)
    (massartM_union_bound (δ := ⟨δ, le_of_lt hδ⟩) hn hε0 hε1 hlam hK1 hKn
      (ne_of_gt (show (0:NNReal) < ⟨δ, le_of_lt hδ⟩ from hδ)))
  rintro U hU
  simp only [Set.mem_setOf_eq] at hU ⊢
  obtain ⟨k, hk, hkcard⟩ := hU
  refine ⟨k, hk, ?_⟩
  have huk : massartU n ε k < 1 :=
    lt_of_le_of_lt (massartU_mono hn ε hk) hK1
  have hc1 : 1 ≤ 1 + lam / (1 - massartU n ε k) := by
    have h1 : (0:ℝ) < 1 - massartU n ε k := by linarith
    have h2 : 0 ≤ lam / (1 - massartU n ε k) := le_of_lt (div_pos hlam h1)
    linarith
  have hmax : max (1 + lam / (1 - massartU n ε k)) 0
      = 1 + lam / (1 - massartU n ε k) := max_eq_left (le_trans zero_le_one hc1)
  have hmin : min k K = k := min_eq_left hk
  show (δ:ℝ) ≤ massartM n ε lam K k U
  rw [massartM_eq_pow_card, hmin, hmax]
  calc (δ : ℝ) ≤ (1 + lam / (1 - massartU n ε k)) ^ (n - k) := hδk k hk
    _ ≤ (1 + lam / (1 - massartU n ε k)) ^
          (Finset.univ.filter (fun i => massartU n ε k < U i)).card :=
        pow_le_pow_right₀ hc1 hkcard

end SteinGate
