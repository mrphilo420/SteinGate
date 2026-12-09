/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The antitone `iInf`/`tsum` exchange for `ℝ≥0∞`, with its finiteness condition

Föllmer's countable Theorem 2.4 takes a decreasing sequence of estimate coefficient vectors and
needs the limit of the *sums* to be the sum of the *limits*. For `ℝ≥0∞` this exchange is not
automatic, and the failure is not an artefact of the extended values:

`f n j = 1` for `j ≥ n` and `0` otherwise is antitone in `n`, has `⨅ n ∑' j f n j = ∞`, but
`∑' j ⨅ n f n j = 0`.

The missing hypothesis is a finite total mass for the first term, and that is exactly what the
Dobrushin row-sum condition supplies in the intended application
(`∑' j, ENNReal.ofReal (C j i) < ∞`). Under it, `iInf_tsum_of_antitone` proves

`(⨅ n, ∑' j, f n j) = ∑' j, ⨅ n, f n j`.

Proof route: write `f n = f 0 - (f 0 - f n)` and use `ENNReal.tsum_sub` (general-index form,
`tsum_sub_of_ne_top`). Monotone convergence for the complements is the *supremum* exchange
`tsum_iSup_of_mono`, which holds unconditionally because both sides are suprema over finite
partial sums and the sequence index; then `ENNReal.sub_iInf` turns `⨆ n (a - x n)` into
`a - ⨅ n x n`, and `ENNReal.sub_right_inj` cancels the finite total `a = ∑' j, f 0 j`.

## Roadmap

- ✔ `tsum_sub_of_ne_top` — general-index `ENNReal.tsum_sub` (mathlib states it for `ℕ` only).
- ✔ `tsum_iSup_of_mono` — `∑' j, ⨆ n, f n j = ⨆ n, ∑' j, f n j`, no finiteness needed.
- ✔ `iInf_tsum_of_antitone` — the exchange under `∑' j, f 0 j ≠ ⊤`, with the counterexample
  above showing the hypothesis is necessary.
- ✗ a version without the finiteness hypothesis — false (counterexample in the docstring).
-/
import Mathlib

open scoped ENNReal

namespace SteinGate

/-- **General-index `ENNReal.tsum_sub`.**  Mathlib's `ENNReal.tsum_sub` is stated for
`ℕ`-indexed sums; the same proof works for an arbitrary index type. -/
lemma tsum_sub_of_ne_top {ι : Type*} {f g : ι → ℝ≥0∞}
    (h₁ : (∑' i, g i) ≠ ⊤) (h₂ : g ≤ f) :
    (∑' i, (f i - g i)) = (∑' i, f i) - (∑' i, g i) := by
  have h : ∀ i, f i - g i + g i = f i := fun i => tsub_add_cancel_of_le (h₂ i)
  exact ENNReal.eq_sub_of_add_eq h₁ (by simp only [← ENNReal.tsum_add, h])

/-- **Supremum commutes with an unconditional `ℝ≥0∞` sum.**  No finiteness is needed: both
sides are suprema over finite partial sums and over the sequence index, and these commute. -/
lemma tsum_iSup_of_mono {ι : Type*} {f : ℕ → ι → ℝ≥0∞}
    (hmono : ∀ n j, f n j ≤ f (n + 1) j) :
    (∑' j, ⨆ n, f n j) = ⨆ n, ∑' j, f n j := by
  have hdir : ∀ i j : ℕ, ∃ k, ∀ a : ι, f i a ≤ f k a ∧ f j a ≤ f k a := by
    intro i j
    refine ⟨max i j, fun a => ?_⟩
    exact ⟨monotone_nat_of_le_succ (fun n => hmono n a) (le_max_left i j),
      monotone_nat_of_le_succ (fun n => hmono n a) (le_max_right i j)⟩
  calc
    (∑' j, ⨆ n, f n j) = ⨆ s : Finset ι, ∑ j ∈ s, ⨆ n, f n j :=
      ENNReal.tsum_eq_iSup_sum
    _ = ⨆ s : Finset ι, ⨆ n, ∑ j ∈ s, f n j := by
      refine iSup_congr fun s => ?_
      exact ENNReal.finsetSum_iSup (fun i j => hdir i j)
    _ = ⨆ n, ⨆ s : Finset ι, ∑ j ∈ s, f n j := iSup_comm
    _ = ⨆ n, ∑' j, f n j := by
      refine iSup_congr fun n => ?_
      exact (ENNReal.tsum_eq_iSup_sum).symm

/-- **Infimum of a nonincreasing sequence of `ℝ≥0∞` sums.**  If the first term has finite total
mass, `⨅ n ∑' j f n j = ∑' j ⨅ n f n j`.  The finiteness is essential: `f n j = 1` for `j ≥ n`
and `0` otherwise gives `∞` on the left and `0` on the right. -/
theorem iInf_tsum_of_antitone {ι : Type*} {f : ℕ → ι → ℝ≥0∞}
    (hanti : ∀ n j, f (n + 1) j ≤ f n j)
    (hfin : (∑' j, f 0 j) ≠ ⊤) :
    (⨅ n, ∑' j, f n j) = ∑' j, ⨅ n, f n j := by
  have hantiF : ∀ j, Antitone (fun n => f n j) :=
    fun j => antitone_nat_of_succ_le (fun n => hanti n j)
  have hSle : ∀ n, (∑' j, f n j) ≤ (∑' j, f 0 j) :=
    fun n => ENNReal.tsum_le_tsum fun j => hantiF j (Nat.zero_le n)
  have hSFle : (∑' j, ⨅ n, f n j) ≤ (∑' j, f 0 j) :=
    ENNReal.tsum_le_tsum fun j => iInf_le _ _
  have hgmono : ∀ n j, f 0 j - f n j ≤ f 0 j - f (n + 1) j :=
    fun n j => tsub_le_tsub_left (hanti n j) (f 0 j)
  have hsup : ∀ j, (⨆ n, (f 0 j - f n j)) = f 0 j - ⨅ n, f n j :=
    fun j => (ENNReal.sub_iInf).symm
  have hA : (∑' j, ⨆ n, (f 0 j - f n j)) = ⨆ n, ∑' j, (f 0 j - f n j) :=
    tsum_iSup_of_mono hgmono
  have hB : ∀ n, (∑' j, (f 0 j - f n j)) = (∑' j, f 0 j) - (∑' j, f n j) :=
    fun n => tsum_sub_of_ne_top (ne_top_of_le_ne_top hfin (hSle n))
      (fun j => hantiF j (Nat.zero_le n))
  have hL : (∑' j, ⨆ n, (f 0 j - f n j)) = (∑' j, f 0 j) - (∑' j, ⨅ n, f n j) := by
    rw [funext hsup]
    exact tsum_sub_of_ne_top (ne_top_of_le_ne_top hfin hSFle) (fun j => iInf_le _ _)
  have hR : (⨆ n, ∑' j, (f 0 j - f n j)) = (∑' j, f 0 j) - ⨅ n, ∑' j, f n j := by
    rw [funext hB]
    exact (ENNReal.sub_iInf).symm
  have heq : (∑' j, f 0 j) - (∑' j, ⨅ n, f n j) = (∑' j, f 0 j) - ⨅ n, ∑' j, f n j := by
    rw [← hL, ← hR]
    exact hA
  have hInfle : (⨅ n, ∑' j, f n j) ≤ (∑' j, f 0 j) := iInf_le _ 0
  exact ((ENNReal.sub_right_inj hfin hSFle hInfle).mp heq).symm

end SteinGate
