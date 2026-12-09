/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# #3: monotonicity in the locality witness and the weighted dominated exchange

This module supplies the two remaining structural inputs of the cylinder/martingale
approximation attempt.

* `iterClip_mono_finset` / `clipLimit_mono_finset` — enlarging the finite locality
  witness can only lower the clipped vector: for `J ⊆ J'`,
  `clipLimit J' ≤ clipLimit J` pointwise. Consequently, along an increasing
  exhaustion `J_m ↑ ι`, the vectors `clipLimit (J_m)` are antitone.
* `weighted_osc_iInf_tsum` — the dominated `iInf`/`tsum` exchange for weighted
  oscillations:
  `⨅_m ∑'_i a_m i · osc_i f = ∑'_i (⨅_m a_m i) · osc_i f`,
  under a finite initial weighted mass and antitone `a_m`. The finite mass is
  essential (the exchange fails otherwise, see `FoellmerTsumExchange.lean`).

**Direction caveat (load-bearing).** These lemmas are true, but the antitone
direction is the *wrong* one for closing the general-`f` estimate: the per-`J`
bounds hold for the larger vectors `a^J`, and `IsEstimateE` is monotone upward,
so the infimum `⨅_J a^J` does not inherit them. The lemmas are recorded as
structural facts and as the exact dominated-convergence input, not as a
completed general-`f` proof.

## Roadmap

- ✔ `iterClip_mono_finset`, `clipLimit_mono_finset`
- ✔ `clipLimit_antitone_seq` — antitone along an increasing exhaustion
- ✔ `weighted_osc_iInf_tsum` — the weighted dominated exchange
- ✗ the general-`f` estimate itself — the direction obstruction is documented above
-/
import SteinGate.Coupling.FoellmerClippedIteration
import SteinGate.Coupling.FoellmerOscWeighted
import SteinGate.Coupling.FoellmerTsumExchange

namespace SteinGate
open scoped BigOperators ENNReal

variable {ι : Type*} [DecidableEq ι]
variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- **Enlarging the witness lowers the clipped iterate.** If `J ⊆ J'`, then
`iterClip J' C b n ≤ iterClip J C b n` pointwise: the larger witness clips more
coordinates, and the values off the smaller witness are pinned at one. -/
theorem iterClip_mono_finset {J J' : Finset ι} (hJJ : J ⊆ J')
    (C : ι → ι → ℝ) (b : ι → ℝ) :
    ∀ n i, iterClip J' C b n i ≤ iterClip J C b n i := by
  intro n
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
      intro i
      have hT : targetVecE C b (iterClip J' C b n) i
          ≤ targetVecE C b (iterClip J C b n) i := by
        unfold targetVecE
        exact add_le_add_left
          (ENNReal.tsum_le_tsum fun j => mul_le_mul_left (ih j) _) _
      show updateOnE J' (iterClip J' C b n) (targetVecE C b (iterClip J' C b n)) i
        ≤ updateOnE J (iterClip J C b n) (targetVecE C b (iterClip J C b n)) i
      by_cases hi : i ∈ J
      · rw [updateOnE_mem J' _ _ i (hJJ hi), updateOnE_mem J _ _ i hi]
        exact min_le_min (ih i) hT
      · by_cases hi' : i ∈ J'
        · rw [updateOnE_mem J' _ _ i hi']
          simp [updateOnE, hi]
          exact Or.inl (ih i)
        · simp [updateOnE, hi', hi]
          exact ih i

/-- **The clipped limit is monotone (decreasing) in the witness.** -/
theorem clipLimit_mono_finset {J J' : Finset ι} (hJJ : J ⊆ J')
    (C : ι → ι → ℝ) (b : ι → ℝ) :
    ∀ i, (⨅ n, iterClip J' C b n i) ≤ (⨅ n, iterClip J C b n i) := by
  intro i
  refine le_iInf fun n => ?_
  calc (⨅ m, iterClip J' C b m i) ≤ iterClip J' C b n i := iInf_le _ _
    _ ≤ iterClip J C b n i := iterClip_mono_finset hJJ C b n i

/-- **Antitone along an increasing exhaustion.** -/
theorem clipLimit_antitone_seq (Jseq : ℕ → Finset ι) (hmono : Monotone Jseq)
    (C : ι → ι → ℝ) (b : ι → ℝ) :
    ∀ m i, (⨅ n, iterClip (Jseq (m + 1)) C b n i)
      ≤ (⨅ n, iterClip (Jseq m) C b n i) :=
  fun m i => clipLimit_mono_finset (hmono (Nat.le_succ m)) C b i

/-- **The weighted dominated exchange.** For antitone coefficients and a finite
initial weighted mass,
`⨅_m ∑'_i a_m i · osc_i f = ∑'_i (⨅_m a_m i) · osc_i f`. -/
theorem weighted_osc_iInf_tsum (a : ℕ → ι → ℝ≥0∞) (f : Config ι S → ℝ) (M : ℝ)
    (hf : IsBoundedBy M f)
    (hanti : ∀ m i, a (m + 1) i ≤ a m i)
    (hfin : (∑' i, a 0 i * osc i f) ≠ ⊤) :
    (⨅ m, ∑' i, a m i * osc i f)
      = ∑' i, (⨅ m, a m i) * osc i f := by
  have hanti' : ∀ m i, a (m + 1) i * osc i f ≤ a m i * osc i f :=
    fun m i => mul_le_mul_left (hanti m i) _
  have h := iInf_tsum_of_antitone (f := fun m i => a m i * osc i f) hanti' hfin
  rw [h]
  exact tsum_congr fun i => (ENNReal.iInf_mul (f := fun m => a m i) (a := osc i f)
    (by intro htop; exact absurd htop (osc_ne_top i f M hf))).symm

end SteinGate
