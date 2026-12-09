/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# #3: the clipped iteration for Föllmer's countable Theorem 2.4

The countable version of Lemma 2.3 outputs only the *local* estimate class
(`IsEstimateELocal`), while iterating it needs the full bounded-test-function form. Föllmer's
fix is to run the `min`-clipped induction at a fixed finite locality witness `J`:

* `iterClip J C b` — start from the constant `1` and iterate
  `a ↦ updateOnE J a (targetVecE C b a)`;
* `iterClip_antitone` — the iteration is nonincreasing;
* `iterClip_isEstimateE` — every iterate is a full estimate, from the base
  `IsEstimateE E1 E2 (fun _ => 1)` (which the abstract `FoellmerKernelPair` does not supply —
  see `FoellmerBaseObstruction.lean`);
* `isEstimateELocal_iInf` — the local estimate class is closed under pointwise infima of a
  nonincreasing sequence (the finite locality witness makes infimum and `tsum` commute, and
  boundedness makes the oscillation finite so the infimum pulls out of the product);
* `isEstimateELocal_iterClip_iInf` — the clipped-iteration limit is a local estimate.

**What remains.** Identify the limit on `J` with the resolvent vector (`Dsum`), then take
`J ↑ ι` for countable `ι` to obtain the global `IsEstimateE`; after that, the covariance
corollary and the restriction/fiber application.

## Roadmap

- ✔ `iterClip`, `iterClip_antitone`, `iterClip_isEstimateE`.
- ✔ `isEstimateELocal_iInf`, `isEstimateELocal_iterClip_iInf`.
- ⏳ the limit identification and the global `IsEstimateE`.
-/
import SteinGate.Coupling.FoellmerCountable

namespace SteinGate
open scoped BigOperators ENNReal

variable {ι : Type*} [DecidableEq ι]
variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

section TwoKernel

variable (E1 E2 : (Config ι S → ℝ) → ℝ)
variable (κ₁ κ₂ : ι → Config ι S → S → ℝ)

/-- **Closure of the local estimate class under pointwise infima of a nonincreasing sequence.**
For a local test function the `tsum` collapses to the finite locality witness, where infimum and
finite sum commute; the finite oscillation also lets the infimum be pulled out of the product. -/
theorem isEstimateELocal_iInf (a : ℕ → ι → ℝ≥0∞)
    (ha : ∀ n, IsEstimateE E1 E2 (a n))
    (hmono : ∀ n i, a (n + 1) i ≤ a n i) :
    IsEstimateELocal E1 E2 (fun i => ⨅ n, a n i) := by
  intro f J hf M hM
  have hant : ∀ i, Antitone (fun n => a n i) :=
    fun i => antitone_nat_of_succ_le (fun n => hmono n i)
  have hfin : ∀ n, (∑' i : ι, a n i * osc i f) = ∑ i ∈ J, a n i * osc i f := by
    intro n
    exact tsum_eq_sum (s := J) (f := fun i : ι => a n i * osc i f)
      (fun i hi => by rw [osc_eq_zero_of_not_mem J f hf i hi, mul_zero])
  have hdir : ∀ t : Finset ι, ∀ i j : ℕ, ∃ k, ∀ x ∈ t,
      a k x * osc x f ≤ a i x * osc x f ∧ a k x * osc x f ≤ a j x * osc x f := by
    intro t i j
    refine ⟨max i j, fun x _ => ?_⟩
    exact ⟨mul_le_mul_left (hant x (le_max_left i j)) _,
      mul_le_mul_left (hant x (le_max_right i j)) _⟩
  have hsum : (⨅ n, ∑ i ∈ J, a n i * osc i f) = ∑ i ∈ J, ⨅ n, a n i * osc i f :=
    ENNReal.iInf_sum (f := fun n i => a n i * osc i f) (s := J) hdir
  have hterm : ∀ i ∈ J, (⨅ n, a n i) * osc i f = ⨅ n, a n i * osc i f := by
    intro i _
    exact ENNReal.iInf_mul (f := fun n : ℕ => a n i) (a := osc i f)
      (by intro h; exact absurd h (osc_ne_top i f M hM))
  have hout : (∑ i ∈ J, ⨅ n, a n i * osc i f) = ∑ i ∈ J, (⨅ n, a n i) * osc i f :=
    Finset.sum_congr rfl (fun i hi => (hterm i hi).symm)
  have hout' : (∑ i ∈ J, (⨅ n, a n i) * osc i f)
      = ∑' i : ι, (⨅ n, a n i) * osc i f := by
    exact (tsum_eq_sum (s := J) (f := fun i : ι => (⨅ n, a n i) * osc i f)
      (fun i hi => by rw [osc_eq_zero_of_not_mem J f hf i hi, mul_zero])).symm
  calc ENNReal.ofReal |E1 f - E2 f|
      ≤ ⨅ n, ∑' i : ι, a n i * osc i f := le_iInf fun n => ha n f M hM
    _ = ⨅ n, ∑ i ∈ J, a n i * osc i f := by simp only [hfin]
    _ = ∑ i ∈ J, ⨅ n, a n i * osc i f := hsum
    _ = ∑ i ∈ J, (⨅ n, a n i) * osc i f := hout
    _ = ∑' i : ι, (⨅ n, a n i) * osc i f := hout'

/-- **The clipped iteration** for a fixed finite locality witness `J`: start from the constant
`1` and apply the clipped `updateOnE` step. -/
noncomputable def iterClip (J : Finset ι) (C : ι → ι → ℝ) (b : ι → ℝ) :
    ℕ → ι → ℝ≥0∞
  | 0 => fun _ => 1
  | (n + 1) => updateOnE J (iterClip J C b n) (targetVecE C b (iterClip J C b n))

/-- The clipped iteration is nonincreasing. -/
theorem iterClip_antitone (J : Finset ι) (C : ι → ι → ℝ) (b : ι → ℝ) :
    ∀ n i, iterClip J C b (n + 1) i ≤ iterClip J C b n i := by
  intro n i
  exact updateOnE_le J (iterClip J C b n) (targetVecE C b (iterClip J C b n)) i

/-- Every clipped iterate is a full estimate, starting from the base estimate `IsEstimateE 1`. -/
theorem iterClip_isEstimateE (hpair : FoellmerKernelPair E1 E2 κ₁ κ₂)
    (C : ι → ι → ℝ)
    (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ₁ k x t - κ₁ k y t| ≤ C i k)
    (b : ι → ℝ) (hb_bound : ∀ k x, (1 / 2) * ∑ t : S, |κ₁ k x t - κ₂ k x t| ≤ b k)
    (hb : IsEstimateE E1 E2 (fun _ => 1)) (J : Finset ι) :
    ∀ n, IsEstimateE E1 E2 (iterClip J C b n) := by
  intro n
  induction n with
  | zero => exact hb
  | succ n ih =>
      exact isEstimateE_updateOn E1 E2 κ₁ κ₂ hpair C hC_bound b hb_bound
        (iterClip J C b n) ih J

/-- **The clipped-iteration limit is a local estimate.** -/
theorem isEstimateELocal_iterClip_iInf (hpair : FoellmerKernelPair E1 E2 κ₁ κ₂)
    (C : ι → ι → ℝ)
    (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ₁ k x t - κ₁ k y t| ≤ C i k)
    (b : ι → ℝ) (hb_bound : ∀ k x, (1 / 2) * ∑ t : S, |κ₁ k x t - κ₂ k x t| ≤ b k)
    (hb : IsEstimateE E1 E2 (fun _ => 1)) (J : Finset ι) :
    IsEstimateELocal E1 E2 (fun i => ⨅ n, iterClip J C b n i) :=
  isEstimateELocal_iInf E1 E2 (iterClip J C b) (iterClip_isEstimateE E1 E2 κ₁ κ₂ hpair C
    hC_bound b hb_bound hb J) (iterClip_antitone J C b)

end TwoKernel

end SteinGate
