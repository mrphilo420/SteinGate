/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# `cornerCdf` is 1-Lipschitz in the `ℓ¹` sense

`cornerCdf c x = ∏ₖ (1-x_k or x_k)` is a genuine polynomial in `x` — unlike `cvmInd`, it is
fully continuous, not merely piecewise-constant (see `CvMRationalMatch.lean`'s header for
why this matters: it is exactly the obstruction to extending exact `cvmInd`-matching to
exact `cvmProcessRel`-matching). This file supplies the quantitative form needed for an
`ε`-approximation argument: `|cornerCdf c x - cornerCdf c y| ≤ ∑ₖ |x_k - y_k|`, via a
standard telescoping-product bound.
-/
import Mathlib
import SteinGate.CvM.GeneralDCvM

open SteinGate

namespace SteinGate

open Set

/-- **Telescoping product bound.** For `f, g : ι → ℝ` bounded in `[0,1]` on a finite `s`,
`|∏_{i∈s} f i - ∏_{i∈s} g i| ≤ ∑_{i∈s} |f i - g i|`. -/
theorem abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Icc (0:ℝ) 1) (hg : ∀ i ∈ s, g i ∈ Icc (0:ℝ) 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ∈ Icc (0:ℝ) 1 := hf a (Finset.mem_insert_self a s)
    have hga_prod : ∏ i ∈ s, g i ∈ Icc (0:ℝ) 1 := by
      constructor
      · apply Finset.prod_nonneg
        intro i hi; exact (hg i (Finset.mem_insert_of_mem hi)).1
      · apply Finset.prod_le_one₀
        · intro i hi; exact (hg i (Finset.mem_insert_of_mem hi)).1
        · intro i hi; exact (hg i (Finset.mem_insert_of_mem hi)).2
    have hih : |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    calc |f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i|
        = |f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i| := by ring_nf
      _ ≤ |f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)| + |(f a - g a) * ∏ i ∈ s, g i| := abs_add_le _ _
      _ = |f a| * |∏ i ∈ s, f i - ∏ i ∈ s, g i| + |f a - g a| * |∏ i ∈ s, g i| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * (∑ i ∈ s, |f i - g i|) + |f a - g a| * 1 := by
          gcongr
          · rw [abs_le]; constructor <;> linarith [hfa.1, hfa.2]
          · rw [abs_le]; constructor <;> linarith [hga_prod.1, hga_prod.2]
      _ = |f a - g a| + ∑ i ∈ s, |f i - g i| := by ring

/-- **`cornerCdf` is 1-Lipschitz in the `ℓ¹` sense.** -/
theorem abs_cornerCdf_sub_cornerCdf_le {d : ℕ} (c : Corner d) (x y : Fin d → ℝ)
    (hx : ∀ k, x k ∈ Icc (0:ℝ) 1) (hy : ∀ k, y k ∈ Icc (0:ℝ) 1) :
    |cornerCdf c x - cornerCdf c y| ≤ ∑ k : Fin d, |x k - y k| := by
  unfold cornerCdf
  refine (abs_prod_sub_prod_le Finset.univ
    (fun k => if c k then 1 - x k else x k) (fun k => if c k then 1 - y k else y k)
    ?_ ?_).trans_eq ?_
  · intro k _
    split_ifs with h
    · constructor <;> linarith [(hx k).1, (hx k).2]
    · exact hx k
  · intro k _
    split_ifs with h
    · constructor <;> linarith [(hy k).1, (hy k).2]
    · exact hy k
  · apply Finset.sum_congr rfl
    intro k _
    split_ifs with h
    · rw [show (1 - x k) - (1 - y k) = -(x k - y k) from by ring, abs_neg]
    · rfl

end SteinGate
