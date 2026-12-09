/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# #3 approximation step: coefficient-weighted oscillation bounds

The general-bounded-`f` step of Föllmer's countable Theorem 2.4 approximates a
bounded measurable `f` by cylinder functions `f_m`. The per-`J` estimates control
`Σ_i a i · osc_i f_m`; to pass to `f` one needs to bound the difference of the
weighted oscillation sums by the size of `f_m - f`. This module supplies exactly
that bound.

* `osc_sub_le_of_bound` — if `|f x - g x| ≤ N` for every configuration, then
  `osc_i (f - g) ≤ ofReal (2N)`.
* `tsum_osc_sub_le_of_local` — if `f` and `g` are both local on the same finite
  witness `J`, the weighted sum collapses to `J`:
  `Σ'_i a i · osc_i (f - g) ≤ (Σ_{i∈J} a i) · ofReal (2N)`.
  This is the form the per-`J` estimates consume; no summability of `a` is needed.
* `tsum_osc_sub_le_of_bound` — the global form
  `Σ'_i a i · osc_i (f - g) ≤ (Σ'_i a i) · ofReal (2N)`,
  used when the coefficient vector is summable.
* `osc_le_add_osc_sub` — the triangle inequality `osc_i f ≤ osc_i g + osc_i (f - g)`.

## Roadmap

- ✔ `osc_sub_le_of_bound`
- ✔ `tsum_osc_sub_le_of_local`
- ✔ `tsum_osc_sub_le_of_bound`
- ✔ `osc_le_add_osc_sub`
- ⏳ the cylinder/martingale approximation itself (needs the convergence of `a^{J_m}`)
-/
import SteinGate.Coupling.FoellmerCountable

namespace SteinGate
open scoped BigOperators ENNReal

variable {ι : Type*} [DecidableEq ι]
variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- **Oscillation of a difference, bounded form.** If the pointwise difference of
`f` and `g` is bounded by `N ≥ 0`, then `osc_i (f - g) ≤ ofReal (2N)`. -/
theorem osc_sub_le_of_bound (i : ι) (f g : Config ι S → ℝ) {N : ℝ} (_hN : 0 ≤ N)
    (h : ∀ x, |f x - g x| ≤ N) :
    osc i (f - g) ≤ ENNReal.ofReal (2 * N) := by
  refine iSup_le fun q => ?_
  have hpoint : |(f - g) (Function.update q.2.2 i q.1)
      - (f - g) (Function.update q.2.2 i q.2.1)| ≤ 2 * N := by
    have hx := h (Function.update q.2.2 i q.1)
    have hy := h (Function.update q.2.2 i q.2.1)
    have hsub : (f - g) (Function.update q.2.2 i q.1)
        - (f - g) (Function.update q.2.2 i q.2.1)
        = (f (Function.update q.2.2 i q.1) - g (Function.update q.2.2 i q.1))
          - (f (Function.update q.2.2 i q.2.1) - g (Function.update q.2.2 i q.2.1)) := rfl
    rw [hsub]
    calc |(f (Function.update q.2.2 i q.1) - g (Function.update q.2.2 i q.1))
          - (f (Function.update q.2.2 i q.2.1) - g (Function.update q.2.2 i q.2.1))|
        = |(f (Function.update q.2.2 i q.1) - g (Function.update q.2.2 i q.1))
            + (-(f (Function.update q.2.2 i q.2.1) - g (Function.update q.2.2 i q.2.1)))| := by
          ring_nf
      _ ≤ |f (Function.update q.2.2 i q.1) - g (Function.update q.2.2 i q.1)|
          + |f (Function.update q.2.2 i q.2.1) - g (Function.update q.2.2 i q.2.1)| := by
          simpa [abs_sub_comm] using abs_add_le
            (f (Function.update q.2.2 i q.1) - g (Function.update q.2.2 i q.1))
            (-(f (Function.update q.2.2 i q.2.1) - g (Function.update q.2.2 i q.2.1)))
      _ ≤ N + N := add_le_add hx hy
      _ = 2 * N := by ring
  exact ENNReal.ofReal_le_ofReal hpoint

/-- **The local weighted oscillation bound.** If `f` and `g` are local on the same
finite witness `J`, the weighted oscillation sum is supported on `J` and is bounded
by `(Σ_{i∈J} a i) · ofReal (2N)`. No summability of `a` is required. -/
theorem tsum_osc_sub_le_of_local (a : ι → ℝ≥0∞) (f g : Config ι S → ℝ) (J : Finset ι)
    (hf : IsLocalOn J f) (hg : IsLocalOn J g) {N : ℝ} (hN : 0 ≤ N)
    (h : ∀ x, |f x - g x| ≤ N) :
    (∑' i, a i * osc i (f - g)) ≤ (∑ i ∈ J, a i) * ENNReal.ofReal (2 * N) := by
  have hlocal : IsLocalOn J (f - g) := by
    intro x y hxy
    simp only [Pi.sub_apply]
    rw [hf x y hxy, hg x y hxy]
  have hzero : ∀ i ∉ J, a i * osc i (f - g) = 0 := by
    intro i hi
    rw [osc_eq_zero_of_not_mem J (f - g) hlocal i hi, mul_zero]
  rw [tsum_eq_sum (s := J) hzero, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_right (osc_sub_le_of_bound i f g hN h) (a i)

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- **The global weighted oscillation bound.** For a summable coefficient vector,
the weighted oscillation of a difference is at most `(Σ'_i a i) · ofReal (2N)`. -/
theorem tsum_osc_sub_le_of_bound (a : ι → ℝ≥0∞) (f g : Config ι S → ℝ) {N : ℝ}
    (hN : 0 ≤ N) (h : ∀ x, |f x - g x| ≤ N) :
    (∑' i, a i * osc i (f - g)) ≤ (∑' i, a i) * ENNReal.ofReal (2 * N) := by
  calc (∑' i, a i * osc i (f - g))
      ≤ ∑' i, a i * ENNReal.ofReal (2 * N) :=
        ENNReal.tsum_le_tsum fun i =>
          mul_le_mul_right (osc_sub_le_of_bound i f g hN h) (a i)
    _ = (∑' i, a i) * ENNReal.ofReal (2 * N) := ENNReal.tsum_mul_right

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- **Triangle inequality for oscillations.** `osc_i f ≤ osc_i g + osc_i (f - g)`. -/
theorem osc_le_add_osc_sub (i : ι) (f g : Config ι S → ℝ) :
    osc i f ≤ osc i g + osc i (f - g) := by
  refine iSup_le fun q => ?_
  set x := Function.update q.2.2 i q.1 with hx
  set y := Function.update q.2.2 i q.2.1 with hy
  have hsplit : f x - f y = (g x - g y) + ((f - g) x - (f - g) y) := by
    simp only [Pi.sub_apply]
    ring
  have hpoint : |f x - f y| ≤ |g x - g y| + |(f - g) x - (f - g) y| := by
    rw [hsplit]
    exact abs_add_le _ _
  calc ENNReal.ofReal |f x - f y|
      ≤ ENNReal.ofReal (|g x - g y| + |(f - g) x - (f - g) y|) :=
        ENNReal.ofReal_le_ofReal hpoint
    _ = ENNReal.ofReal |g x - g y| + ENNReal.ofReal |(f - g) x - (f - g) y| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ osc i g + osc i (f - g) :=
        add_le_add (le_iSup (fun q : S × S × Config ι S =>
          ENNReal.ofReal |g (Function.update q.2.2 i q.1)
            - g (Function.update q.2.2 i q.2.1)|) q)
        (le_iSup (fun q : S × S × Config ι S =>
          ENNReal.ofReal |(f - g) (Function.update q.2.2 i q.1)
            - (f - g) (Function.update q.2.2 i q.2.1)|) q)

end SteinGate
