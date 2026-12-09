/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The d=1 regression theorem: general-d CvM reduces to the classical statistic
  (paper #11, Part V)

**Purpose.** `GeneralDCvMComputingFormula.lean` (Part III) proves the O(n²)
computing formula for the base-corner general-d statistic `cvmAtCorner (c0 d)
X`, for arbitrary dimension `d`. This file specializes that result to `d = 1`
and identifies it with the *classical*, textbook Cramér–von Mises statistic
in its standard rank-based computing formula (Cramér 1928 / von Mises 1931;
see e.g. Anderson & Darling 1952, or Shorack & Wellner, *Empirical Processes
with Applications to Statistics*, or D'Agostino & Stephens, *Goodness-of-Fit
Techniques*).

**Independent verification of the classical target (done before any Lean
code was written).** The textbook formula, for `n` iid `Uniform(0,1)`
observations with order statistics `U_(1) ≤ ⋯ ≤ U_(n)`, is usually stated as

```
  W² = 1/(12n) + Σᵢ₌₁ⁿ [ (2i-1)/(2n) - U_(i) ]².
```

This `W²` is **not** literally `∫₀¹(Fₙ(x)-x)² dx` (the "Lebesgue-measure
form" used by `cvmAtCorner` here, matching Zimmerman 1993 eq. 2) — it is `n`
times that integral. This was checked independently by direct derivation
(not merely by citing a source), reproducing exactly the same expand-and-
integrate strategy already used for the general-d base-corner formula in
`GeneralDCvMComputingFormula.lean`, specialized to `d=1` and then resummed
over order statistics:

* Expanding `(Fₙ(x)-x)²` and integrating over `[0,1]` gives (this is
  literally `cvmAtCorner_c0_computing_formula` at `d=1`)
  `∫₀¹(Fₙ-x)²dx = (1/n²)ΣΣᵢⱼ(1-max(Uᵢ,Uⱼ)) - (1/n)Σᵢ(1-Uᵢ²) + 1/3`.
* The double sum `ΣΣᵢⱼ(1-max(Uᵢ,Uⱼ))` is invariant under simultaneously
  relabeling both indices by the sorting permutation, so it equals the same
  expression evaluated at the *order statistics* `U_(1),…,U_(n)`. For a
  monotone sequence, `max(U_(k),U_(l))` is the larger-indexed value, and the
  standard double-counting argument (`sum_max_eq_sum_odd_mul` below) gives
  `ΣₖΣₗ max(U_(k),U_(l)) = Σₘ (2m+1) U_(m)` (`m` 0-indexed).
* Substituting and multiplying through by `n` (the scaling that turns the
  Lebesgue-form statistic into the classical `W²`) gives
  `n·∫₀¹(Fₙ-x)²dx = ΣᵢU_(i)² - (1/n)Σᵢ(2i-1)U_(i) + n/3`, using 1-indexed
  `i = m+1` so `2m+1 = 2i-1`.
* Expanding the classical `Σᵢ[(2i-1)/(2n)-U_(i)]²` and using the closed form
  `Σᵢ₌₁ⁿ(2i-1)² = n(4n²-1)/3` (equivalently `1/(12n) + (1/(4n²))Σ(2i-1)² =
  n/3`, proved here by induction as `sum_odd_sq`) shows the two expressions
  are *term-for-term equal*. This is the genuine mathematical content of
  "regression to the classical formula": the double-sum/cross-term expression
  (which never references order statistics) secretly equals the rank-based
  sum, and the discrepancy is exactly a factor of `n` between the plain
  integral and the usual textbook statistic.

**Step 2 — what "d=1 specialization" means as a Lean statement.** We state
the theorem for `Y : Fin n → ℝ` (a genuinely 1-D sample) rather than
`X : Fin n → Fin 1 → ℝ`, embedding `Y` into the general-d API via
`fun i (_ : Fin 1) => Y i`. This is the cleanest and most citable form for
the eventual paper: `Fin 1 → ℝ` is definitionally a wrapper around `ℝ` (via
the canonical projection `X i 0`), and stating the theorem directly in terms
of `Y` avoids forcing every reader of the paper to first unwind the `Fin 1`
book-keeping. `orderStat`, `Tuple.sort`, and `Tuple.monotone_sort` are taken
from `SteinGate.OrderStatistics` (already used elsewhere in this project for
exactly this purpose), so no order-statistics machinery is reinvented here.

**Proof route.**
1. `sum_max_eq_sum_odd_mul`: combinatorial identity `ΣₖΣₗ max(a k, a l) =
   Σₘ(2m+1)·a m` for monotone `a : Fin n → ℝ`. Proved by rewriting
   `max(a k, a l)` as `if k ≤ l then a l else a k` (using monotonicity),
   splitting each inner sum via `Finset.sum_filter_add_sum_filter_not`, and
   evaluating the two resulting triangular counts (`Fin.card_Iio`,
   `Fin.card_Iic`) via `Finset.sum_comm'`.
2. `sum_eq_sum_orderStat` / `sum_sum_eq_sum_sum_orderStat`: for any
   `Y : Fin n → ℝ`, resumming a (possibly two-argument) function of `Y` over
   its own sorting permutation `(Tuple.sort Y)⁻¹` gives the same sum
   expressed in terms of `orderStat Y`. Proved via `Fintype.sum_equiv`.
3. `sum_odd_sq`: `Σₘ₌₀ⁿ⁻¹(2m+1)² = (4n³-n)/3`, proved by induction
   (`Finset.sum_range_succ` + `ring`).
4. **Main result** `cvmAtCorner_d1_eq_classical`: combines
   `cvmAtCorner_c0_computing_formula` at `d=1` (unfolding `pairFactor`/
   `crossFactor` over the singleton `Fin 1` via `Fin.prod_univ_one`) with
   steps 1–3 above and pure algebra (`field_simp`/`ring`) to conclude
   `n · cvmAtCorner (c0 1) X = 1/(12n) + Σᵢ[(2i+1)/(2n) - orderStat Y i]²`
   (0-indexed `i`, matching the 1-indexed textbook `(2i-1)/(2n)`).

**Honest scope.** The theorem is proved in full — no `sorry`. The `n = 0`
case is handled automatically by Lean's junk-value convention for division
(both sides reduce to `0`); the `n > 0` case is the genuine algebraic content
described above. -/
import Mathlib
import SteinGate.OrderStatistics.OrderStatistics
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.GeneralDCvMComputingFormula

open MeasureTheory SteinGate Finset Tuple

namespace SteinGate

/-- **Combinatorial identity.** For a monotone sequence `a : Fin n → ℝ`,
`ΣₖΣₗ max(a k, a l) = Σₘ (2m+1)·a m` (`m` 0-indexed). This is the
double-counting fact underlying the classical CvM rank formula: in a sorted
sequence, `a m` is the maximum of exactly `2m+1` ordered pairs `(k,l)`. -/
theorem sum_max_eq_sum_odd_mul {n : ℕ} (a : Fin n → ℝ) (ha : Monotone a) :
    ∑ k : Fin n, ∑ l : Fin n, max (a k) (a l)
      = ∑ m : Fin n, (2 * (m : ℝ) + 1) * a m := by
  have hmax : ∀ k l : Fin n, max (a k) (a l) = if k ≤ l then a l else a k := by
    intro k l
    by_cases h : k ≤ l
    · simp [h, max_eq_right (ha h)]
    · have hlk : l ≤ k := (not_le.mp h).le
      simp [h, max_eq_left (ha hlk)]
  simp_rw [hmax]
  have hinner : ∀ k : Fin n, ∑ l : Fin n, (if k ≤ l then a l else a k)
      = (∑ l ∈ Finset.univ.filter (fun l => k ≤ l), a l)
        + (∑ l ∈ Finset.univ.filter (fun l => ¬ k ≤ l), a k) := by
    intro k
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => k ≤ l)]
    congr 1
    · apply Finset.sum_congr rfl
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      rw [ite_eq_left hl]
    · apply Finset.sum_congr rfl
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      rw [ite_eq_right hl]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib]
  have hterm2 : ∀ k : Fin n, ∑ _l ∈ Finset.univ.filter (fun l => ¬ k ≤ l), a k
      = (k : ℝ) * a k := by
    intro k
    rw [Finset.sum_const]
    have hcard : (Finset.univ.filter (fun l : Fin n => ¬ k ≤ l)).card = (k : ℕ) := by
      have heq : (Finset.univ.filter (fun l : Fin n => ¬ k ≤ l))
          = Finset.univ.filter (fun l : Fin n => l < k) := by
        apply Finset.filter_congr; intro l _; simp [not_le]
      rw [heq]
      rw [show (Finset.univ.filter (fun l : Fin n => l < k)) = Finset.Iio k from by
        ext l; simp]
      exact Fin.card_Iio k
    rw [hcard]
    simp [nsmul_eq_mul]
  simp_rw [hterm2]
  have hterm1 : ∑ k : Fin n, ∑ l ∈ Finset.univ.filter (fun l => k ≤ l), a l
      = ∑ l : Fin n, ((l:ℝ) + 1) * a l := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun l => Finset.univ.filter (fun k => k ≤ l))]
    · apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_const]
      have hcard : (Finset.univ.filter (fun k : Fin n => k ≤ l)).card = (l : ℕ) + 1 := by
        rw [show (Finset.univ.filter (fun k : Fin n => k ≤ l)) = Finset.Iic l from by
          ext k; simp]
        exact Fin.card_Iic l
      rw [hcard]
      ring
    · intro k l
      simp [Finset.mem_filter]
  rw [hterm1]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- Resumming a single-argument function of `Y` over the sorting permutation
gives the same sum in terms of `orderStat Y`. -/
theorem sum_eq_sum_orderStat {n : ℕ} (Y : Fin n → ℝ) (h : ℝ → ℝ) :
    ∑ i : Fin n, h (Y i) = ∑ k : Fin n, h (orderStat Y k) := by
  have hY : ∀ x : Fin n, Y x = orderStat Y ((Tuple.sort Y)⁻¹ x) := by
    intro x; unfold orderStat; congr 1; simp
  exact Fintype.sum_equiv (Tuple.sort Y)⁻¹ (fun i => h (Y i)) (fun k => h (orderStat Y k))
    (fun x => by rw [← hY x])

/-- Resumming a two-argument function of `Y` over the sorting permutation
(applied to both indices) gives the same double sum in terms of
`orderStat Y`. -/
theorem sum_sum_eq_sum_sum_orderStat {n : ℕ} (Y : Fin n → ℝ) (g : ℝ → ℝ → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, g (Y i) (Y j)
      = ∑ k : Fin n, ∑ l : Fin n, g (orderStat Y k) (orderStat Y l) := by
  have hY : ∀ x : Fin n, Y x = orderStat Y ((Tuple.sort Y)⁻¹ x) := by
    intro x; unfold orderStat; congr 1; simp
  have step1 : ∀ i : Fin n, ∑ j : Fin n, g (Y i) (Y j)
      = ∑ l : Fin n, g (Y i) (orderStat Y l) := by
    intro i
    exact Fintype.sum_equiv (Tuple.sort Y)⁻¹ (fun j => g (Y i) (Y j))
      (fun l => g (Y i) (orderStat Y l)) (fun x => by rw [← hY x])
  simp_rw [step1]
  exact Fintype.sum_equiv (Tuple.sort Y)⁻¹ (fun i => ∑ l : Fin n, g (Y i) (orderStat Y l))
    (fun k => ∑ l : Fin n, g (orderStat Y k) (orderStat Y l)) (fun x => by rw [← hY x])

/-- `Σₘ₌₀ⁿ⁻¹ (2m+1)² = (4n³-n)/3`, the closed form for the sum of squares of
the first `n` odd numbers, needed to match the classical `1/(12n)` constant
against the `(1/3)^1` term of the general-d computing formula. -/
theorem sum_odd_sq (n : ℕ) :
    ∑ m ∈ Finset.range n, ((2 * (m:ℝ) + 1))^2 = (4 * (n:ℝ)^3 - (n:ℝ)) / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **The d=1 regression theorem.** For `n` sample points `Y : Fin n → ℝ` in
`[0,1]`, `n` times the (Lebesgue-measure-form) base-corner general-d CvM
statistic at `d=1` equals the classical rank-based Cramér–von Mises
computing formula, with 0-indexed order statistics (`orderStat Y i`
corresponding to the textbook's 1-indexed `U_(i+1)`, so `2i+1` here matches
the textbook's `2(i+1)-1 = 2i+1`). -/
theorem cvmAtCorner_d1_eq_classical {n : ℕ} (Y : Fin n → ℝ)
    (hY : ∀ i, Y i ∈ Set.Icc (0:ℝ) 1) :
    (n:ℝ) * cvmAtCorner (c0 1) (fun i (_ : Fin 1) => Y i)
      = 1 / (12 * (n:ℝ))
        + ∑ i : Fin n, ((2 * (i:ℝ) + 1) / (2 * (n:ℝ)) - orderStat Y i) ^ 2 := by
  set X : Fin n → Fin 1 → ℝ := fun i (_ : Fin 1) => Y i with hXdef
  have hXcube : InCube X := by
    intro i k; simpa [hXdef] using hY i
  have hcomp := cvmAtCorner_c0_computing_formula X hXcube
  have hpair : ∀ i j : Fin n, pairFactor (X i) (X j) = 1 - max (Y i) (Y j) := by
    intro i j
    unfold pairFactor
    simp [hXdef, Fin.prod_univ_one]
  have hcross : ∀ i : Fin n, crossFactor (X i) = (1 - (Y i)^2) / 2 := by
    intro i
    unfold crossFactor
    simp [hXdef, Fin.prod_univ_one]
  simp_rw [hpair, hcross] at hcomp
  -- Rewrite ΣΣ (1 - max (Yi) (Yj)) = n² - ΣΣ max(Yi,Yj)
  have hA : ∑ i : Fin n, ∑ j : Fin n, (1 - max (Y i) (Y j))
      = (n:ℝ)^2 - ∑ i : Fin n, ∑ j : Fin n, max (Y i) (Y j) := by
    have : ∑ i : Fin n, ∑ j : Fin n, (1 - max (Y i) (Y j))
        = ∑ i : Fin n, ((n:ℝ) - ∑ j : Fin n, max (Y i) (Y j)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_sub_distrib]
      simp
    rw [this]
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const, sq]
  -- Reindex the max-sum via order statistics and apply the combinatorial identity
  have hmono : Monotone (orderStat Y) := Tuple.monotone_sort Y
  have hB : ∑ i : Fin n, ∑ j : Fin n, max (Y i) (Y j)
      = ∑ m : Fin n, (2 * (m:ℝ) + 1) * orderStat Y m := by
    rw [sum_sum_eq_sum_sum_orderStat Y max]
    exact sum_max_eq_sum_odd_mul (orderStat Y) hmono
  -- Reindex the cross-sum via order statistics
  have hC : ∑ i : Fin n, (1 - (Y i)^2) / 2 = ∑ m : Fin n, (1 - (orderStat Y m)^2) / 2 :=
    sum_eq_sum_orderStat Y (fun t => (1 - t^2)/2)
  rw [hA, hB, hC] at hcomp
  by_cases hn : n = 0
  · subst hn; simp
  · have hn0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hoddsq : ∑ m : Fin n, (2 * (m:ℝ) + 1)^2 = (4 * (n:ℝ)^3 - (n:ℝ)) / 3 := by
      rw [Fin.sum_univ_eq_sum_range (fun m => (2 * (m:ℝ) + 1)^2)]
      exact sum_odd_sq n
    have hexpand : ∑ m : Fin n, ((2 * (m:ℝ) + 1) / (2 * (n:ℝ)) - orderStat Y m) ^ 2
        = (1 / (4 * (n:ℝ)^2)) * ∑ m : Fin n, (2 * (m:ℝ) + 1)^2
          - (1 / (n:ℝ)) * ∑ m : Fin n, (2 * (m:ℝ) + 1) * orderStat Y m
          + ∑ m : Fin n, (orderStat Y m)^2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      field_simp
      ring
    rw [hexpand, hoddsq]
    have hcrosssum : ∑ m : Fin n, (1 - (orderStat Y m)^2) / 2
        = ((n:ℝ) - ∑ m : Fin n, (orderStat Y m)^2) / 2 := by
      rw [← Finset.sum_div]
      congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp
    rw [hcrosssum] at hcomp
    rw [hcomp]
    field_simp
    ring

end SteinGate
