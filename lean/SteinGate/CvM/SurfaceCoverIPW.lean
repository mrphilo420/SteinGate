/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-CVM-SURF: inverse-probability-weighted surface cover estimator

This file formalizes the finite-sample inverse-probability-weighted (IPW)
estimator used by the realistic LiDAR detection pilot. For pulse locations
`X_i`, canopy return indicators `R_i ∈ {0,1}`, and canopy detection
probabilities `q_i > 0`, the estimator is

`ipwCover R q = (1 / n) * ∑ i, R i / q i`.

This is the Horvitz–Thompson mean for a sample of emitted pulses. The ratio
form

`ipwCoverRatio R q = (∑ i, R i / q i) / (∑ i, 1 / q i)`

is the corresponding weighted average when the pulse count is not used
explicitly.

## Roadmap

- ✔ `ipwCover` — the IPW mean estimator
- ✔ `ipwCoverRatio` — the ratio form
- ✔ `ipwCover_nonneg` — nonnegativity
- ✔ `ipwCover_eq_mean_of_q_one` — no-detection reduction
- ✔ `ipwCover_one`, `ipwCover_zero` — all-canopy and all-ground identities
- ✔ `ipwCover_add` — additivity in the return indicators
- ✔ `ipwCover_le_inv_qmin` — boundedness under a positive detection floor
- ✔ `ipwCoverRatio_nonneg`, `ipwCoverRatio_le_one` — unit-interval bounds
- ⏳ design-based unbiasedness and consistency
- ⏳ variance estimation / confidence intervals
- ⏳ integration with the surface CvM and local scan
-/

import Mathlib

open scoped BigOperators

namespace SteinGate

/-- The inverse-probability-weighted cover estimator:
    `ipwCover R q = (1 / n) * ∑ i, R i / q i`.

    `R i` is the canopy return indicator at pulse `i`; `q i` is the canopy
    detection probability. The definition is total; the statistical
    interpretation requires `q i > 0`. -/
noncomputable def ipwCover {n : ℕ} (R q : Fin n → ℝ) : ℝ :=
  (∑ i, R i / q i) / n

/-- The ratio form of the IPW cover estimator:
    `(∑ i, R i / q i) / (∑ i, 1 / q i)`. This is the weighted average of the
    return indicators with weights `1 / q i`. -/
noncomputable def ipwCoverRatio {n : ℕ} (R q : Fin n → ℝ) : ℝ :=
  (∑ i, R i / q i) / (∑ i, 1 / q i)

/-- The IPW mean estimator is nonnegative for nonnegative return indicators and
    positive detection probabilities. -/
lemma ipwCover_nonneg {n : ℕ} {R q : Fin n → ℝ}
    (hR : ∀ i, 0 ≤ R i) (hq : ∀ i, 0 < q i) :
    0 ≤ ipwCover R q := by
  unfold ipwCover
  apply div_nonneg
  · exact Finset.sum_nonneg (fun i _ => div_nonneg (hR i) (le_of_lt (hq i)))
  · positivity

/-- With no detection adjustment (`q ≡ 1`), the IPW estimator is the sample
    mean of the return indicators. -/
lemma ipwCover_eq_mean_of_q_one {n : ℕ} (R : Fin n → ℝ) :
    ipwCover R (fun _ => (1 : ℝ)) = (∑ i, R i) / n := by
  simp [ipwCover]

/-- All-canopy identity: if every return indicator is one, the estimator is the
    average inverse detection probability. -/
lemma ipwCover_one {n : ℕ} (q : Fin n → ℝ) :
    ipwCover (fun _ => (1 : ℝ)) q = (∑ i, 1 / q i) / n := by
  rfl

/-- All-ground identity: if every return indicator is zero, the estimator is
    zero. -/
lemma ipwCover_zero {n : ℕ} (q : Fin n → ℝ) :
    ipwCover (fun _ => (0 : ℝ)) q = 0 := by
  simp [ipwCover]

/-- The IPW estimator is additive in the return indicators. -/
lemma ipwCover_add {n : ℕ} (R S q : Fin n → ℝ) :
    ipwCover (fun i => R i + S i) q = ipwCover R q + ipwCover S q := by
  unfold ipwCover
  rw [← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- If the return indicators are at most one and the detection probabilities are
    bounded below by `qmin > 0`, the IPW mean is at most `1 / qmin`. -/
lemma ipwCover_le_inv_qmin {n : ℕ} {R q : Fin n → ℝ} {qmin : ℝ}
    (hn : 0 < n) (hR : ∀ i, R i ≤ 1) (hq : ∀ i, qmin ≤ q i) (hq0 : 0 < qmin) :
    ipwCover R q ≤ 1 / qmin := by
  unfold ipwCover
  have hterm : ∀ i, R i / q i ≤ 1 / qmin := by
    intro i
    have hqi : 0 < q i := lt_of_lt_of_le hq0 (hq i)
    calc
      R i / q i ≤ 1 / q i := div_le_div_of_nonneg_right (hR i) (le_of_lt hqi)
      _ ≤ 1 / qmin := one_div_le_one_div_of_le hq0 (hq i)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  calc
    (∑ i, R i / q i) / n ≤ (∑ i, (1 / qmin)) / n := by
      apply div_le_div_of_nonneg_right
      · exact Finset.sum_le_sum (fun i _ => hterm i)
      · positivity
    _ = (n * (1 / qmin)) / n := by
      simp [Finset.sum_const, Finset.card_univ]
    _ = 1 / qmin := by field_simp [hn']

/-- With no detection adjustment (`q ≡ 1`), the ratio estimator is the sample
    mean of the return indicators. -/
lemma ipwCoverRatio_eq_mean_of_q_one {n : ℕ} (R : Fin n → ℝ) :
    ipwCoverRatio R (fun _ => (1 : ℝ)) = (∑ i, R i) / n := by
  unfold ipwCoverRatio
  simp

/-- The ratio estimator is nonnegative for nonnegative return indicators and
    positive detection probabilities. -/
lemma ipwCoverRatio_nonneg {n : ℕ} {R q : Fin n → ℝ}
    (hR : ∀ i, 0 ≤ R i) (hq : ∀ i, 0 < q i) :
    0 ≤ ipwCoverRatio R q := by
  unfold ipwCoverRatio
  apply div_nonneg
  · exact Finset.sum_nonneg (fun i _ => div_nonneg (hR i) (le_of_lt (hq i)))
  · exact Finset.sum_nonneg (fun i _ => le_of_lt (one_div_pos.2 (hq i)))

/-- The ratio estimator is at most one when the return indicators are at most
    one and the detection probabilities are positive. -/
lemma ipwCoverRatio_le_one {n : ℕ} {R q : Fin n → ℝ}
    (hn : 0 < n) (hR1 : ∀ i, R i ≤ 1) (hq : ∀ i, 0 < q i) :
    ipwCoverRatio R q ≤ 1 := by
  unfold ipwCoverRatio
  have hden : 0 < ∑ i, 1 / q i :=
    Finset.sum_pos (fun i _ => one_div_pos.2 (hq i))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [div_le_one hden]
  apply Finset.sum_le_sum
  intro i _
  exact div_le_div_of_nonneg_right (hR1 i) (le_of_lt (hq i))

/-- The ratio estimator lies in the unit interval for binary return indicators. -/
lemma ipwCoverRatio_mem_unit {n : ℕ} {R q : Fin n → ℝ}
    (hn : 0 < n) (hR0 : ∀ i, 0 ≤ R i) (hR1 : ∀ i, R i ≤ 1)
    (hq : ∀ i, 0 < q i) :
    0 ≤ ipwCoverRatio R q ∧ ipwCoverRatio R q ≤ 1 :=
  ⟨ipwCoverRatio_nonneg hR0 hq, ipwCoverRatio_le_one hn hR1 hq⟩

end SteinGate
