/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# `pairFactorAvg` as a region-conditioned multivariate polynomial, n=2 stepping stone

Plan-id: SB-SAC-B6 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** First building block toward the general-`n` `hAtomless` obligation
(flagged throughout `ToroidalShiftBootstrap.lean`/`ToroidalShiftRegionDecomposition.lean`
as "not started"). Unlike `crossFactorGen`, `pairFactorGen c a b = ∏ₖ (1 -
max (reflectCoord c a k) (reflectCoord c b k))` genuinely involves `max`, so
it is piecewise polynomial in `(a, b)`, not polynomial. This file identifies
the region structure of that piecewise-ness and transcribes `pairFactorAvg`
to an honest `MvPolynomial` **on each region**, then shows non-degeneracy
region-by-region — the direct analogue of `CrossFactorAvgPolynomial.lean`,
one level up in `n`.

**The region structure.** For fixed `k`, `max (reflectCoord c a k)
(reflectCoord c b k)` selects `reflectCoord c a k` or `reflectCoord c b k`
depending on which of `a k, b k` is larger — call this the "wrap pattern"
`w k := decide (b k ≤ a k)` (mirroring the toroidal-shift files' `wrapPattern`
naming, though the region here comes from `max` not `Int.fract`). The key
algebraic fact (`reflectCoord_max_eq`): the *selection* between the `a`-side
and `b`-side polynomial is `xor w c`, i.e. it flips with the corner `c`, but
the **region boundary itself** (`w`, determined by `sign (a k - b k)`) is
*corner-independent* — the same `2^d` regions work uniformly for all `2^d`
corners simultaneously. This is what makes a single per-`w` (not per-`(w,c)`)
polynomial transcription possible.

**Proof route.**
1. `reflectCoordPolyPair c w k`: the region-`w` polynomial for
   `max (reflectCoord c a k) (reflectCoord c b k)`, on `MvPolynomial (Fin d ⊕
   Fin d) ℝ` (`Sum.inl` for `a`, `Sum.inr` for `b`) — selects the `b`-side
   `reflectCoordPoly` when `w k = c k`, else the `a`-side, matching
   `reflectCoord_max_eq`.
2. `pairFactorGenPoly c w`, `pairFactorAvgPoly w`: assembled exactly as
   `crossFactorGenPoly`/`crossFactorAvgPoly` were, just with the extra `w`
   parameter and the two-variable-group index.
3. `eval_pairFactorAvgPoly`: faithfulness, **given** `w` is the actual sign
   pattern of the evaluation point `(a, b)` (`∀ k, w k = true ↔ b k ≤ a k`).
4. **Non-constancy, uniformly across all `2^d` regions `w`.** The witness
   family `a_t k = if w k then t else 0`, `b_t k = if w k then 0 else t`
   (for `t ≥ 0`) genuinely lies in region `w` for any `t > 0`, and
   `pairFactorGen c a_t b_t` reduces to a formula depending only on `c`, not
   `w`: `(1-t)^d` at the all-`false` corner, `0` elsewhere
   (`pairFactorGen_witness`) — so `pairFactorAvg a_t b_t = (1-t)^d / 2^d`,
   *independent of `w`*. At `t = 1`: value `0`. At `t = 1/2`: value `1/4^d`.
   These differ for `d > 0`, giving non-constancy of `pairFactorAvgPoly w` on
   every region `w` simultaneously (`pairFactorAvgPoly_not_const`).

**What this file does NOT establish.** The measure-theoretic nullity result
(`mvPolynomial_ae_ne_zero_of_ne_zero_measure_fintype` applied per region,
region-union argument, product-measure transport) and the wiring into
`hAtomless` for `n = 2` — the direct analogues of
`ToroidalShiftRegionDecomposition.lean`'s Stages 4–7, not yet done. Nor does
it address `n ≥ 3` (more point-pairs, though the same per-pair region
structure should generalize pair-by-pair). -/
import SteinGate.CvM.GeneralDCvMGeneralCorner
import SteinGate.CvM.GeneralDCvMOmegaBarComputingFormula
import SteinGate.Spatial.MvPolynomialMeasureZero

open MeasureTheory MvPolynomial SteinGate

namespace SteinGate

/-! ### The region structure of `max (reflectCoord c a k) (reflectCoord c b k)` -/

/-- **The `max`-selection identity.** `w k = true` means `b k ≤ a k`. The
`max` picks the `b`-side `reflectCoord` when `w k = c k`, else the `a`-side —
i.e. the selection flips with the corner `c`, but the region boundary `w`
(determined purely by `sign (a k - b k)`) does not. -/
theorem reflectCoord_max_eq {d : ℕ} (c : Corner d) (a b : Fin d → ℝ) (k : Fin d)
    (w : Fin d → Bool) (hw : w k = true ↔ b k ≤ a k) :
    max (reflectCoord c a k) (reflectCoord c b k)
      = if (w k) = (c k) then reflectCoord c b k else reflectCoord c a k := by
  unfold reflectCoord
  by_cases hc : c k
  · by_cases hwk : w k
    · have hba : b k ≤ a k := hw.mp hwk
      rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left (by rw [hc, hwk])]
      exact max_eq_right (by linarith)
    · have hab : a k < b k := by
        rcases lt_or_ge (a k) (b k) with h | h
        · exact h
        · exact absurd (hw.mpr h) (by simp [hwk])
      rw [ite_eq_left hc, ite_eq_left hc, ite_eq_right (by simp [hc, hwk])]
      exact max_eq_left (by linarith)
  · by_cases hwk : w k
    · have hba : b k ≤ a k := hw.mp hwk
      rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right (by simp [hc, hwk])]
      exact max_eq_left hba
    · have hab : a k < b k := by
        rcases lt_or_ge (a k) (b k) with h | h
        · exact h
        · exact absurd (hw.mpr h) (by simp [hwk])
      rw [ite_eq_right hc, ite_eq_right hc, ite_eq_left (by simp [hc, hwk])]
      exact max_eq_right (le_of_lt hab)

/-! ### Polynomial transcription

Variables of type `Fin d ⊕ Fin d`: `Sum.inl k` for `a_k`, `Sum.inr k` for `b_k`. -/

/-- The region-`w` polynomial for `max (reflectCoord c a k) (reflectCoord c b k)`. -/
noncomputable def reflectCoordPolyPair {d : ℕ} (c : Corner d) (w : Fin d → Bool) (k : Fin d) :
    MvPolynomial (Fin d ⊕ Fin d) ℝ :=
  if (w k) = (c k)
  then (if c k then 1 - X (Sum.inr k) else X (Sum.inr k))
  else (if c k then 1 - X (Sum.inl k) else X (Sum.inl k))

/-- The region-`w` polynomial transcription of `pairFactorGen c`. -/
noncomputable def pairFactorGenPoly {d : ℕ} (c : Corner d) (w : Fin d → Bool) :
    MvPolynomial (Fin d ⊕ Fin d) ℝ :=
  ∏ k : Fin d, (1 - reflectCoordPolyPair c w k)

/-- The region-`w` polynomial transcription of `pairFactorAvg`. -/
noncomputable def pairFactorAvgPoly {d : ℕ} (w : Fin d → Bool) : MvPolynomial (Fin d ⊕ Fin d) ℝ :=
  C (1 / (2:ℝ) ^ d) * ∑ c : Corner d, pairFactorGenPoly c w

theorem eval_reflectCoordPolyPair {d : ℕ} (c : Corner d) (w : Fin d → Bool) (a b : Fin d → ℝ)
    (k : Fin d) (hw : w k = true ↔ b k ≤ a k) :
    eval (Sum.elim a b) (reflectCoordPolyPair c w k)
      = max (reflectCoord c a k) (reflectCoord c b k) := by
  rw [reflectCoord_max_eq c a b k w hw]
  unfold reflectCoordPolyPair reflectCoord
  by_cases hcw : w k = c k
  · rw [ite_eq_left hcw, ite_eq_left hcw]
    by_cases hc : c k <;> simp [hc]
  · rw [ite_eq_right hcw, ite_eq_right hcw]
    by_cases hc : c k <;> simp [hc]

theorem eval_pairFactorGenPoly {d : ℕ} (c : Corner d) (w : Fin d → Bool) (a b : Fin d → ℝ)
    (hw : ∀ k, w k = true ↔ b k ≤ a k) :
    eval (Sum.elim a b) (pairFactorGenPoly c w) = pairFactorGen c a b := by
  unfold pairFactorGenPoly pairFactorGen
  rw [eval_prod]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [eval_sub, map_one, eval_reflectCoordPolyPair c w a b k (hw k)]

theorem eval_pairFactorAvgPoly {d : ℕ} (w : Fin d → Bool) (a b : Fin d → ℝ)
    (hw : ∀ k, w k = true ↔ b k ≤ a k) :
    eval (Sum.elim a b) (pairFactorAvgPoly w) = pairFactorAvg a b := by
  unfold pairFactorAvgPoly pairFactorAvg
  rw [eval_mul, eval_C, eval_sum, Finset.sum_congr rfl (fun c _ => eval_pairFactorGenPoly c w a b hw)]
  ring

/-! ### Non-constancy, uniformly across all `2^d` regions

The witness family `a_t k = if w k then t else 0`, `b_t k = if w k then 0
else t` (`t ≥ 0`): genuinely lies in region `w` for `t > 0`, and
`pairFactorGen c a_t b_t` reduces to a `w`-independent formula. -/

/-- `pairFactorGen c a_t b_t` depends only on `c`, not `w`: it's `(1-t)^d` at
the all-`false` corner and `0` elsewhere. -/
theorem pairFactorGen_witness {d : ℕ} (c : Corner d) (w : Fin d → Bool) (t : ℝ) (ht0 : 0 ≤ t) :
    pairFactorGen c (fun k => if w k then t else 0) (fun k => if w k then 0 else t)
      = if (∀ k, c k = false) then (1 - t) ^ d else 0 := by
  unfold pairFactorGen reflectCoord
  by_cases hc : ∀ k, c k = false
  · rw [ite_eq_left hc]
    rw [show (1 - t) ^ d = ∏ _k : Fin d, (1 - t) from by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
    apply Finset.prod_congr rfl
    intro k _
    rw [hc k]
    simp only [Bool.false_eq_true, ite_false]
    by_cases hwk : w k <;> simp only [hwk, ite_true] <;>
      rw [max_def] <;> split_ifs <;> linarith
  · rw [ite_eq_right hc]
    push Not at hc
    obtain ⟨k0, hk0⟩ := hc
    have hk0' : c k0 = true := by
      rcases hb : c k0 with _ | _
      · exact absurd hb hk0
      · rfl
    apply Finset.prod_eq_zero (Finset.mem_univ k0)
    rw [hk0']
    simp only [ite_true]
    by_cases hwk : w k0 <;> simp only [hwk, ite_true] <;>
      rw [max_def] <;> split_ifs <;> linarith

/-- `pairFactorAvg a_t b_t = (1-t)^d / 2^d`, independent of `w`. -/
theorem pairFactorAvg_witness {d : ℕ} (w : Fin d → Bool) (t : ℝ) (ht0 : 0 ≤ t) :
    pairFactorAvg (fun k => if w k then t else 0) (fun k => if w k then 0 else t)
      = (1 - t) ^ d / 2 ^ d := by
  unfold pairFactorAvg
  congr 1
  rw [Finset.sum_eq_single (fun _ : Fin d => false)]
  · rw [pairFactorGen_witness (fun _ => false) w t ht0]
    simp
  · intro c _ hc
    rw [pairFactorGen_witness c w t ht0]
    rw [ite_eq_right]
    intro hall
    exact hc (funext hall)
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem pairFactorAvg_witness_one {d : ℕ} (hd : 0 < d) (w : Fin d → Bool) :
    pairFactorAvg (fun k => if w k then (1:ℝ) else 0) (fun k => if w k then 0 else 1) = 0 := by
  rw [pairFactorAvg_witness w 1 (by norm_num)]
  rw [show (1:ℝ) - 1 = 0 from by norm_num, zero_pow hd.ne', zero_div]

theorem pairFactorAvg_witness_half {d : ℕ} (w : Fin d → Bool) :
    pairFactorAvg (fun k => if w k then (1/2:ℝ) else 0) (fun k => if w k then 0 else 1/2)
      = 1 / 4 ^ d := by
  rw [pairFactorAvg_witness w (1/2) (by norm_num)]
  rw [show (1:ℝ) - 1/2 = 1/2 from by norm_num, div_pow, one_pow, div_div, ← mul_pow]
  norm_num

/-- The witness points at `t = 1` and `t = 1/2` both genuinely lie in region
`w`: `w k = true ↔ b_t k ≤ a_t k` for any `t > 0`. -/
theorem wrapPattern_witness {d : ℕ} (w : Fin d → Bool) {t : ℝ} (ht : 0 < t) (k : Fin d) :
    w k = true ↔ (fun k => if w k then (0:ℝ) else t) k ≤ (fun k => if w k then t else 0) k := by
  by_cases hwk : w k <;> simp [hwk, ht, le_of_lt ht]

/-- **`pairFactorAvgPoly w` is non-constant, for every region `w` simultaneously
(`d > 0`).** Two witness points inside region `w` — `t = 1` giving `0`,
`t = 1/2` giving `1/4^d` — evaluate `pairFactorAvgPoly w` to different values. -/
theorem pairFactorAvgPoly_not_const {d : ℕ} (hd : 0 < d) (w : Fin d → Bool) (K : ℝ) :
    pairFactorAvgPoly (d := d) w ≠ C K := by
  intro h
  have heval1 : eval (Sum.elim (fun k => if w k then (1:ℝ) else 0) (fun k => if w k then 0 else 1))
      (pairFactorAvgPoly w) = K := by rw [h]; simp
  have heval2 : eval (Sum.elim (fun k => if w k then (1/2:ℝ) else 0) (fun k => if w k then 0 else 1/2))
      (pairFactorAvgPoly w) = K := by rw [h]; simp
  rw [eval_pairFactorAvgPoly w _ _ (fun k => wrapPattern_witness w (by norm_num) k)] at heval1
  rw [eval_pairFactorAvgPoly w _ _ (fun k => wrapPattern_witness w (by norm_num) k)] at heval2
  rw [pairFactorAvg_witness_one hd w] at heval1
  rw [pairFactorAvg_witness_half w] at heval2
  rw [← heval1] at heval2
  have : (1:ℝ) / 4 ^ d ≠ 0 := by positivity
  exact this heval2

/-- Corollary: `pairFactorAvgPoly w - C K ≠ 0` for any `K`, `d > 0`, and region `w`. -/
theorem pairFactorAvgPoly_sub_C_ne_zero {d : ℕ} (hd : 0 < d) (w : Fin d → Bool) (K : ℝ) :
    pairFactorAvgPoly (d := d) w - C K ≠ 0 := by
  intro h
  exact pairFactorAvgPoly_not_const hd w K (sub_eq_zero.mp h)

/-! ### Mechanical (hw-free) evaluation facts

The facts above (`eval_pairFactorAvgPoly`) connect `pairFactorAvgPoly w`'s
evaluation to the *real* `pairFactorAvg` function, but only when the
evaluation point genuinely realizes wrap pattern `w` (`hw`). For the n=2
region-decomposition's algebraic non-degeneracy witnesses, we instead need
to evaluate `pairFactorAvgPoly w` **mechanically** — via its own
`reflectCoordPolyPair` if-then-else structure, with no dependence on
`max`/`reflectCoord`'s real semantics or on the evaluation point actually
lying in region `w`. This is well-defined and computable for *any* point,
regardless of `w`-realism, which is exactly the extra freedom needed when
juggling several independent wrap-pattern parameters at once. -/

/-- `pairFactorGenPoly c w`'s mechanical eval at `(if w then z else 0, if w
then 0 else z)`, for ANY real `z : Fin d → ℝ` (no sign constraint, no `hw`).
Reduces to a `w`-independent formula by unfolding `reflectCoordPolyPair`
directly. -/
theorem pairFactorGenPoly_mechanical_witness {d : ℕ} (c : Corner d) (w : Fin d → Bool)
    (z : Fin d → ℝ) :
    eval (Sum.elim (fun k => if w k then z k else 0) (fun k => if w k then 0 else z k))
      (pairFactorGenPoly c w)
      = if (∀ k, c k = false) then ∏ k, (1 - z k) else 0 := by
  unfold pairFactorGenPoly
  rw [eval_prod]
  by_cases hc : ∀ k, c k = false
  · rw [ite_eq_left hc]
    apply Finset.prod_congr rfl
    intro k _
    rw [eval_sub, map_one]
    unfold reflectCoordPolyPair
    rw [hc k]
    by_cases hwk : w k <;> simp [hwk, eval_X]
  · rw [ite_eq_right hc]
    push Not at hc
    obtain ⟨k0, hk0⟩ := hc
    have hk0' : c k0 = true := by
      rcases hb : c k0 with _ | _
      · exact absurd hb hk0
      · rfl
    apply Finset.prod_eq_zero (Finset.mem_univ k0)
    rw [eval_sub, map_one]
    unfold reflectCoordPolyPair
    rw [hk0']
    by_cases hwk : w k0 <;> simp [hwk, eval_X]

/-- `pairFactorAvgPoly w`'s mechanical eval, summed over corners: `(∏ₖ (1 -
z k)) / 2^d`, for any real `z`, independent of `w`. -/
theorem pairFactorAvgPoly_mechanical_witness {d : ℕ} (w : Fin d → Bool) (z : Fin d → ℝ) :
    eval (Sum.elim (fun k => if w k then z k else 0) (fun k => if w k then 0 else z k))
      (pairFactorAvgPoly w) = (∏ k, (1 - z k)) / 2 ^ d := by
  unfold pairFactorAvgPoly
  rw [eval_mul, eval_C, eval_sum,
    Finset.sum_eq_single (fun _ : Fin d => false)]
  · rw [pairFactorGenPoly_mechanical_witness (fun _ => false) w z]
    simp; ring
  · intro c _ hc
    rw [pairFactorGenPoly_mechanical_witness c w z]
    rw [ite_eq_right]
    intro hall
    exact hc (funext hall)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `pairFactorGenPoly c w`'s mechanical eval at the diagonal `(z,z)`, for
ANY `w`, equals the real `pairFactorGen c z z` — since `a = b` makes the
a-side/b-side selection irrelevant regardless of `w`. -/
theorem pairFactorGenPoly_diagonal_witness {d : ℕ} (c : Corner d) (w : Fin d → Bool)
    (z : Fin d → ℝ) :
    eval (Sum.elim z z) (pairFactorGenPoly c w) = pairFactorGen c z z := by
  unfold pairFactorGenPoly pairFactorGen reflectCoord
  rw [eval_prod]
  apply Finset.prod_congr rfl
  intro k _
  rw [eval_sub, map_one]
  unfold reflectCoordPolyPair
  rcases Bool.eq_false_or_eq_true (w k) with hw | hw <;>
    rcases Bool.eq_false_or_eq_true (c k) with hc | hc <;> simp [hw, hc, eval_X]

/-- `pairFactorAvgPoly w`'s mechanical eval at the diagonal `(z,z)` is
`1/2^d`, for ANY `w` (via `pairFactorAvg_diag`). -/
theorem pairFactorAvgPoly_diagonal_witness {d : ℕ} (w : Fin d → Bool) (z : Fin d → ℝ) :
    eval (Sum.elim z z) (pairFactorAvgPoly w) = 1 / 2 ^ d := by
  unfold pairFactorAvgPoly
  rw [eval_mul, eval_C, eval_sum,
    Finset.sum_congr rfl (fun c _ => pairFactorGenPoly_diagonal_witness c w z)]
  have h := pairFactorAvg_diag z
  unfold pairFactorAvg at h
  rw [show (1:ℝ) / 2 ^ d * (∑ c, pairFactorGen c z z) = (∑ c, pairFactorGen c z z) / 2 ^ d
    from by ring]
  exact h

end SteinGate
