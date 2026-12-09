/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# The Föllmer/Dobrushin resolvent fixed-point identity, and the unclipped iteration

**Topic.** `RioMixingCovariance/DobrushinDecay.lean` introduces Föllmer's Neumann-series
resolvent `D = Σₙ γⁿ` (`Dsum γ`, `Cpow γ n`) as the `ℝ≥0∞`-valued object whose column sums are
bounded by `(1-β)⁻¹` and which decays exponentially at the Dobrushin rate.
`Coupling/FoellmerCountable.lean` runs Föllmer's Lemma 2.3 induction, whose one-site target
vector is `targetVecE C b a := aC + b`. The present file supplies the missing *algebraic*
statement linking the two: the resolvent satisfies the fixed-point (resolvent) identity
`D = 1 + D·γ`, i.e. `Dsum γ i j = δᵢⱼ + Σ'ₖ Dsum γ i k * γ k j`.

**Why it matters.** The identity says the resolvent-weighted vector
`j ↦ Σ'ᵢ bᵢ · Dsum γ i j` is a fixed point of Föllmer's one-site update `a ↦ aC + b`
(`targetVecE_target`) — precisely the object Föllmer's Lemma 2.3 clipped induction aims at, and
the fixed point on which the *unclipped* iteration of `targetVecE` from `a = 0` lands. Read as a
limit, the identity is the `n → ∞` shadow of the recursion `Cpow γ (n+1) = Cpow γ n · γ`:
iterating `a ↦ aC + b` from `a = 0` produces the partial Neumann series
`Σ'ᵢ bᵢ · (Σ_{m<n} Cpow γ m i j)`, whose monotone supremum is `Σ'ᵢ bᵢ · Dsum γ i j`
(`iSup_iterTargetVecE`). Its proof is `tsum` bookkeeping (split at `n = 0`, then Tonelli:
`ENNReal.tsum_comm`).

**Roadmap.**
- ✔ `Dsum_eq_ite_add` — the resolvent identity `D = 1 + D·γ` (no summability hypothesis:
  `ℝ≥0∞`-valued `tsum`s always exist, so this is unconditional).
- ✔ `targetVecE_target` — the corollary that the `Dsum`-weighted `b` is a fixed point of
  Föllmer's update `targetVecE C b`, consuming `Dsum_eq_ite_add`.
- ✔ `iterTargetVecE_eq` — the `n`-th unclipped iterate of `a ↦ aC + b` from `a = 0` is the
  `n`-th partial Neumann series `Σ'ᵢ ofReal (b i) · Σ_{m<n} Cpow (ofReal ∘ C) m i j`.
- ✔ `iSup_iterTargetVecE` — that iteration converges (monotone supremum) to
  `fun j => Σ'ᵢ ofReal (b i) · Dsum (ofReal ∘ C) i j`. Auxiliary order/topology lemmas:
  `iSup_add_of_monotone`, `Finset_iSup_sum_of_monotone`, `mul_iSup_nat_of_monotone`.
- ✗ The clipped (`updateOnE`) iteration and the covariance corollary: deliberately out of scope
  here; they belong to the Föllmer-estimate layer, not to this resolvent-algebra file.
-/

import SteinGate.Coupling.FoellmerCountable
import SteinGate.RioMixingCovariance.DobrushinDecay

namespace SteinGate

open scoped ENNReal

noncomputable section

-- The resolvent identity is stated with `if i = j then 1 else 0` (the identity kernel `Cpow γ 0`),
-- which needs a decidability instance for the site equality; classical decidability is the
-- intended one here (this is the Mathlib idiom `attribute [local instance] Classical.dec`).
attribute [local instance] Classical.dec

variable {L : Type*}

/-! ## The resolvent fixed-point identity -/

/-- **The resolvent (Neumann-series) fixed-point identity**: `D = 1 + D · γ`.

`Dsum γ i j = δᵢⱼ + Σ'ₖ Dsum γ i k * γ k j`. Unconditional in `ℝ≥0∞` (every `tsum` of
`ℝ≥0∞`-valued terms exists), so no summability/Dobrushin hypothesis is needed.

*Proof route.* Split `Σ'ₙ Cpow γ n i j` at `n = 0` (`tsum_eq_zero_add'`, available since all
`ℝ≥0∞`-sums are summable); the tail is `Σ'ₙ Σ'ₖ Cpow γ n i k * γ k j` by the recursion
`Cpow γ (n+1) = Cpow γ n · γ` (definitional); Tonelli (`ENNReal.tsum_comm`) swaps the two
`tsum`s and `ENNReal.tsum_mul_right` pulls the constant `γ k j` out of the inner sum. -/
theorem Dsum_eq_ite_add (γ : L → L → ℝ≥0∞) (i j : L) :
    Dsum γ i j = (if i = j then 1 else 0) + ∑' k, Dsum γ i k * γ k j := by
  have hsplit : Dsum γ i j = Cpow γ 0 i j + ∑' n, Cpow γ (n + 1) i j := by
    unfold Dsum
    exact tsum_eq_zero_add' (f := fun n => Cpow γ n i j) ENNReal.summable
  rw [hsplit, show Cpow γ 0 i j = (if i = j then 1 else 0) from rfl]
  congr 1
  calc ∑' n, Cpow γ (n + 1) i j
      = ∑' n, ∑' k, Cpow γ n i k * γ k j :=
        tsum_congr fun n => rfl
    _ = ∑' k, ∑' n, Cpow γ n i k * γ k j := ENNReal.tsum_comm
    _ = ∑' k, (∑' n, Cpow γ n i k) * γ k j :=
        tsum_congr fun k => ENNReal.tsum_mul_right
    _ = ∑' k, Dsum γ i k * γ k j := rfl

/-- **The Föllmer target vector `aC + b` is a fixed point of its own update.** With
`a j := Σ'ᵢ ofReal (b i) · Dsum γ i j` and `γ = ofReal ∘ C`, one has `targetVecE C b a = a`.

This is the direct consumer of `Dsum_eq_ite_add`: expanding `a` in `aC + b` and applying the
resolvent identity to `Dsum γ i j = δᵢⱼ + Σ'ₖ Dsum γ i k * γ k j` reproduces `a` exactly, the two
`tsum`s being swapped by Tonelli. Equivalently: the resolvent-weighted `b` is self-consistent
under Föllmer's one-site update, so the limit vector of `iSup_iterTargetVecE` is a genuine fixed
point of that update. -/
theorem targetVecE_target (C : L → L → ℝ) (b : L → ℝ) (γ : L → L → ℝ≥0∞)
    (hγ : ∀ x y, γ x y = ENNReal.ofReal (C x y)) :
    targetVecE C b (fun j => ∑' i, ENNReal.ofReal (b i) * Dsum γ i j)
      = fun j => ∑' i, ENNReal.ofReal (b i) * Dsum γ i j := by
  funext j
  simp only [targetVecE, ← hγ]
  have hone : ∀ i, ENNReal.ofReal (b i) * Dsum γ i j
      = ENNReal.ofReal (b i) * (if i = j then 1 else 0)
        + ENNReal.ofReal (b i) * ∑' k, Dsum γ i k * γ k j := by
    intro i
    rw [Dsum_eq_ite_add γ i j, mul_add]
  have hdiag : ∑' i, ENNReal.ofReal (b i) * (if i = j then 1 else 0) = ENNReal.ofReal (b j) := by
    rw [tsum_eq_single j (fun i hi => by simp [hi])]
    simp
  have key : ∑' i, ENNReal.ofReal (b i) * Dsum γ i j
      = (∑' k, (∑' i, ENNReal.ofReal (b i) * Dsum γ i k) * γ k j) + ENNReal.ofReal (b j) := by
    calc ∑' i, ENNReal.ofReal (b i) * Dsum γ i j
        = ∑' i, (ENNReal.ofReal (b i) * (if i = j then 1 else 0)
            + ENNReal.ofReal (b i) * ∑' k, Dsum γ i k * γ k j) := by simp_rw [hone]
      _ = (∑' i, ENNReal.ofReal (b i) * (if i = j then 1 else 0))
            + ∑' i, ENNReal.ofReal (b i) * ∑' k, Dsum γ i k * γ k j := ENNReal.tsum_add
      _ = ENNReal.ofReal (b j)
            + ∑' k, (∑' i, ENNReal.ofReal (b i) * Dsum γ i k) * γ k j := by
          rw [hdiag]
          congr 1
          simp_rw [← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun k => ?_
          rw [← ENNReal.tsum_mul_right]
          exact tsum_congr fun i => (mul_assoc _ _ _).symm
      _ = (∑' k, (∑' i, ENNReal.ofReal (b i) * Dsum γ i k) * γ k j) + ENNReal.ofReal (b j) :=
          add_comm _ _
  exact key.symm

/-! ## The unclipped iteration of `targetVecE`

`Coupling/FoellmerCountable.lean` runs Föllmer's Lemma 2.3 as a *clipped* finite induction
(`updateOnE`, `min` against the fixed target `targetVecE C b a`), because the induction must stop
at a finite `Finset` of sites. The present section records the complementary *unclipped* fact for
the affine map `a ↦ aC + b` itself: iterating it from `a = 0` produces the partial Neumann series
`a n j = Σ'ᵢ ofReal (b i) · Σ_{m<n} Cpow (ofReal ∘ C) m i j`, whose monotone supremum is
`Σ'ᵢ ofReal (b i) · Dsum (ofReal ∘ C) i j` — the fixed point of the update established in
`targetVecE_target`. -/

section Iteration

open Filter

/-- A monotone pair of `ℝ≥0∞`-valued sequences distributes over addition at the level of suprema:
`(⨆ n, u n) + (⨆ n, v n) = ⨆ n, (u n + v n)`. Both sides are limits of `n ↦ u n + v n` in the
Hausdorff order topology of `ℝ≥0∞`: the left by continuity of addition applied to
`tendsto_atTop_iSup hu`, `tendsto_atTop_iSup hv`, the right by `tendsto_atTop_iSup` for the
monotone family `n ↦ u n + v n`; limits are unique. (The easy inequality
`⨆ n, (u n + v n) ≤ (⨆ n, u n) + (⨆ n, v n)` is `iSup_add_le`; it is the other one that needs
monotonicity.) -/
theorem iSup_add_of_monotone {u v : ℕ → ℝ≥0∞} (hu : Monotone u) (hv : Monotone v) :
    (⨆ n, u n) + (⨆ n, v n) = ⨆ n, (u n + v n) :=
  tendsto_nhds_unique ((tendsto_atTop_iSup hu).add (tendsto_atTop_iSup hv))
    (tendsto_atTop_iSup (hu.add hv))

/-- **Finite sums commute with monotone suprema**: for a finite `F` and a family `g n i` that is
monotone in `n` for every `i`, `⨆ n, Σ_{i∈F} g n i = Σ_{i∈F} ⨆ n, g n i`. -/
theorem Finset_iSup_sum_of_monotone {ι : Type*} (F : Finset ι) {g : ℕ → ι → ℝ≥0∞}
    (hg : ∀ i, Monotone fun n => g n i) :
    (⨆ n, ∑ i ∈ F, g n i) = ∑ i ∈ F, ⨆ n, g n i := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
      have hmon : Monotone fun n => ∑ i ∈ F, g n i :=
        fun n m hnm => Finset.sum_le_sum fun i _ => hg i hnm
      simp only [Finset.sum_insert ha, ← ih]
      exact (iSup_add_of_monotone (hg a) hmon).symm

/-- A finite constant `c ≠ ⊤` commutes with a monotone supremum of a sequence in `ℝ≥0∞`:
`c * ⨆ n, f n = ⨆ n, c * f n`. (`c ≠ ⊤` is exactly the side condition under which
`x ↦ c * x` is continuous at every point; both sides are then limits of `n ↦ c * f n`.) -/
theorem mul_iSup_nat_of_monotone {c : ℝ≥0∞} (hc : c ≠ ⊤) {f : ℕ → ℝ≥0∞} (hf : Monotone f) :
    c * (⨆ n, f n) = ⨆ n, c * f n :=
  tendsto_nhds_unique
    (ENNReal.Tendsto.const_mul (tendsto_atTop_iSup hf) (Or.inr hc))
    (tendsto_atTop_iSup (hf.const_mul zero_le))

/-- **The `n`-th unclipped iterate is the `n`-th partial Neumann series.** If `a 0 = 0` and
`a (n+1) = a n · γ + b` (with `γ = ofReal ∘ C`), then
`a n j = Σ'ᵢ ofReal (b i) · Σ_{m<n} Cpow γ m i j`.

*Proof route.* Induction on `n`. The step rewrites `a n` by the induction hypothesis inside the
`tsum`, pulls the constant `ofReal (b i)` out (`ENNReal.tsum_mul_left`), swaps the two `tsum`s
(`ENNReal.tsum_comm`), turns `(Σ_{m<n} Cpow γ m i k) * γ k j` into the finite sum
`Σ_{m<n} Cpow γ (m+1) i j` (`Finset.sum_mul` + `Summable.tsum_finsetSum`), and reabsorbs the
`b`-term as the `m = 0` term via `Cpow γ 0 i j = δᵢⱼ` and `Finset.sum_range_succ'`. -/
theorem iterTargetVecE_eq (C : L → L → ℝ) (b : L → ℝ) (γ : L → L → ℝ≥0∞)
    (hγ : ∀ x y, γ x y = ENNReal.ofReal (C x y))
    (a : ℕ → L → ℝ≥0∞) (h0 : a 0 = 0) (hstep : ∀ n, a (n + 1) = targetVecE C b (a n)) :
    ∀ n j, a n j = ∑' i, ENNReal.ofReal (b i) * ∑ m ∈ Finset.range n, Cpow γ m i j := by
  intro n
  induction n with
  | zero =>
      intro j
      rw [h0]
      simp
  | succ n ih =>
      intro j
      rw [hstep n]
      simp only [targetVecE, ← hγ]
      simp_rw [ih]
      have hmul : ∀ k, (∑' i, ENNReal.ofReal (b i) * ∑ m ∈ Finset.range n, Cpow γ m i k) * γ k j
          = ∑' i, ENNReal.ofReal (b i) * ((∑ m ∈ Finset.range n, Cpow γ m i k) * γ k j) := by
        intro k
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun i => mul_assoc _ _ _
      have hpull : ∀ i, ∑' k, ENNReal.ofReal (b i) * ((∑ m ∈ Finset.range n, Cpow γ m i k) * γ k j)
          = ENNReal.ofReal (b i) * ∑' k, (∑ m ∈ Finset.range n, Cpow γ m i k) * γ k j := by
        intro i
        rw [ENNReal.tsum_mul_left]
      have hfs : ∀ i, ∑' k, (∑ m ∈ Finset.range n, Cpow γ m i k) * γ k j
          = ∑ m ∈ Finset.range n, Cpow γ (m + 1) i j := by
        intro i
        simp_rw [Finset.sum_mul]
        rw [Summable.tsum_finsetSum (f := fun m k => Cpow γ m i k * γ k j)
          (s := Finset.range n) (fun m _ => ENNReal.summable)]
        exact Finset.sum_congr rfl fun m _ => rfl
      have hb0 : ENNReal.ofReal (b j) = ∑' i, ENNReal.ofReal (b i) * Cpow γ 0 i j := by
        rw [tsum_eq_single j (fun i hi => by simp [Cpow, hi])]
        simp [Cpow]
      have h1 : (∑' k, (∑' i, ENNReal.ofReal (b i) * ∑ m ∈ Finset.range n, Cpow γ m i k) * γ k j)
            + ENNReal.ofReal (b j)
          = (∑' i, ENNReal.ofReal (b i) * ∑ m ∈ Finset.range n, Cpow γ (m + 1) i j)
            + ENNReal.ofReal (b j) := by
        rw [tsum_congr hmul, ENNReal.tsum_comm]
        exact congrArg (· + ENNReal.ofReal (b j))
          (tsum_congr fun i => by rw [hpull i, hfs i])
      rw [h1, hb0, ← ENNReal.tsum_add]
      refine tsum_congr fun i => ?_
      rw [Finset.sum_range_succ', mul_add]

/-- **The unclipped iteration converges (monotone supremum) to the resolvent-weighted `b`.** The
iteration `a 0 = 0`, `a (n+1) = a n · C + b` satisfies
`⨆ n, a n = fun j => Σ'ᵢ ofReal (b i) · Dsum (ofReal ∘ C) i j` — no summability or Dobrushin
hypothesis is needed, because everything is `ℝ≥0∞`-valued. (This is the stronger form: no
nonnegativity of `C` or `b` is needed either, since `ENNReal.ofReal` already sends negative
reals to `0`. For `C ≥ 0`, `b ≥ 0` — the Föllmer reading — the statement is unchanged.)

*Proof route.* `≤` is termwise: each partial Neumann sum is dominated by the full `Dsum` (a
`tsum` dominates every partial sum). `≥` writes the target as a supremum of finite sums
(`ENNReal.tsum_eq_iSup_sum`), and for each finite `F` swaps the finite sum with the supremum over
`n` (`Finset_iSup_sum_of_monotone`, fed by `mul_iSup_nat_of_monotone` for the constant
`ofReal (b i) ≠ ⊤`), reducing to the trivial bound "finite sum ≤ the `tsum`" at each `n`. -/
theorem iSup_iterTargetVecE (C : L → L → ℝ) (b : L → ℝ)
    (a : ℕ → L → ℝ≥0∞) (h0 : a 0 = 0) (hstep : ∀ n, a (n + 1) = targetVecE C b (a n)) :
    (⨆ n, a n) = fun j =>
      ∑' i, ENNReal.ofReal (b i) * Dsum (fun x y => ENNReal.ofReal (C x y)) i j := by
  classical
  funext j
  rw [iSup_apply]
  set γ : L → L → ℝ≥0∞ := fun x y => ENNReal.ofReal (C x y) with hγ
  have hiter := iterTargetVecE_eq C b γ (fun x y => by rw [hγ]) a h0 hstep
  have hmono : ∀ i, Monotone fun n => ∑ m ∈ Finset.range n, Cpow γ m i j := by
    intro i n m hnm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm) (fun x _ _ => zero_le)
  have hDsum : ∀ i, (⨆ n, ∑ m ∈ Finset.range n, Cpow γ m i j) = Dsum γ i j := by
    intro i
    rw [Dsum]
    exact (ENNReal.tsum_eq_iSup_nat (f := fun m => Cpow γ m i j)).symm
  refine le_antisymm ?_ ?_
  · refine iSup_le fun n => ?_
    rw [hiter n j]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [← hDsum i]
    exact mul_le_mul_right (le_iSup (fun m => ∑ k ∈ Finset.range m, Cpow γ k i j) n) _
  · rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    calc ∑ i ∈ F, ENNReal.ofReal (b i) * Dsum γ i j
        = ∑ i ∈ F, ENNReal.ofReal (b i) * (⨆ n, ∑ m ∈ Finset.range n, Cpow γ m i j) := by
          simp_rw [← hDsum]
      _ = ∑ i ∈ F, ⨆ n, ENNReal.ofReal (b i) * ∑ m ∈ Finset.range n, Cpow γ m i j := by
          simp_rw [mul_iSup_nat_of_monotone ENNReal.ofReal_ne_top (hmono _)]
      _ = ⨆ n, ∑ i ∈ F, ENNReal.ofReal (b i) * ∑ m ∈ Finset.range n, Cpow γ m i j :=
          (Finset_iSup_sum_of_monotone F fun i => (hmono i).const_mul zero_le).symm
      _ ≤ ⨆ n, a n j := by
          refine iSup_le fun n => ?_
          calc ∑ i ∈ F, ENNReal.ofReal (b i) * ∑ m ∈ Finset.range n, Cpow γ m i j
              ≤ ∑' i, ENNReal.ofReal (b i) * ∑ m ∈ Finset.range n, Cpow γ m i j :=
                ENNReal.sum_le_tsum F
            _ = a n j := by rw [hiter n j]
            _ ≤ ⨆ n, a n j := le_iSup (fun n => a n j) n

end Iteration

end

end SteinGate
