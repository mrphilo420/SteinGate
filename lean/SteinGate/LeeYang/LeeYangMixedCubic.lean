/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Obligation #7, Layer C — the mixed real-root + conjugate-pair Lee–Yang capstone

`lean/SteinGate/LeeYangCubic.lean` closes the sharp `|F|⁻¹` rate for a Lee–Yang law whose
factorization is **entirely real nonnegative roots** (independent Bernoulli occupancy).
`lean/SteinGate/LeeYangPairsCubic.lean` closes the analogous rate for a law whose factorization
is **entirely conjugate pairs** (genuinely dependent fields), conditional on the bounded
ratio `V_total ≤ M·W_total`. This file combines the two: a law whose Lee–Yang factorization
carries **both** real roots (`nr > 0`) and conjugate pairs (`nc > 0`) together — the full
generality of `LeeYangPairProperty` (`lean/SteinGate/LeeYangPairs.lean`).

## The block-split route (no new per-site cubic estimate)

Writing `charFun ν t = X·Y` (`X = ∏` real-root Bernoulli factors, `Y = ∏` pair factors) and the
comparison Gaussian as `Ĝ = Gr·Gp` (`Gr = ∏` real-root Gaussian factors, `Gp = ∏` pair Gaussian
factors, means and variances adding across the two blocks), the two-block algebraic identity

  `X·Y − Gr·Gp = X·(Y − Gp) + (X − Gr)·Gp`

reduces the mixed cubic envelope to the **two envelopes already proved** —
`prod_bernoulli_sub_prod_gauss_le` (`‖X − Gr‖`) and `prod_pair_sub_prod_gauss_le` (`‖Y − Gp‖`) —
plus the two magnitude bounds `‖X‖` (real-root block) and `‖Gp‖` (exact Gaussian norm, pair
block). No new per-site remainder estimate is needed; this is exactly the "combining two index
sets" mechanical step, done at the coarser granularity of whole blocks rather than a single
`Fin (nr+nc)`-indexed telescoping product (equivalent by `Finset.prod_range_add`-style
reindexing, but shorter to formalize).

Since a real root has `W = V` exactly (its own Lee–Yang magnitude constant coincides with its
Bernoulli variance) while a pair only has `W_pair ≤ V_pair` (equality iff `b = 0`), the total
magnitude `W_total = W_r + W_p` and the total true variance `V_total = W_r + V_p` again differ
by exactly the pair block's slack `V_p − W_p`. The capstone below therefore keeps the same
bounded-ratio hypothesis `V_total ≤ M·W_total` as `dependentPairs_sharp_lclt`, recovering
`M = 1` automatically whenever `nc = 0` (real roots only) or every pair is degenerate.

**Reference.** Lebowitz, Pittel, Ruelle, Speer (2016), *J. Combin. Theory A* **141**, 147–183,
Lemma 3.11.
-/
import Mathlib
import SteinGate.Lattice.LeeYangCubic
import SteinGate.Lattice.LeeYangPairsCubic

namespace SteinGate

open Real MeasureTheory

/-! ## `charFun` / drifted-Gaussian identities for the mixed product -/

/-- `charFun` of a mixed (real-roots + pairs) Lee–Yang law as a product of two `range`
products. -/
lemma charFun_mixed_eq_prod_range (Pr A B : ℕ → ℝ) (nr nc : ℕ) (ν : Measure ℝ)
    (hfact : ∀ t : ℝ, charFun ν t
      = (∏ i : Fin nr, bernoulliFactor (Pr i.val) t)
        * ∏ j : Fin nc, leeYangPairFactor (A j.val) (B j.val) t)
    (t : ℝ) :
    charFun ν t
      = (∏ k ∈ Finset.range nr, bernoulliFactor (Pr k) t)
        * ∏ k ∈ Finset.range nc, leeYangPairFactor (A k) (B k) t := by
  rw [hfact, Fin.prod_univ_eq_prod_range (fun k => bernoulliFactor (Pr k) t) nr,
    Fin.prod_univ_eq_prod_range (fun k => leeYangPairFactor (A k) (B k) t) nc]

/-- **Additivity of the drifted Gaussian CF in mean and variance.** *`ĝ_{μ₁+μ₂,√(σ₁²+σ₂²)}(t)
= ĝ_{μ₁,√σ₁²}(t)·ĝ_{μ₂,√σ₂²}(t)`* — immediate from `Complex.exp_add` since the exponent is
linear in `(μ, σ²)`. -/
lemma driftedGaussianCharFun_add (μ1 μ2 σ1sq σ2sq t : ℝ) (h1 : 0 ≤ σ1sq) (h2 : 0 ≤ σ2sq) :
    driftedGaussianCharFun (μ1 + μ2) (Real.sqrt (σ1sq + σ2sq)) t
      = driftedGaussianCharFun μ1 (Real.sqrt σ1sq) t
        * driftedGaussianCharFun μ2 (Real.sqrt σ2sq) t := by
  rw [driftedGaussianCharFun, driftedGaussianCharFun, driftedGaussianCharFun,
    ← Complex.exp_add]
  congr 1
  have e1 : ((Real.sqrt (σ1sq + σ2sq) : ℝ) : ℂ) ^ 2 = ((σ1sq + σ2sq : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  have e2 : ((Real.sqrt σ1sq : ℝ) : ℂ) ^ 2 = ((σ1sq : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h1]
  have e3 : ((Real.sqrt σ2sq : ℝ) : ℂ) ^ 2 = ((σ2sq : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h2]
  rw [e1, e2, e3]
  push_cast
  ring

/-- The comparison drifted Gaussian for the mixed law (`μ = μ_r + μ_p`, `σ² = W_r + V_p`, means
and TRUE variances adding across the real-root and pair blocks) as a product of the per-site
Gaussian factors. -/
lemma driftedGaussianCharFun_mixed (Pr A B : ℕ → ℝ) (hP0 : ∀ k, 0 ≤ Pr k) (hP1 : ∀ k, Pr k ≤ 1)
    (hA0 : ∀ k, 0 ≤ A k) (nr nc : ℕ) (t : ℝ) :
    driftedGaussianCharFun
        ((∑ k ∈ Finset.range nr, Pr k) + ∑ k ∈ Finset.range nc, pairMean (A k) (B k))
        (Real.sqrt ((∑ k ∈ Finset.range nr, Pr k * (1 - Pr k))
          + ∑ k ∈ Finset.range nc, pairVar (A k) (B k))) t
      = (∏ k ∈ Finset.range nr, gaussFactor (Pr k) t)
        * ∏ k ∈ Finset.range nc, pairGaussFactor (A k) (B k) t := by
  have hWrnn : (0 : ℝ) ≤ ∑ k ∈ Finset.range nr, Pr k * (1 - Pr k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hP0 k) (by linarith [hP1 k])
  have hVpnn : (0 : ℝ) ≤ ∑ k ∈ Finset.range nc, pairVar (A k) (B k) :=
    Finset.sum_nonneg fun k _ => pairVar_nonneg (A k) (B k) (hA0 k)
  rw [driftedGaussianCharFun_add _ _ _ _ t hWrnn hVpnn,
    driftedGaussianCharFun_iidOccupancyFin Pr hP0 hP1 nr t,
    driftedGaussianCharFun_pairsFin A B hA0 nc t]

/-! ## Magnitude bounds over each block -/

/-- **Magnitude bound, real-root block.** *`‖∏_{k<nr} a_{Pr_k}(t)‖ ≤ exp(−(2/π²)t²·W_r)`,
`W_r = ∑ Pr_k(1−Pr_k)`.* Restates `norm_bernoulliFactor_le` as a full `range n` product. -/
theorem bernoulliRange_hmag (Pr : ℕ → ℝ) (hP0 : ∀ k, 0 ≤ Pr k) (hP1 : ∀ k, Pr k ≤ 1) (nr : ℕ)
    (t : ℝ) (ht : |t| ≤ π) :
    ‖∏ k ∈ Finset.range nr, bernoulliFactor (Pr k) t‖
      ≤ Real.exp (-(2 / π ^ 2) * t ^ 2 * ∑ k ∈ Finset.range nr, Pr k * (1 - Pr k)) := by
  rw [show ‖∏ k ∈ Finset.range nr, bernoulliFactor (Pr k) t‖
      = ∏ k ∈ Finset.range nr, ‖bernoulliFactor (Pr k) t‖ from norm_prod _ _,
    show -(2 / π ^ 2) * t ^ 2 * ∑ k ∈ Finset.range nr, Pr k * (1 - Pr k)
      = ∑ k ∈ Finset.range nr, (-(2 / π ^ 2) * (Pr k * (1 - Pr k)) * t ^ 2) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun k _ => norm_nonneg _)
    (fun k _ => norm_bernoulliFactor_le (Pr k) t (hP0 k) (hP1 k) ht)

/-- **Magnitude bound, pair block.** *`‖∏_{k<nc} leeYangPairFactor (A_k)(B_k)(t)‖ ≤
exp(−(2/π²)t²·W_p)`, `W_p = ∑ pairW (A_k)(B_k)`.* Restates `norm_pairFactor_le` as a full
`range n` product. -/
theorem pairRange_hmag (A B : ℕ → ℝ) (hA0 : ∀ k, 0 ≤ A k) (nc : ℕ) (t : ℝ) (ht : |t| ≤ π) :
    ‖∏ k ∈ Finset.range nc, leeYangPairFactor (A k) (B k) t‖
      ≤ Real.exp (-(2 / π ^ 2) * t ^ 2 * ∑ k ∈ Finset.range nc, pairW (A k) (B k)) := by
  rw [show ‖∏ k ∈ Finset.range nc, leeYangPairFactor (A k) (B k) t‖
      = ∏ k ∈ Finset.range nc, ‖leeYangPairFactor (A k) (B k) t‖ from norm_prod _ _,
    show -(2 / π ^ 2) * t ^ 2 * ∑ k ∈ Finset.range nc, pairW (A k) (B k)
      = ∑ k ∈ Finset.range nc, (-(2 / π ^ 2) * pairW (A k) (B k) * t ^ 2) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun k _ => norm_nonneg _)
    (fun k _ => norm_pairFactor_le (A k) (B k) t (hA0 k) ht)

/-- **Mixed magnitude bound (LPRS Lemma 3.10, real-root + pair form, `range`-indexed).**
*`‖charFun ν t‖ ≤ exp(−(2/π²)t²·(W_r+W_p))` on `[−π,π]`.* -/
theorem mixed_hmag (Pr A B : ℕ → ℝ) (hP0 : ∀ k, 0 ≤ Pr k) (hP1 : ∀ k, Pr k ≤ 1)
    (hA0 : ∀ k, 0 ≤ A k) (nr nc : ℕ) (ν : Measure ℝ)
    (hfact : ∀ t : ℝ, charFun ν t
      = (∏ i : Fin nr, bernoulliFactor (Pr i.val) t)
        * ∏ j : Fin nc, leeYangPairFactor (A j.val) (B j.val) t)
    (t : ℝ) (ht : |t| ≤ π) :
    ‖charFun ν t‖ ≤ Real.exp (-(2 / π ^ 2) * t ^ 2
        * ((∑ k ∈ Finset.range nr, Pr k * (1 - Pr k))
          + ∑ k ∈ Finset.range nc, pairW (A k) (B k))) := by
  rw [charFun_mixed_eq_prod_range Pr A B nr nc ν hfact t, norm_mul]
  have h1 := bernoulliRange_hmag Pr hP0 hP1 nr t ht
  have h2 := pairRange_hmag A B hA0 nc t ht
  calc ‖∏ k ∈ Finset.range nr, bernoulliFactor (Pr k) t‖
        * ‖∏ k ∈ Finset.range nc, leeYangPairFactor (A k) (B k) t‖
      ≤ Real.exp (-(2 / π ^ 2) * t ^ 2 * ∑ k ∈ Finset.range nr, Pr k * (1 - Pr k))
        * Real.exp (-(2 / π ^ 2) * t ^ 2 * ∑ k ∈ Finset.range nc, pairW (A k) (B k)) :=
      mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (-(2 / π ^ 2) * t ^ 2
          * ((∑ k ∈ Finset.range nr, Pr k * (1 - Pr k))
            + ∑ k ∈ Finset.range nc, pairW (A k) (B k))) := by
        rw [← Real.exp_add]; ring_nf

/-! ## The mixed drifted cubic envelope (block-split assembly) -/

set_option maxHeartbeats 1600000 in
-- the two-block split assembles several nested `calc` chains over both magnitude bounds
/-- **The mixed drifted cubic center envelope.** *For real-root occupancies `Pr k ∈ [0,1]`
(`k < nr`) and pair parameters `A k ≥ 0` (`k < nc`), and `|t| ≤ 1`,*
`‖X·Y − Gr·Gp‖ ≤ e^{1/2}·(W_r+V_p)·|t|³·e^{−(2/π²)(W_r+W_p)t²}`,
*where `X, Gr` are the real-root Bernoulli/Gaussian block products, `Y, Gp` the pair block
products, `W_r = ∑Pr_k(1−Pr_k)` the (shared) real-root magnitude/variance constant, `W_p = ∑
pairW`, `V_p = ∑ pairVar`.*

*Proof.* The block-split identity `X·Y − Gr·Gp = X·(Y−Gp) + (X−Gr)·Gp` reduces the bound to
`‖X‖·‖Y−Gp‖` (bounded via the real-root magnitude `bernoulliRange_hmag` and the pair cubic
`prod_pair_sub_prod_gauss_le`) plus `‖X−Gr‖·‖Gp‖` (the real-root cubic
`prod_bernoulli_sub_prod_gauss_le` and the exact pair-Gaussian norm). The cross term needs
`(2/π²)W_p ≤ (1/2)V_p`, which follows from `W_p ≤ V_p` (`pairW_le_pairVar`, summed) and
`2/π² ≤ 1/2` — the same two facts driving every "recover the full envelope" step in this
development. -/
theorem henv_mixed (Pr A B : ℕ → ℝ) (hP0 : ∀ k, 0 ≤ Pr k) (hP1 : ∀ k, Pr k ≤ 1)
    (hA0 : ∀ k, 0 ≤ A k) (nr nc : ℕ) (t : ℝ) (ht : |t| ≤ 1) :
    ‖(∏ k ∈ Finset.range nr, bernoulliFactor (Pr k) t)
        * ∏ k ∈ Finset.range nc, leeYangPairFactor (A k) (B k) t
      - (∏ k ∈ Finset.range nr, gaussFactor (Pr k) t)
        * ∏ k ∈ Finset.range nc, pairGaussFactor (A k) (B k) t‖
      ≤ Real.exp (1 / 2)
          * ((∑ k ∈ Finset.range nr, Pr k * (1 - Pr k))
            + ∑ k ∈ Finset.range nc, pairVar (A k) (B k)) * |t| ^ 3
        * Real.exp (-(2 / π ^ 2)
            * ((∑ k ∈ Finset.range nr, Pr k * (1 - Pr k))
              + ∑ k ∈ Finset.range nc, pairW (A k) (B k)) * t ^ 2) := by
  have hπ : (0 : ℝ) < π := Real.pi_pos
  have htpi : |t| ≤ π := le_trans ht (by nlinarith [Real.pi_gt_three])
  have ht2nn : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
  have hWrnn : (0 : ℝ) ≤ ∑ k ∈ Finset.range nr, Pr k * (1 - Pr k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hP0 k) (by linarith [hP1 k])
  have hWpnn : (0 : ℝ) ≤ ∑ k ∈ Finset.range nc, pairW (A k) (B k) :=
    Finset.sum_nonneg fun k _ => pairW_nonneg (A k) (B k) (hA0 k)
  have hVpnn : (0 : ℝ) ≤ ∑ k ∈ Finset.range nc, pairVar (A k) (B k) :=
    Finset.sum_nonneg fun k _ => pairVar_nonneg (A k) (B k) (hA0 k)
  have hWpVp : (∑ k ∈ Finset.range nc, pairW (A k) (B k))
      ≤ ∑ k ∈ Finset.range nc, pairVar (A k) (B k) :=
    Finset.sum_le_sum fun k _ => pairW_le_pairVar (A k) (B k) (hA0 k)
  have hc12 : (2 : ℝ) / π ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < π ^ 2)]; nlinarith [Real.pi_gt_three]
  set Wr := ∑ k ∈ Finset.range nr, Pr k * (1 - Pr k) with hWrdef
  set Wp := ∑ k ∈ Finset.range nc, pairW (A k) (B k) with hWpdef
  set Vp := ∑ k ∈ Finset.range nc, pairVar (A k) (B k) with hVpdef
  set X := ∏ k ∈ Finset.range nr, bernoulliFactor (Pr k) t with hXdef
  set Y := ∏ k ∈ Finset.range nc, leeYangPairFactor (A k) (B k) t with hYdef
  set Gr := ∏ k ∈ Finset.range nr, gaussFactor (Pr k) t with hGrdef
  set Gp := ∏ k ∈ Finset.range nc, pairGaussFactor (A k) (B k) t with hGpdef
  have hsplit : X * Y - Gr * Gp = X * (Y - Gp) + (X - Gr) * Gp := by ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have hX : ‖X‖ ≤ Real.exp (-(2 / π ^ 2) * t ^ 2 * Wr) := by
    rw [hXdef, hWrdef]; exact bernoulliRange_hmag Pr hP0 hP1 nr t htpi
  have hYGp : ‖Y - Gp‖
      ≤ Real.exp (1 / 2) * Vp * |t| ^ 3 * Real.exp (-(2 / π ^ 2) * Wp * t ^ 2) := by
    rw [hYdef, hGpdef, hVpdef, hWpdef]
    exact prod_pair_sub_prod_gauss_le A B hA0 t ht nc
  have hXGr : ‖X - Gr‖
      ≤ Real.exp (1 / 2) * Wr * |t| ^ 3 * Real.exp (-(2 / π ^ 2) * Wr * t ^ 2) := by
    rw [hXdef, hGrdef, hWrdef]
    exact prod_bernoulli_sub_prod_gauss_le Pr hP0 hP1 t ht nr
  have hGp : ‖Gp‖ = Real.exp (-(1 / 2) * Vp * t ^ 2) := by
    rw [hGpdef, show ‖∏ k ∈ Finset.range nc, pairGaussFactor (A k) (B k) t‖
        = ∏ k ∈ Finset.range nc, ‖pairGaussFactor (A k) (B k) t‖ from norm_prod _ _]
    simp only [norm_pairGaussFactor]
    rw [← Real.exp_sum]
    congr 1
    rw [hVpdef, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hbound1 : ‖X‖ * ‖Y - Gp‖
      ≤ Real.exp (1 / 2) * Vp * |t| ^ 3 * Real.exp (-(2 / π ^ 2) * (Wr + Wp) * t ^ 2) := by
    calc ‖X‖ * ‖Y - Gp‖
        ≤ Real.exp (-(2 / π ^ 2) * t ^ 2 * Wr)
            * (Real.exp (1 / 2) * Vp * |t| ^ 3 * Real.exp (-(2 / π ^ 2) * Wp * t ^ 2)) :=
          mul_le_mul hX hYGp (norm_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (1 / 2) * Vp * |t| ^ 3
            * (Real.exp (-(2 / π ^ 2) * t ^ 2 * Wr) * Real.exp (-(2 / π ^ 2) * Wp * t ^ 2)) := by
          ring
      _ = Real.exp (1 / 2) * Vp * |t| ^ 3 * Real.exp (-(2 / π ^ 2) * (Wr + Wp) * t ^ 2) := by
          rw [← Real.exp_add]; ring_nf
  have hbound2 : ‖X - Gr‖ * ‖Gp‖
      ≤ Real.exp (1 / 2) * Wr * |t| ^ 3 * Real.exp (-(2 / π ^ 2) * (Wr + Wp) * t ^ 2) := by
    rw [hGp]
    have hexp : Real.exp (-(2 / π ^ 2) * Wr * t ^ 2) * Real.exp (-(1 / 2) * Vp * t ^ 2)
        ≤ Real.exp (-(2 / π ^ 2) * (Wr + Wp) * t ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : (2 / π ^ 2) * Wp * t ^ 2 ≤ (2 / π ^ 2) * Vp * t ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWpVp (by positivity)) ht2nn
      have h2 : (2 / π ^ 2) * Vp * t ^ 2 ≤ (1 / 2) * Vp * t ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc12 hVpnn) ht2nn
      nlinarith [h1, h2]
    calc ‖X - Gr‖ * Real.exp (-(1 / 2) * Vp * t ^ 2)
        ≤ (Real.exp (1 / 2) * Wr * |t| ^ 3 * Real.exp (-(2 / π ^ 2) * Wr * t ^ 2))
            * Real.exp (-(1 / 2) * Vp * t ^ 2) :=
          mul_le_mul_of_nonneg_right hXGr (Real.exp_nonneg _)
      _ = Real.exp (1 / 2) * Wr * |t| ^ 3
            * (Real.exp (-(2 / π ^ 2) * Wr * t ^ 2) * Real.exp (-(1 / 2) * Vp * t ^ 2)) := by
          ring
      _ ≤ Real.exp (1 / 2) * Wr * |t| ^ 3 * Real.exp (-(2 / π ^ 2) * (Wr + Wp) * t ^ 2) := by
          gcongr
  calc ‖X‖ * ‖Y - Gp‖ + ‖X - Gr‖ * ‖Gp‖
      ≤ Real.exp (1 / 2) * Vp * |t| ^ 3 * Real.exp (-(2 / π ^ 2) * (Wr + Wp) * t ^ 2)
        + Real.exp (1 / 2) * Wr * |t| ^ 3 * Real.exp (-(2 / π ^ 2) * (Wr + Wp) * t ^ 2) :=
      add_le_add hbound1 hbound2
    _ = Real.exp (1 / 2) * (Wr + Vp) * |t| ^ 3 * Real.exp (-(2 / π ^ 2) * (Wr + Wp) * t ^ 2) := by
        ring

/-- The mixed drifted cubic envelope, restated with `charFun ν t` and
`Stein.driftedGaussianCharFun` in place of the raw block products. -/
theorem henv_mixedFin (Pr A B : ℕ → ℝ) (hP0 : ∀ k, 0 ≤ Pr k) (hP1 : ∀ k, Pr k ≤ 1)
    (hA0 : ∀ k, 0 ≤ A k) (nr nc : ℕ) (ν : Measure ℝ)
    (hfact : ∀ t : ℝ, charFun ν t
      = (∏ i : Fin nr, bernoulliFactor (Pr i.val) t)
        * ∏ j : Fin nc, leeYangPairFactor (A j.val) (B j.val) t)
    (t : ℝ) (ht : |t| ≤ 1) :
    ‖charFun ν t - driftedGaussianCharFun
        ((∑ k ∈ Finset.range nr, Pr k) + ∑ k ∈ Finset.range nc, pairMean (A k) (B k))
        (Real.sqrt ((∑ k ∈ Finset.range nr, Pr k * (1 - Pr k))
          + ∑ k ∈ Finset.range nc, pairVar (A k) (B k))) t‖
      ≤ Real.exp (1 / 2)
          * ((∑ k ∈ Finset.range nr, Pr k * (1 - Pr k))
            + ∑ k ∈ Finset.range nc, pairVar (A k) (B k)) * |t| ^ 3
        * Real.exp (-(2 / π ^ 2)
            * ((∑ k ∈ Finset.range nr, Pr k * (1 - Pr k))
              + ∑ k ∈ Finset.range nc, pairW (A k) (B k)) * t ^ 2) := by
  rw [charFun_mixed_eq_prod_range Pr A B nr nc ν hfact t,
    driftedGaussianCharFun_mixed Pr A B hP0 hP1 hA0 nr nc t]
  exact henv_mixed Pr A B hP0 hP1 hA0 nr nc t ht

/-! ## Capstone — sharp rate for a mixed real-root + conjugate-pair Lee–Yang law -/

set_option maxHeartbeats 1600000 in
-- the capstone chains the block-split envelope through the half-line integral and rate bound
/-- **Sharp rate for a mixed (real-root + conjugate-pair) Lee–Yang law, under a bounded
variance/magnitude ratio.** *For real-root occupancies `Pr k ∈ [0,1]` (`k < nr`), pair
parameters `A k ≥ 0` (`k < nc`), a law `ν` with Lee–Yang factorization `charFun ν t =
(∏_{i<nr} bernoulliFactor (Pr i) t) · ∏_{j<nc} leeYangPairFactor (A j)(B j) t`, integer support
(`IsLatticeMeasure`), positive total magnitude `W_total = W_r+W_p > 0` (`W_r = ∑Pr_k(1-Pr_k)`,
`W_p = ∑pairW`), and a constant `M ≥ 1` with `V_total = W_r + V_p ≤ M·W_total`
(`V_p = ∑pairVar`), the occupation count `X` (law `ν`) satisfies, for every integer `m`,*
```
  |ν{m} − V_total^{−1/2}(2π)^{−1/2}e^{−(m−μ)²/(2V_total)}|
    ≤ (1/π)·(e^{1/2}·M/(2(2/π²)²) + (π−1)π²)/W_total + (V_totalπ²)⁻¹e^{−V_totalπ²/2},
```
`μ = μ_r + μ_p` (`μ_r = ∑Pr_k`, `μ_p = ∑pairMean`). The right side is `O(M/W_total) = O(|F|⁻¹)`
once `M` is fixed — the full-generality (real roots **and** conjugate pairs together) sharp-rate
capstone, unifying `iidOccupancy_sharp_lclt` (`nc = 0`, `M = 1` automatic) and
`dependentPairs_sharp_lclt` (`nr = 0`) under the same `LeeYangPairProperty`-shaped
factorization and the same bounded-ratio hypothesis. -/
theorem mixedLeeYang_sharp_lclt (Pr A B : ℕ → ℝ) (hP0 : ∀ k, 0 ≤ Pr k) (hP1 : ∀ k, Pr k ≤ 1)
    (hA0 : ∀ k, 0 ≤ A k) (nr nc : ℕ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hfact : ∀ t : ℝ, charFun ν t
      = (∏ i : Fin nr, bernoulliFactor (Pr i.val) t)
        * ∏ j : Fin nc, leeYangPairFactor (A j.val) (B j.val) t)
    (hlat : IsLatticeMeasure ν)
    (hWpos : 0 < (∑ k ∈ Finset.range nr, Pr k * (1 - Pr k))
      + ∑ k ∈ Finset.range nc, pairW (A k) (B k))
    (M : ℝ) (hM1 : 1 ≤ M)
    (hMW : ((∑ k ∈ Finset.range nr, Pr k * (1 - Pr k)) + ∑ k ∈ Finset.range nc, pairVar (A k) (B k))
      ≤ M * ((∑ k ∈ Finset.range nr, Pr k * (1 - Pr k)) + ∑ k ∈ Finset.range nc, pairW (A k) (B k)))
    (m : ℤ) :
    |ν.real {(m : ℝ)}
        - (Real.sqrt ((∑ k ∈ Finset.range nr, Pr k * (1 - Pr k))
              + ∑ k ∈ Finset.range nc, pairVar (A k) (B k)))⁻¹ * (Real.sqrt (2 * π))⁻¹
          * Real.exp (-((m : ℝ) - ((∑ k ∈ Finset.range nr, Pr k)
                + ∑ k ∈ Finset.range nc, pairMean (A k) (B k))) ^ 2
              / (2 * ((∑ k ∈ Finset.range nr, Pr k * (1 - Pr k))
                + ∑ k ∈ Finset.range nc, pairVar (A k) (B k))))|
      ≤ (1 / π) * ((Real.exp (1 / 2) * M / (2 * (2 / π ^ 2) ^ 2) + (π - 1) * π ^ 2)
            / ((∑ k ∈ Finset.range nr, Pr k * (1 - Pr k))
              + ∑ k ∈ Finset.range nc, pairW (A k) (B k)))
        + (1 / (((∑ k ∈ Finset.range nr, Pr k * (1 - Pr k))
              + ∑ k ∈ Finset.range nc, pairVar (A k) (B k)) * π ^ 2))
          * Real.exp (-(((∑ k ∈ Finset.range nr, Pr k * (1 - Pr k))
                + ∑ k ∈ Finset.range nc, pairVar (A k) (B k)) * π ^ 2) / 2) := by
  set μ := (∑ k ∈ Finset.range nr, Pr k) + ∑ k ∈ Finset.range nc, pairMean (A k) (B k)
    with hμdef
  set W := (∑ k ∈ Finset.range nr, Pr k * (1 - Pr k)) + ∑ k ∈ Finset.range nc, pairW (A k) (B k)
    with hWdef
  set V := (∑ k ∈ Finset.range nr, Pr k * (1 - Pr k)) + ∑ k ∈ Finset.range nc, pairVar (A k) (B k)
    with hVdef
  set σ := Real.sqrt V with hσdef
  have hπ : 0 < π := Real.pi_pos
  have hπ1 : (1 : ℝ) ≤ π := by nlinarith [Real.pi_gt_three]
  have hWrnn : (0 : ℝ) ≤ ∑ k ∈ Finset.range nr, Pr k * (1 - Pr k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hP0 k) (by linarith [hP1 k])
  have hVpnn : (0 : ℝ) ≤ ∑ k ∈ Finset.range nc, pairVar (A k) (B k) :=
    Finset.sum_nonneg fun k _ => pairVar_nonneg (A k) (B k) (hA0 k)
  have hVnn : 0 ≤ V := by rw [hVdef]; linarith [hWrnn, hVpnn]
  have hWV : W ≤ V := by
    rw [hWdef, hVdef]
    have := Finset.sum_le_sum
      (fun k (_ : k ∈ Finset.range nc) => pairW_le_pairVar (A k) (B k) (hA0 k))
    linarith [this]
  have hVpos : 0 < V := lt_of_lt_of_le hWpos hWV
  have hσ2 : σ ^ 2 = V := by rw [hσdef]; exact Real.sq_sqrt hVnn
  have hσpos : 0 < σ := by rw [hσdef]; exact Real.sqrt_pos.mpr hVpos
  have hcpos : (0 : ℝ) < 2 / π ^ 2 := by positivity
  have hc12 : (2 : ℝ) / π ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < π ^ 2)]; nlinarith [Real.pi_gt_three]
  -- (a) magnitude hypothesis on (0,π]
  have hmag : ∀ t ∈ Set.Ioc (0 : ℝ) π, ‖charFun ν t‖ ≤ Real.exp (-(2 / π ^ 2) * t ^ 2 * W) := by
    intro t ht
    have h := mixed_hmag Pr A B hP0 hP1 hA0 nr nc ν hfact t (by rw [abs_of_pos ht.1]; exact ht.2)
    rwa [← hWdef] at h
  -- (b) drifted cubic center envelope on (0,1], weakened via the M-bound to match κ·W·t³·e^{-cWt²}
  have henv : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖charFun ν t - driftedGaussianCharFun μ σ t‖
        ≤ Real.exp (1 / 2) * M * W * t ^ 3 * Real.exp (-((2 / π ^ 2) * W) * t ^ 2) := by
    intro t ht
    have htabs : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2
    have h := henv_mixedFin Pr A B hP0 hP1 hA0 nr nc ν hfact t htabs
    rw [← hμdef, ← hVdef, ← hWdef, ← hσdef, abs_of_pos ht.1] at h
    have ht3nn : (0:ℝ) ≤ t ^ 3 := pow_nonneg ht.1.le 3
    have hexpnn : (0:ℝ) ≤ Real.exp (-(2 / π ^ 2) * W * t ^ 2) := Real.exp_nonneg _
    have hhalfnn : (0:ℝ) ≤ Real.exp (1 / 2) := Real.exp_nonneg _
    have hcore : Real.exp (1 / 2) * V ≤ Real.exp (1 / 2) * (M * W) :=
      mul_le_mul_of_nonneg_left hMW hhalfnn
    have hstep : Real.exp (1 / 2) * V * t ^ 3 * Real.exp (-(2 / π ^ 2) * W * t ^ 2)
        ≤ Real.exp (1 / 2) * M * W * t ^ 3 * Real.exp (-((2 / π ^ 2) * W) * t ^ 2) := by
      rw [show (-((2 / π ^ 2) * W) : ℝ) = -(2 / π ^ 2) * W from by ring]
      calc Real.exp (1 / 2) * V * t ^ 3 * Real.exp (-(2 / π ^ 2) * W * t ^ 2)
          ≤ Real.exp (1 / 2) * (M * W) * t ^ 3 * Real.exp (-(2 / π ^ 2) * W * t ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ hexpnn
            apply mul_le_mul_of_nonneg_right hcore ht3nn
        _ = Real.exp (1 / 2) * M * W * t ^ 3 * Real.exp (-(2 / π ^ 2) * W * t ^ 2) := by ring
    exact h.trans hstep
  -- (c) half-line inversion-distance bound, then T-optimization to O(M/W)
  have hhalf := leeYang_sharp_halfline_integral_drift_le_charFun ν μ
    (Real.exp (1 / 2) * M) (2 / π ^ 2) W σ 1 hcpos hWpos
    (by positivity : (0:ℝ) ≤ Real.exp (1 / 2) * M) hσpos.le (by norm_num) hπ1 hmag henv
  have hrate := leeYang_sharp_rate_bound (Real.exp (1 / 2) * M) (2 / π ^ 2) W (σ ^ 2 / 2) 1
    hcpos hWpos (by positivity : (0:ℝ) ≤ Real.exp (1 / 2) * M)
    (by rw [hσ2]; nlinarith [mul_le_mul_of_nonneg_right hc12 hWpos.le, hVpos, hWpos, hWV])
    (by norm_num) hπ1
  have hhalf' : (∫ t in Set.Ioc (0 : ℝ) π, ‖charFun ν t - driftedGaussianCharFun μ σ t‖)
      ≤ (Real.exp (1 / 2) * M / (2 * (2 / π ^ 2) ^ 2) + (π - 1) * π ^ 2) / W := by
    refine (hhalf.trans hrate).trans_eq ?_
    norm_num
  have hBnn : (0 : ℝ) ≤ (Real.exp (1 / 2) * M / (2 * (2 / π ^ 2) ^ 2) + (π - 1) * π ^ 2) / W := by
    apply div_nonneg _ hWpos.le
    have : (0:ℝ) ≤ (π - 1) * π ^ 2 := by nlinarith [hπ1, hπ]
    positivity
  -- (d) recentered pointwise endpoint
  have hlclt := leeYang_lclt_pointwise_drift_le ν hlat μ hσpos _ hBnn hhalf' m
  rwa [hσ2] at hlclt

end SteinGate
