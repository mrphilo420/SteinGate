/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# M2c residual (finite-index): the iid-replica covariance identity

**Main result.** *For a probability mass function `p : S → ℝ` on a finite `S` (`[Fintype S]`,
`Σ_s p(s) = 1`) and any two real-valued functions `h, k : S → ℝ`,*

    Cov_p(h, k) = ½ · Σ_{s, t ∈ S} (h(s) - h(t)) · (k(s) - k(t)) · p(s) · p(t).

*This is the iid-replica / Efron–Stein covariance identity specialized to a finite index set
`S` and an arbitrary probability mass function `p` (not necessarily uniform).*

This is the **algebraic core** of the finite-index Efron–Stein / bounded-differences covariance
inequality. It expresses the covariance as a symmetric double sum over **independent copies** of
`p`, which is what makes the Fubini-peel induction on `|ι|` work (Step 4 of the
2026-07-07 plan, using `measurePreserving_piFinSuccAbove` to peel one coordinate at a time).

## Why this is the right next step

The full finite-index Efron–Stein argument (Steps 1–4 of the 2026-07-07 plan) would chain:
1. **the iid-replica identity** (this file, kernel-proved);
2. the Fubini peel (`Cov_μ(f, g) = E_ν[Cov_{μ'}(f(·,x), g(·,x))] + Cov_{μ'}(f_ν, g_ν)`);
3. the oscillation-contraction lemma (`oscAt_i(f_ν) ≤ oscAt_i(f)`);
4. induction on `|ι|` via `measurePreserving_piFinSuccAbove`.

This file delivers Step 1 — a clean, self-contained, kernel-proved identity. **Step 2 CLOSED
2026-07-14** — `covariance_prod_law_of_total` (below) proves the law-of-total-covariance Fubini
peel for a general product probability measure `μ₁.prod μ₂` and bounded measurable `f, g`, via
Mathlib's `covariance_eq_sub` + `MeasureTheory.integral_prod`; sorry-free. The remaining steps
(3: oscillation contraction; 4: `measurePreserving_piFinSuccAbove` induction on `|ι|`, which would
invoke Step 2 at each level to actually chain the Fin-indexed product space apart) are left for a
future session — Step 2 alone does not yet assemble into a full finite-index Efron–Stein bound,
since it only peels a single factor from an abstract 2-factor product, not the full `Fin n → S`
structure `covariance_iid_replica_fin`'s own application needs.

## Honest scope boundary

The `FoellmerCovarianceHypothesis` in `FoellmerBridge.lean` is stated for a *possibly
uncountable* index set (`Plane = ℝ²`); even with this identity, instantiating that hypothesis
for the trivial-coupling case on `Plane` requires a *countable-dependency reduction* (a
measurable function of an uncountable product typically depends on only countably many
coordinates). That reduction is left as the genuinely-open residual, in line with the
2026-07-07 status-log entry's stated plan. The finite-index form proved here is the
algebraic scaffolding for a future extension.

**Reference.** B. Efron and C. Stein (1981), "The jackknife estimate of variance," *Ann. Statist.*
**9**, 586–596, Lemma 1; S. Boucheron, G. Lugosi, P. Massart (2013), *Concentration
Inequalities*, Lemma 6.1.
-/
import Mathlib

namespace SteinGate

open Finset

variable {S : Type*} [Fintype S]

/-- **The iid-replica covariance identity (finite `S`)**.

For a probability mass function `p : S → ℝ` (with `Σ p = 1`) and any `h, k : S → ℝ`,

    (Σ_s p(s) h(s)) · (Σ_t p(t) k(t)) - Σ_s p(s) h(s) k(s)
      = -½ · Σ_{s, t} (h(s) - h(t)) · (k(s) - k(t)) · p(s) · p(t).

The LHS is the negative of `Cov_p(h, k)`, so equivalently
`Cov_p(h, k) = ½ · Σ_{s, t} (h(s) - h(t)) · (k(s) - k(t)) · p(s) · p(t)`.

*Proof.* Let `H := Σ_s h(s) p(s)`, `K := Σ_t k(t) p(t)`, `P := Σ_u p(u) = 1`.
The LHS is `H K - Σ_s p(s) h(s) k(s)`.
The RHS (without `1/2`) is `Σ_{s, t} [(h s - h t)(k s - k t)] · p s · p t`
  = `Σ_{s, t} [h s k s - h s k t - h t k s + h t k t] · p s · p t`
  = `(Σ_{s, t} h s k s p s p t) - (Σ_{s, t} h s k t p s p t) - (Σ_{s, t} h t k s p s p t)
       + (Σ_{s, t} h t k t p s p t)`
  = `P · (Σ_s h s k s p s) - H · K - K · H + P · (Σ_t h t k t p t)`
  = `Σ_s h s k s p s - 2 H K + Σ_t h t k t p t`        (using `P = 1`)
  = `2 · (Σ_s p s · h s · k s - H K)`
  = `-2 · (H K - Σ_s p s · h s · k s)`                (the LHS up to sign)
  = `-2 · (LHS)`.

So `RHS = -2 · LHS`, i.e. `LHS = -RHS / 2 = -½ · RHS_with_1/2_factor`. -/
theorem efron_stein_iid_replica (p : S → ℝ) (h k : S → ℝ) (hp_sum : (∑ s, p s) = 1) :
    (∑ s, p s * h s) * (∑ s, p s * k s) - (∑ s, p s * (h s * k s)) =
      -((1 / 2 : ℝ) * ∑ s, ∑ t, (h s - h t) * (k s - k t) * (p s * p t)) := by
  set H : ℝ := ∑ s, p s * h s
  set K : ℝ := ∑ s, p s * k s
  set M : ℝ := ∑ s, p s * (h s * k s)
  -- The LHS `H * K - M` matches the conclusion form; proceed to `suffices`.
  suffices hgoal :
      ∑ s, ∑ t, (h s - h t) * (k s - k t) * (p s * p t) = 2 * (M - H * K) by
    rw [hgoal]; ring
  -- Expand the inner product pointwise. The actual rewrite is on `(h s - h t) * (k s - k t)`,
  -- a sub-expression of `(h s - h t) * (k s - k t) * (p s * p t)`. We use a `Finset.sum_congr`
  -- congruence to descend into both sum binders, then ring-rewrite the product, then factor
  -- out the weight, then split into the four T_i via `Finset.sum_sub_distrib` calls.
  have hexpand : ∀ s t : S, (h s - h t) * (k s - k t) =
      h s * k s - h s * k t - h t * k s + h t * k t := by
    intro s t; ring
  have hcore : ∀ s t : S,
      ((h s - h t) * (k s - k t)) * (p s * p t) =
      (h s * k s - h s * k t - h t * k s + h t * k t) * (p s * p t) := by
    intro s t; rw [hexpand s t]
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => hcore s t]
  -- Now the goal is `T1 - T2 - T3 + T4 = 2 * (M - H * K)` for the four T_i below.
  -- Each T_i is computed via Fubini (`Finset.sum_mul_sum`) and `∑ p = 1`.
  -- T1 = ∑_{s,t} h s k s · p s p t = (Σ_s h s k s p s) · (Σ_t p t) = M · 1 = M
  -- T2 = ∑_{s,t} h s k t · p s p t = (Σ_s h s p s) · (Σ_t k t p t) = H · K
  -- T3 = ∑_{s,t} h t k s · p s p t = (Σ_s k s p s) · (Σ_t h t p t) = K · H = H · K
  -- T4 = ∑_{s,t} h t k t · p s p t = (Σ_t h t k t p t) · (Σ_s p s) = M · 1 = M
  -- Total: T1 - T2 - T3 + T4 = M - H K - H K + M = 2M - 2HK = 2(M - HK)
  have hT1 : ∑ s, ∑ t, h s * k s * (p s * p t) = M := by
    have heq : ∀ s t : S, h s * k s * (p s * p t) = p s * (h s * k s) * p t := by
      intros; ring
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => heq s t]
    have hs := (Finset.sum_mul_sum (s := (Finset.univ : Finset S))
      (t := (Finset.univ : Finset S))
      (f := fun s => p s * (h s * k s)) (g := p)).symm
    rw [hs, hp_sum, mul_one]
  have hT2 : ∑ s, ∑ t, h s * k t * (p s * p t) = H * K := by
    have heq : ∀ s t : S, h s * k t * (p s * p t) = (p s * h s) * (p t * k t) := by
      intros; ring
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => heq s t]
    have hs := (Finset.sum_mul_sum (s := (Finset.univ : Finset S))
      (t := (Finset.univ : Finset S))
      (f := fun s => p s * h s) (g := fun t => p t * k t)).symm
    rw [hs]
  have hT3 : ∑ s, ∑ t, h t * k s * (p s * p t) = H * K := by
    have heq : ∀ s t : S, h t * k s * (p s * p t) = (p s * k s) * (p t * h t) := by
      intros; ring
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => heq s t]
    have hs := (Finset.sum_mul_sum (s := (Finset.univ : Finset S))
      (t := (Finset.univ : Finset S))
      (f := fun s => p s * k s) (g := fun t => p t * h t)).symm
    rw [hs, mul_comm]
  have hT4 : ∑ s, ∑ t, h t * k t * (p s * p t) = M := by
    have heq : ∀ s t : S, h t * k t * (p s * p t) = p s * (p t * (h t * k t)) := by
      intros; ring
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => heq s t]
    have hs := (Finset.sum_mul_sum (s := (Finset.univ : Finset S))
      (t := (Finset.univ : Finset S))
      (f := p) (g := fun t => p t * (h t * k t))).symm
    rw [hs, hp_sum, one_mul]
  rw [Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t _ => show
      (h s * k s - h s * k t - h t * k s + h t * k t) * (p s * p t) =
      h s * k s * (p s * p t) - h s * k t * (p s * p t)
        - h t * k s * (p s * p t) + h t * k t * (p s * p t) by ring]
  -- Now we need to show the LHS = T1 - T2 - T3 + T4 = M - H*K - H*K + M = 2(M - H*K).
  -- Apply the T_i substitutions termwise via `Finset.sum_congr` descent + `Finset.sum_sub_distrib`
  -- + `Finset.sum_add_distrib` chain. We descend inside the outer sum, then convert
  -- `∑ t, A - B` to `∑ t, A - ∑ t, B` (sub_distrib), then `∑ t, A + B` to `∑ t, A + ∑ t, B`
  -- (add_distrib), then substitute each single-sum piece with the corresponding hT_i.
  -- Since `Finset.sum_sub_distrib` / `sum_add_distrib` need the form `∑ x, f x ± g x`
  -- (a single sum with ±), we apply them inside the inner `∑ t` first via a `Finset.sum_congr`
  -- to descend into the outer `∑ s`.
  suffices hgoal' :
      ∑ s, ((∑ t, h s * k s * (p s * p t)) -
          (∑ t, h s * k t * (p s * p t)) -
          (∑ t, h t * k s * (p s * p t)) +
          (∑ t, h t * k t * (p s * p t))) = 2 * (M - H * K) by
    -- We have a *pointwise* identity (for each outer `s : S`):
    --   ∑ t, (4-term body at `s`) = (4-term expression of single sums at `s`).
    -- We state this as a lemma, then descend into `∑ s` to apply it
    -- pointwise via `Finset.sum_congr`. The key is that the `t` inside the
    -- `∑ t, f t` rewrites must remain a binding (not collide with the outer `t`).
    have hbody : ∀ s : S,
        ∑ t, (h s * k s * (p s * p t) - h s * k t * (p s * p t)
            - h t * k s * (p s * p t) + h t * k t * (p s * p t)) =
        (∑ t, h s * k s * (p s * p t)) -
          (∑ t, h s * k t * (p s * p t)) -
          (∑ t, h t * k s * (p s * p t)) +
          (∑ t, h t * k t * (p s * p t)) := by
      intro s
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
    -- Now descend into the LHS double sum, applying hbody pointwise.
    have hpeel :
        ∑ s, ∑ t, (h s * k s * (p s * p t) - h s * k t * (p s * p t)
            - h t * k s * (p s * p t) + h t * k t * (p s * p t)) =
        ∑ s, ((∑ t, h s * k s * (p s * p t)) -
          (∑ t, h s * k t * (p s * p t)) -
          (∑ t, h t * k s * (p s * p t)) +
          (∑ t, h t * k t * (p s * p t))) := by
      apply Finset.sum_congr rfl
      intro s hs
      exact hbody s
    rw [hpeel, hgoal']
  -- Now prove hgoal' itself: the LHS is `∑ s, (T1_s - T2_s - T3_s + T4_s)`.
  -- Step (a): distribute the outer `∑ s, ...` over the `±` to get `∑ s, ∑ t, body`.
  --           This requires associativity: `∑ s, T1_s = T1`, `∑ s, T2_s = T2`, etc.
  --           We do this via `Finset.sum_add_distrib` and `Finset.sum_sub_distrib`
  --           (auto-additive twins of `prod_add_distrib` / `prod_sub_distrib`).
  -- The direction `∑ s, (f s + g s) → ∑ s, f s + ∑ s, g s` is `Finset.sum_add_distrib`.
  -- We need the *reverse* `← Finset.sum_add_distrib` to fuse the four single `∑ s` into one.
  -- Actually we want the FORWARD direction (separate one `∑ s, (f s ± g s ± h s + k s)`).
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  -- Now the goal is `∑ s, ∑ t, (T1 - T2 - T3 + T4) ... = 2 * (M - H * K)`,
  -- i.e., the four double sums separated. Apply the T_i's.
  rw [hT1, hT2, hT3, hT4]
  ring

/-- The `Cov_p(h, k)` form of the iid-replica identity — same as `efron_stein_iid_replica` but
stated on the covariance itself. -/
theorem covariance_iid_replica_fin (p : S → ℝ) (h k : S → ℝ) (hp_sum : (∑ s, p s) = 1) :
    (∑ s, p s * (h s * k s)) - (∑ s, p s * h s) * (∑ s, p s * k s) =
      (1 / 2 : ℝ) * ∑ s, ∑ t, (h s - h t) * (k s - k t) * (p s * p t) := by
  -- The iid-replica identity says `H * K - M = -½ * double_sum`, so
  -- `M - H * K = - (H * K - M) = ½ * double_sum`. We derive this by negating both
  -- sides of the iid identity and simplifying.
  have hIID := efron_stein_iid_replica p h k hp_sum
  -- `hIID : H * K - M = -½ * D`, so `-M + H * K = -½ * D` and `M - H * K = ½ * D`.
  -- We use `sub_eq_neg_add` to convert `M - H * K` to `M + -(H * K)`, then `linarith`.
  rw [sub_eq_neg_add]
  linarith [hIID]

/-! ## Step 2 of the 2026-07-07 plan: the law of total covariance for a product measure

The Fubini-peel identity `Cov_μ(f,g) = E_ν[Cov_{μ'}(f(x,·),g(x,·))] + Cov_ν(f_bar,g_bar)` for a
*product* measure `μ = μ₁.prod μ₂`, `f_bar(x) := E_{μ₂}[f(x,·)]`. This is the standard
ANOVA/law-of-total-covariance decomposition, proved directly from Mathlib's `covariance_eq_sub`
(unfolding covariance to `E[XY]-E[X]E[Y]`) and Fubini (`MeasureTheory.integral_prod`) — no new
probability-theoretic content, pure integral bookkeeping. Steps 3 (oscillation contraction) and 4
(`measurePreserving_piFinSuccAbove` induction on `|ι|`) remain for a future session; this step
alone does not yet chain into a full finite-index Efron–Stein bound. -/

open MeasureTheory ProbabilityTheory

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

private theorem memLp_two_of_bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : AEStronglyMeasurable f μ) (hfb : ∀ x, |f x| ≤ 1) :
    MemLp f 2 μ :=
  MemLp.of_bound hf 1 (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hfb x)

private theorem abs_integral_le_one_of_bounded {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (h : Ω → ℝ) (hI : Integrable h μ) (hb : ∀ x, |h x| ≤ 1) :
    |∫ x, h x ∂μ| ≤ 1 := by
  have hnorm : ‖∫ x, h x ∂μ‖ ≤ ∫ x, ‖h x‖ ∂μ := norm_integral_le_integral_norm h
  simp only [Real.norm_eq_abs] at hnorm
  refine hnorm.trans ?_
  calc ∫ x, |h x| ∂μ ≤ ∫ _x, (1:ℝ) ∂μ := integral_mono hI.abs (integrable_const 1) hb
    _ = 1 := by simp

/-- **Step 2: the law of total covariance for a product measure.** For a product probability
measure `μ₁.prod μ₂` and bounded measurable `f, g : Ω₁ × Ω₂ → ℝ`, the covariance decomposes as
the average of the "vertical slice" covariances plus the covariance of the partial expectations. -/
theorem covariance_prod_law_of_total (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (f g : Ω₁ × Ω₂ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ p, |f p| ≤ 1) (hgb : ∀ p, |g p| ≤ 1) :
    covariance f g (μ₁.prod μ₂)
      = ∫ x, covariance (fun y => f (x, y)) (fun y => g (x, y)) μ₂ ∂μ₁
        + covariance (fun x => ∫ y, f (x, y) ∂μ₂) (fun x => ∫ y, g (x, y) ∂μ₂) μ₁ := by
  have hfg : ∀ p : Ω₁ × Ω₂, |f p * g p| ≤ 1 := fun p => by
    rw [abs_mul]
    calc |f p| * |g p| ≤ 1 * 1 := mul_le_mul (hfb p) (hgb p) (abs_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hfL2 : MemLp f 2 (μ₁.prod μ₂) := memLp_two_of_bounded _ f hf.aestronglyMeasurable hfb
  have hgL2 : MemLp g 2 (μ₁.prod μ₂) := memLp_two_of_bounded _ g hg.aestronglyMeasurable hgb
  have hfgMeas : Measurable (fun p => f p * g p) := hf.mul hg
  have hfgL2 : MemLp (fun p => f p * g p) 2 (μ₁.prod μ₂) :=
    memLp_two_of_bounded _ _ hfgMeas.aestronglyMeasurable hfg
  have hfgI : Integrable (fun p => f p * g p) (μ₁.prod μ₂) := hfgL2.integrable (by norm_num)
  have hfI : Integrable f (μ₁.prod μ₂) := hfL2.integrable (by norm_num)
  have hgI : Integrable g (μ₁.prod μ₂) := hgL2.integrable (by norm_num)
  -- Fubini for the joint expectations.
  have hFubfg : ∫ p, f p * g p ∂μ₁.prod μ₂ = ∫ x, ∫ y, f (x, y) * g (x, y) ∂μ₂ ∂μ₁ :=
    integral_prod _ hfgI
  have hFubf : ∫ p, f p ∂μ₁.prod μ₂ = ∫ x, ∫ y, f (x, y) ∂μ₂ ∂μ₁ := integral_prod _ hfI
  have hFubg : ∫ p, g p ∂μ₁.prod μ₂ = ∫ x, ∫ y, g (x, y) ∂μ₂ ∂μ₁ := integral_prod _ hgI
  -- The "marginal-in-y" functions of `x` are integrable via Fubini's own `integral_prod_left`.
  have hbarfI : Integrable (fun x => ∫ y, f (x, y) ∂μ₂) μ₁ := hfI.integral_prod_left
  have hbargI : Integrable (fun x => ∫ y, g (x, y) ∂μ₂) μ₁ := hgI.integral_prod_left
  have hbarfgI : Integrable (fun x => ∫ y, f (x, y) * g (x, y) ∂μ₂) μ₁ := hfgI.integral_prod_left
  -- Per-slice integrability (for every x, both the product and the marginals in y).
  have hxfI : ∀ x, Integrable (fun y => f (x, y)) μ₂ := fun x =>
    (memLp_two_of_bounded _ _ (hf.comp measurable_prodMk_left).aestronglyMeasurable
      (fun y => hfb (x, y))).integrable (by norm_num)
  have hxgI : ∀ x, Integrable (fun y => g (x, y)) μ₂ := fun x =>
    (memLp_two_of_bounded _ _ (hg.comp measurable_prodMk_left).aestronglyMeasurable
      (fun y => hgb (x, y))).integrable (by norm_num)
  have hxfL2 : ∀ x, MemLp (fun y => f (x, y)) 2 μ₂ := fun x =>
    memLp_two_of_bounded _ _ (hf.comp measurable_prodMk_left).aestronglyMeasurable
      (fun y => hfb (x, y))
  have hxgL2 : ∀ x, MemLp (fun y => g (x, y)) 2 μ₂ := fun x =>
    memLp_two_of_bounded _ _ (hg.comp measurable_prodMk_left).aestronglyMeasurable
      (fun y => hgb (x, y))
  -- Bounds on the marginal-in-y functions, via the reusable helper.
  have hboundf : ∀ x, |∫ y, f (x, y) ∂μ₂| ≤ 1 := fun x =>
    abs_integral_le_one_of_bounded μ₂ _ (hxfI x) (fun y => hfb (x, y))
  have hboundg : ∀ x, |∫ y, g (x, y) ∂μ₂| ≤ 1 := fun x =>
    abs_integral_le_one_of_bounded μ₂ _ (hxgI x) (fun y => hgb (x, y))
  have hboundfg : ∀ x, |(∫ y, f (x, y) ∂μ₂) * (∫ y, g (x, y) ∂μ₂)| ≤ 1 := fun x => by
    rw [abs_mul]
    calc |∫ y, f (x, y) ∂μ₂| * |∫ y, g (x, y) ∂μ₂| ≤ 1 * 1 :=
          mul_le_mul (hboundf x) (hboundg x) (abs_nonneg _) (by norm_num)
      _ = 1 := by ring
  -- Unfold each slice covariance via `covariance_eq_sub`.
  have hslice : ∀ x, covariance (fun y => f (x, y)) (fun y => g (x, y)) μ₂
      = (∫ y, f (x, y) * g (x, y) ∂μ₂) - (∫ y, f (x, y) ∂μ₂) * (∫ y, g (x, y) ∂μ₂) := by
    intro x
    rw [covariance_eq_sub (hxfL2 x) (hxgL2 x)]
    simp only [Pi.mul_apply]
  have hRHS1 : ∫ x, covariance (fun y => f (x, y)) (fun y => g (x, y)) μ₂ ∂μ₁
      = (∫ x, ∫ y, f (x, y) * g (x, y) ∂μ₂ ∂μ₁)
        - ∫ x, (∫ y, f (x, y) ∂μ₂) * (∫ y, g (x, y) ∂μ₂) ∂μ₁ := by
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hslice)]
    have hmulI : Integrable (fun x => (∫ y, f (x, y) ∂μ₂) * (∫ y, g (x, y) ∂μ₂)) μ₁ :=
      (memLp_two_of_bounded μ₁ _ (hbarfI.aestronglyMeasurable.mul hbargI.aestronglyMeasurable)
        hboundfg).integrable (by norm_num)
    exact integral_sub hbarfgI hmulI
  -- Unfold the covariance of the partial expectations.
  have hbarfL2 : MemLp (fun x => ∫ y, f (x, y) ∂μ₂) 2 μ₁ :=
    memLp_two_of_bounded μ₁ _ hbarfI.aestronglyMeasurable hboundf
  have hbargL2 : MemLp (fun x => ∫ y, g (x, y) ∂μ₂) 2 μ₁ :=
    memLp_two_of_bounded μ₁ _ hbargI.aestronglyMeasurable hboundg
  have hRHS2 : covariance (fun x => ∫ y, f (x, y) ∂μ₂) (fun x => ∫ y, g (x, y) ∂μ₂) μ₁
      = (∫ x, (∫ y, f (x, y) ∂μ₂) * (∫ y, g (x, y) ∂μ₂) ∂μ₁)
        - (∫ x, ∫ y, f (x, y) ∂μ₂ ∂μ₁) * (∫ x, ∫ y, g (x, y) ∂μ₂ ∂μ₁) := by
    rw [covariance_eq_sub hbarfL2 hbargL2]
    simp only [Pi.mul_apply]
  have hcov : covariance f g (μ₁.prod μ₂)
      = (∫ p, f p * g p ∂μ₁.prod μ₂) - (∫ p, f p ∂μ₁.prod μ₂) * (∫ p, g p ∂μ₁.prod μ₂) := by
    rw [covariance_eq_sub hfL2 hgL2]
    simp only [Pi.mul_apply]
  rw [hcov, hFubfg, hFubf, hFubg, hRHS1, hRHS2]
  ring

end SteinGate
