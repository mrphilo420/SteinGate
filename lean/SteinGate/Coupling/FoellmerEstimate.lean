/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Föllmer (1982) covariance estimate, derived from a finite Gibbs density

**Main result.** *Derive `FoellmerCovarianceHypothesis` (`FoellmerBridge.lean`) — previously a
named, unproven interface hypothesis — as an honest theorem for any strictly-positive finite
Gibbs density satisfying Dobrushin's summability condition, following Föllmer (1982)'s own
elementary "method of estimates" proof (not the heavier Wasserstein/Markov-chain machinery of
later expositions).*

## Why the finite case is fully elementary

Föllmer's argument (`references/A covariance estimate for Gibbs measures.pdf`, §§1–2) needs three
structural facts about a Gibbs measure `μ` with single-site conditional probabilities `μᵢ(·|x)`:
(1.1) `μᵢ(·|x)` doesn't depend on `xᵢ`; (1.2) a continuity/quasilocality condition (only needed
when the index set is infinite — Föllmer's own remark: *"When `I` is a finite set, every function
is local"*); (1.3) the DLR/tower-property consistency `∫f dμ = ∫[∫f dμ̄ᵢ(·|x)]μ(dx)`.

On a **finite** configuration space `ι → S` with an **explicit, strictly-positive** probability
mass function `p`, none of these are hypotheses: `μᵢ(·|x) := p(update x i ·)/(normalizer)` is
just the actual (elementary, Bayes-rule) conditional distribution of `p`, so (1.1) and (1.3) are
provable lemmas (`condProb_indep_of_agree`, `resampleE_tower`), and (1.2) is vacuous (every
function on a finite space is trivially "local"). The **only** genuine hypothesis left is
Dobrushin's summability condition `sup_k Σᵢ C_ik < 1` (0.2) — a finite, checkable inequality about
the concrete `p`, on the same footing as every other named hypothesis in this project.

## What this file proves (Föllmer §§1–2, faithfully)

* **Lemma 2.3** (`isEstimate_mul_add`): if `a` is an "estimate" for `(p,q)` (a bound
  `|Σ p f − Σ q f| ≤ Σᵢ aᵢ·δᵢ(f)`), then so is `a·C + b`, where `C` is Dobrushin's interaction
  matrix and `bₖ` bounds the site-`k` conditional-law discrepancy between `p` and `q`. Proved by
  finite induction over an enumeration of `ι` (Föllmer's own argument), using only the tower
  property.
* **Theorem 2.4** (`dobrushin_comparison`): the `n → ∞` limit, giving
  `|Σ p f − Σ q f| ≤ Σ (bD)ᵢδᵢ(f)` where `D = Σₙ Cⁿ`, under Dobrushin's summability condition.
* **Theorem 1.5 / eq 0.3** (`follmer_covariance_estimate`): applying the comparison theorem to
  `(p, q) = (p, g·p)` and bounding `bₖ ≤ ¼δₖ(g)` via the classical Fréchet–Hoeffding 1/4 bound
  (already in `lean/SteinGate/Frechet.lean`) gives Föllmer's covariance estimate
  `|Cov_p(f,g)| ≤ ¼ Σᵢₖ δᵢ(f)·D_ik·δₖ(g)`.

**Reference.** H. Föllmer (1982), "A covariance estimate for Gibbs measures," *J. Funct. Anal.*
**46**, 387–395, §§0–2.
-/
import Mathlib
import SteinGate.Lattice.Frechet

namespace SteinGate

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {S : Type*} [Fintype S] [Nonempty S]

/-! ## Finite configuration space and per-site oscillation -/

/-- A finite configuration: an assignment of a state in `S` to each site in `ι`. -/
abbrev FinConfig (ι S : Type*) := ι → S

/-- **Per-site oscillation `δᵢ(f)`** (Föllmer 1982 eq 0.2, real-valued since `FinConfig ι S` is a
`Fintype`): the maximum of `|f x − f y|` over pairs `x, y` agreeing off site `i`. Parametrized as
`(a, b, z) ↦ (update z i a, update z i b)`, which ranges over exactly the agreeing-off-`i` pairs
as `z` ranges over the shared off-`i` part and `a, b` range over the two `i`-values. -/
noncomputable def finOsc (i : ι) (f : FinConfig ι S → ℝ) : ℝ :=
  Finset.sup' (Finset.univ : Finset (S × S × FinConfig ι S)) Finset.univ_nonempty
    (fun p : S × S × FinConfig ι S =>
      |f (Function.update p.2.2 i p.1) - f (Function.update p.2.2 i p.2.1)|)

omit [Nonempty ι] in
/-- **`finOsc` is nonnegative.** -/
theorem finOsc_nonneg (i : ι) (f : FinConfig ι S → ℝ) : 0 ≤ finOsc i f := by
  obtain ⟨s0⟩ := (inferInstance : Nonempty S)
  obtain ⟨z0⟩ := (inferInstance : Nonempty (FinConfig ι S))
  unfold finOsc
  refine le_trans (abs_nonneg (f (Function.update z0 i s0) - f (Function.update z0 i s0))) ?_
  exact Finset.le_sup' (f := fun p : S × S × FinConfig ι S =>
      |f (Function.update p.2.2 i p.1) - f (Function.update p.2.2 i p.2.1)|)
    (Finset.mem_univ (s0, s0, z0))

omit [Nonempty ι] in
/-- **`finOsc` bounds the difference for any agreeing-off-`i` pair.** If `x` and `y` agree off
site `i`, then `|f x - f y| ≤ finOsc i f`. -/
theorem abs_sub_le_finOsc (i : ι) (f : FinConfig ι S → ℝ) (x y : FinConfig ι S)
    (hxy : ∀ j, j ≠ i → x j = y j) : |f x - f y| ≤ finOsc i f := by
  have hx : x = Function.update y i (x i) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]; exact hxy j hj
  have hy : y = Function.update y i (y i) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]
  unfold finOsc
  calc |f x - f y|
      = |f (Function.update y i (x i)) - f (Function.update y i (y i))| := by rw [← hx, ← hy]
    _ ≤ _ := Finset.le_sup' (f := fun p : S × S × FinConfig ι S =>
        |f (Function.update p.2.2 i p.1) - f (Function.update p.2.2 i p.2.1)|)
      (Finset.mem_univ (x i, y i, y))

/-! ## A sharp reference-point bound (general, standalone)

Companion to `lean/SteinGate/manuscript/elsarticle_refpoint/reference_point_bound.tex`, Proposition
2.2 ("Sharp reference-point bound"). This is the general combinatorial fact that lets
`dobrushinC`/`dobrushinB` below bake in Föllmer's own `½‖·‖₁` normalization exactly, rather than
a factor-`2`-looser bound. Proved standalone and independently of the rest of this file
(decompose-verify method) before being wired into `finOsc_resampleE_le` /
`abs_resampleE_sub_le`. -/

/-- **Sharp reference-point bound** (Proposition 2.2 of the companion note): if `Δ : ι' → ℝ`
sums to zero over a finite `ι'`, then for any `h : ι' → ℝ` whose oscillation is bounded by `C`
(i.e. `|h s - h t| ≤ C` for all `s, t`), `|Σ Δ·h| ≤ (1/2)·(Σ|Δ|)·C`. The constant `1/2` is sharp
(tight at `ι' = {1,2}`, `Δ 1 = 1 = -Δ 2`, `h 1 = 1`, `h 2 = 0`, both sides equal `1`). Proved by
splitting `ι'` into the positive-mass set `P := {t : 0 < Δ t}` and negative-mass set
`N := {t : Δ t < 0}` (with `m := Σ_P Δ`, so `Σ_N Δ = -m` and `Σ|Δ| = 2m` since `Σ Δ = 0`), then
bounding the *unnormalized* cross double sum `T := Σ_{t∈P}Σ_{s∈N} Δt·(-Δs)·(h t - h s)`, which
equals `m·(Σ_P Δ·h + Σ_N Δ·h)` by direct expansion and is `≤ m²·C` by the triangle inequality and
the oscillation bound — this "unnormalized double sum, divide at the very end" route avoids
needing any min/max-of-Finset lemma or explicit weight-normalization division mid-proof. -/
theorem abs_sum_mul_le_half_sum_abs_mul {ι' : Type*} [Fintype ι'] (Δ h : ι' → ℝ)
    (hzero : ∑ t, Δ t = 0) (C : ℝ) (hosc : ∀ s t : ι', |h s - h t| ≤ C) :
    |∑ t, Δ t * h t| ≤ (1/2) * (∑ t : ι', |Δ t|) * C := by
  classical
  set P : Finset ι' := Finset.univ.filter (fun t => 0 < Δ t) with hP_def
  set N : Finset ι' := Finset.univ.filter (fun t => Δ t < 0) with hN_def
  set m : ℝ := ∑ t ∈ P, Δ t with hm_def
  have hPN_disj : Disjoint P N := by
    rw [Finset.disjoint_filter]
    intro t _ hPt
    linarith
  have hzero_pointwise : ∀ t, t ∉ P ∪ N → Δ t = 0 := by
    intro t ht
    simp only [Finset.mem_union, hP_def, hN_def, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or] at ht
    obtain ⟨h1, h2⟩ := ht
    push Not at h1 h2
    exact le_antisymm h1 h2
  have hsum_Δh : ∑ t ∈ P ∪ N, Δ t * h t = ∑ t : ι', Δ t * h t := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ ht
    rw [hzero_pointwise t ht, zero_mul]
  have hsum_absΔ : ∑ t ∈ P ∪ N, |Δ t| = ∑ t : ι', |Δ t| := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ ht
    rw [hzero_pointwise t ht, abs_zero]
  have hsum_Δ : ∑ t ∈ P ∪ N, Δ t = ∑ t : ι', Δ t := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ ht
    exact hzero_pointwise t ht
  have hsum_Δh' : ∑ t ∈ P, Δ t * h t + ∑ t ∈ N, Δ t * h t = ∑ t : ι', Δ t * h t := by
    rw [← Finset.sum_union hPN_disj]; exact hsum_Δh
  have hsum_absΔ' : ∑ t ∈ P, |Δ t| + ∑ t ∈ N, |Δ t| = ∑ t : ι', |Δ t| := by
    rw [← Finset.sum_union hPN_disj]; exact hsum_absΔ
  have hsum_Δ' : ∑ t ∈ P, Δ t + ∑ t ∈ N, Δ t = 0 := by
    rw [← Finset.sum_union hPN_disj, hsum_Δ, hzero]
  have hN_sum : ∑ t ∈ N, Δ t = -m := by
    rw [hm_def]; linarith [hsum_Δ']
  have hP_abs : ∑ t ∈ P, |Δ t| = m := by
    rw [hm_def]
    exact Finset.sum_congr rfl (fun t ht => abs_of_pos (Finset.mem_filter.mp ht).2)
  have hN_abs : ∑ t ∈ N, |Δ t| = m := by
    have hstep : ∑ t ∈ N, |Δ t| = ∑ t ∈ N, (-Δ t) :=
      Finset.sum_congr rfl (fun t ht => abs_of_neg (Finset.mem_filter.mp ht).2)
    rw [hstep, Finset.sum_neg_distrib, hN_sum, neg_neg]
  have hm_nonneg : 0 ≤ m := hP_abs ▸ Finset.sum_nonneg (fun t _ => abs_nonneg _)
  set SP : ℝ := ∑ t ∈ P, Δ t * h t with hSP_def
  set SN : ℝ := ∑ t ∈ N, Δ t * h t with hSN_def
  have hkey : |SP + SN| ≤ m * C := by
    rcases eq_or_lt_of_le hm_nonneg with hm0 | hm_pos
    · -- `m = 0`: both `P` and `N` are empty, so `SP = SN = 0`.
      have hP_empty : P = ∅ := by
        by_contra hne
        have hne' : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
        have hPpos : 0 < m := hm_def ▸ Finset.sum_pos
          (fun t ht => (Finset.mem_filter.mp ht).2) hne'
        linarith [hm0]
      have hN_empty : N = ∅ := by
        by_contra hne
        have hne' : N.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
        have hNpos : 0 < ∑ t ∈ N, (-Δ t) := Finset.sum_pos
          (fun t ht => by linarith [(Finset.mem_filter.mp ht).2]) hne'
        rw [Finset.sum_neg_distrib, hN_sum] at hNpos
        linarith [hm0]
      have hSP0 : SP = 0 := by rw [hSP_def, hP_empty]; simp
      have hSN0 : SN = 0 := by rw [hSN_def, hN_empty]; simp
      rw [hSP0, hSN0, add_zero, abs_zero, ← hm0, zero_mul]
    · -- `m > 0`: bound the unnormalized cross double sum `T`.
      set T : ℝ := ∑ t ∈ P, ∑ s ∈ N, Δ t * (-Δ s) * (h t - h s) with hT_def
      have hA : ∑ s ∈ N, (-Δ s) = m := by
        rw [Finset.sum_neg_distrib, hN_sum, neg_neg]
      have hB : ∑ s ∈ N, (-Δ s) * h s = -SN := by
        rw [hSN_def]
        rw [show (∑ s ∈ N, -Δ s * h s) = -(∑ s ∈ N, Δ s * h s) from by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun s _ => by ring)]
      have hinner : ∀ t ∈ P, ∑ s ∈ N, Δ t * (-Δ s) * (h t - h s)
          = Δ t * h t * m + Δ t * SN := by
        intro t _
        have hexp : ∑ s ∈ N, Δ t * (-Δ s) * (h t - h s)
            = Δ t * h t * (∑ s ∈ N, (-Δ s)) - Δ t * (∑ s ∈ N, (-Δ s) * h s) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun s _ => by ring)
        rw [hexp, hA, hB]; ring
      have hpart1 : ∑ t ∈ P, Δ t * h t * m = m * SP := by
        rw [← Finset.sum_mul, ← hSP_def]; ring
      have hpart2 : ∑ t ∈ P, Δ t * SN = SN * m := by
        rw [← Finset.sum_mul, ← hm_def]; ring
      have hT_eq : T = m * (SP + SN) := by
        have hsplit : T = ∑ t ∈ P, Δ t * h t * m + ∑ t ∈ P, Δ t * SN := by
          rw [hT_def, Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
        rw [hsplit, hpart1, hpart2]; ring
      have hdouble : ∑ t ∈ P, ∑ s ∈ N, |Δ t| * |Δ s| * C = m * m * C := by
        have h1 : (∑ t ∈ P, |Δ t|) * (∑ s ∈ N, |Δ s|) = ∑ t ∈ P, ∑ s ∈ N, |Δ t| * |Δ s| :=
          Finset.sum_mul_sum P N (fun t => |Δ t|) (fun s => |Δ s|)
        have h2 : (∑ t ∈ P, ∑ s ∈ N, |Δ t| * |Δ s|) * C
            = ∑ t ∈ P, ∑ s ∈ N, |Δ t| * |Δ s| * C := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun t _ => by rw [Finset.sum_mul])
        rw [← h2, ← h1, hP_abs, hN_abs]
      have hT_abs : |T| ≤ m * m * C := by
        rw [← hdouble]
        calc |T| ≤ ∑ t ∈ P, |∑ s ∈ N, Δ t * (-Δ s) * (h t - h s)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t ∈ P, ∑ s ∈ N, |Δ t * (-Δ s) * (h t - h s)| :=
              Finset.sum_le_sum (fun t _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ t ∈ P, ∑ s ∈ N, |Δ t| * |Δ s| * C := by
              refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun s _ => ?_
              rw [abs_mul, abs_mul, abs_neg]
              exact mul_le_mul_of_nonneg_left (hosc t s) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      rw [hT_eq, abs_mul, abs_of_pos hm_pos] at hT_abs
      have hT_abs' : m * |SP + SN| ≤ m * (m * C) := by
        rw [← mul_assoc]; exact hT_abs
      exact le_of_mul_le_mul_left hT_abs' hm_pos
  rw [← hsum_Δh']
  have hsum_absΔ2 : ∑ t : ι', |Δ t| = 2 * m := by
    rw [← hsum_absΔ', hP_abs, hN_abs]; ring
  rw [hsum_absΔ2]
  have hCeq : (1/2 : ℝ) * (2 * m) * C = m * C := by ring
  rw [hCeq]
  exact hkey

/-! ## Finite probability, conditional resampling, and the automatic tower property

For an explicit, everywhere-positive `p : FinConfig ι S → ℝ` summing to `1`, the single-site
conditional distribution `condProb p i x` is just the ordinary Bayes-rule conditional law of `p`
— computed directly from `p`, not assumed. Consequently `resampleE_tower` (the DLR/tower-property
consistency Föllmer's condition (1.3) demands) is a *provable* lemma, not a hypothesis. -/

section FiniteProb

variable (p : FinConfig ι S → ℝ)

/-- **Unnormalized conditional weight**: the `p`-mass of the configuration obtained from `x` by
resetting site `i` to `s`. -/
def condWeight (i : ι) (x : FinConfig ι S) (s : S) : ℝ := p (Function.update x i s)

/-- **The conditional normalizer** (the off-`i` marginal mass at `x`'s off-`i` values). -/
def condNorm (i : ι) (x : FinConfig ι S) : ℝ := ∑ s : S, condWeight p i x s

omit [Fintype ι] [Nonempty ι] [Fintype S] [Nonempty S] in
/-- **`condWeight` and `condNorm` depend on `x` only through its off-`i` part.** -/
theorem condWeight_indep_of_agree (i : ι) (x y : FinConfig ι S) (hxy : ∀ j, j ≠ i → x j = y j)
    (s : S) : condWeight p i x s = condWeight p i y s := by
  unfold condWeight
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact hxy j hj

omit [Fintype ι] [Nonempty ι] [Nonempty S] in
theorem condNorm_indep_of_agree (i : ι) (x y : FinConfig ι S) (hxy : ∀ j, j ≠ i → x j = y j) :
    condNorm p i x = condNorm p i y := by
  unfold condNorm
  exact Finset.sum_congr rfl fun s _ => condWeight_indep_of_agree p i x y hxy s

omit [Fintype ι] [Nonempty ι] [Nonempty S] in
theorem condNorm_pos (hp_pos : ∀ x, 0 < p x) (i : ι) (x : FinConfig ι S) :
    0 < condNorm p i x := by
  unfold condNorm
  have heq : condWeight p i x (x i) = p x := by
    unfold condWeight; congr 1; funext j; by_cases hj : j = i <;> simp [hj]
  calc (0:ℝ) < condWeight p i x (x i) := heq ▸ hp_pos x
    _ ≤ ∑ s : S, condWeight p i x s :=
      Finset.single_le_sum (fun s _ => (hp_pos _).le) (Finset.mem_univ (x i))

omit [Fintype ι] [Nonempty ι] [Nonempty S] in
/-- **The single-site conditional probability** `condProb p i x s`: the Bayes-rule conditional
law of site `i` given `x`'s off-`i` values, i.e. `p(update x i s) / condNorm p i x`. -/
noncomputable def condProb (i : ι) (x : FinConfig ι S) (s : S) : ℝ :=
  condWeight p i x s / condNorm p i x

omit [Fintype ι] [Nonempty ι] [Nonempty S] in
theorem condProb_nonneg (hp_pos : ∀ x, 0 < p x) (i : ι) (x : FinConfig ι S) (s : S) :
    0 ≤ condProb p i x s :=
  div_nonneg (hp_pos _).le (condNorm_pos p hp_pos i x).le

omit [Fintype ι] [Nonempty ι] [Nonempty S] in
theorem condProb_sum_one (hp_pos : ∀ x, 0 < p x) (i : ι) (x : FinConfig ι S) :
    ∑ s : S, condProb p i x s = 1 := by
  unfold condProb
  rw [← Finset.sum_div, div_eq_one_iff_eq (condNorm_pos p hp_pos i x).ne']
  rfl

omit [Fintype ι] [Nonempty ι] [Nonempty S] in
/-- **`condProb` depends on `x` only through its off-`i` part** — Föllmer's condition (1.1),
automatic here. -/
theorem condProb_indep_of_agree (i : ι) (x y : FinConfig ι S) (hxy : ∀ j, j ≠ i → x j = y j)
    (s : S) : condProb p i x s = condProb p i y s := by
  unfold condProb
  rw [condWeight_indep_of_agree p i x y hxy, condNorm_indep_of_agree p i x y hxy]

/-- **The resampling expectation** `resampleE p i x f`: the expectation of `f` after resampling
site `i` at `x` according to its conditional law (Föllmer's `∫f dμ̄ᵢ(·|x)`). -/
noncomputable def resampleE (i : ι) (x : FinConfig ι S) (f : FinConfig ι S → ℝ) : ℝ :=
  ∑ s : S, condProb p i x s * f (Function.update x i s)

/-- **A custom one-coordinate split equivalence** (self-contained, so its unfolding behavior is
fully under our control rather than depending on guessing Mathlib's `Equiv.funSplitAt`
simp-lemma names): pairs a configuration with `(its i-th value, its off-i part)`. -/
def splitAt (i : ι) : FinConfig ι S ≃ S × ({j // j ≠ i} → S) where
  toFun x := (x i, fun j => x j.1)
  invFun q j := if h : j = i then q.1 else q.2 ⟨j, h⟩
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv q := by
    obtain ⟨s, w⟩ := q
    have h1 : (if h : i = i then s else w ⟨i, h⟩) = s := by simp
    have h2 : ∀ j : {j // j ≠ i}, (if h : (j : ι) = i then s else w ⟨(j : ι), h⟩) = w j := by
      intro j; rw [dite_eq_right j.2]
    exact Prod.ext h1 (funext h2)

omit [Fintype ι] [Nonempty ι] [Fintype S] [Nonempty S] in
@[simp] theorem splitAt_symm_apply_eq (i : ι) (s : S) (w : {j // j ≠ i} → S) :
    (splitAt (S := S) i).symm (s, w) i = s := by simp [splitAt]

omit [Fintype ι] [Nonempty ι] [Fintype S] [Nonempty S] in
theorem splitAt_symm_apply_ne (i : ι) (s : S) (w : {j // j ≠ i} → S) (j : ι) (hj : j ≠ i) :
    (splitAt (S := S) i).symm (s, w) j = w ⟨j, hj⟩ := by simp [splitAt, hj]

omit [Fintype ι] [Nonempty ι] [Fintype S] [Nonempty S] in
/-- **`Function.update` factors through `splitAt`**: setting site `i` of `x` to `t` is exactly
reassembling `t` with `x`'s off-`i` part. The crux fact that lets the tower-property sum be
reindexed cleanly through `splitAt`. -/
theorem update_eq_splitAt_symm (i : ι) (x : FinConfig ι S) (t : S) :
    Function.update x i t = (splitAt i).symm (t, fun j => x j.1) := by
  funext j
  by_cases h : j = i
  · subst h; simp [splitAt]
  · rw [Function.update_of_ne h, splitAt_symm_apply_ne i t (fun j => x j.1) j h]

omit [Nonempty ι] in
/-- **The tower property / DLR consistency** (Föllmer's condition (1.3)) — automatic for an
explicit finite `p`: resampling any single site and re-averaging over `p` recovers the same
expectation, `Σ p(x)·resampleE(i,x,f) = Σ p(x)·f(x)`. In the general (infinite/abstract)
Gibbs-measure setting this consistency must be *assumed*; here, since `p` is an explicit finite
density, it is the ordinary Bayes-rule tower property and is *proved* directly: reindex the sum
through `splitAt` (site value `s`, off-`i` part `w`), then for fixed `w` the resampling weights
`condProb` collapse via `condNorm`'s own definition, leaving the two sides equal termwise. -/
theorem resampleE_tower (hp_pos : ∀ x, 0 < p x) (i : ι) (f : FinConfig ι S → ℝ) :
    ∑ x : FinConfig ι S, p x * resampleE p i x f = ∑ x : FinConfig ι S, p x * f x := by
  classical
  rw [← Equiv.sum_comp (splitAt i).symm (fun x => p x * f x),
      ← Equiv.sum_comp (splitAt i).symm (fun x => p x * resampleE p i x f),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  set x0 : S → FinConfig ι S := fun s => (splitAt i).symm (s, w) with hx0_def
  have hupd' : ∀ s t : S, Function.update (x0 s) i t = x0 t := by
    intro s t
    rw [update_eq_splitAt_symm i (x0 s) t]
    refine congrArg (splitAt i).symm (Prod.ext rfl ?_)
    funext j
    change (x0 s) j.1 = w j
    exact splitAt_symm_apply_ne i s w j.1 j.2
  have hcp : ∀ s t : S, condProb p i (x0 s) t = p (x0 t) / condNorm p i (x0 s) := by
    intro s t
    unfold condProb condWeight
    rw [hupd' s t]
  have hN_indep : ∀ s s' : S, condNorm p i (x0 s) = condNorm p i (x0 s') := by
    intro s s'
    apply condNorm_indep_of_agree
    intro j hj
    change (splitAt i).symm (s, w) j = (splitAt i).symm (s', w) j
    rw [splitAt_symm_apply_ne i s w j hj, splitAt_symm_apply_ne i s' w j hj]
  set N : ℝ := condNorm p i (x0 (Classical.arbitrary S)) with hN_def
  have hN_eq : ∀ s, condNorm p i (x0 s) = N := fun s => hN_indep s (Classical.arbitrary S)
  have hNpos : 0 < N :=
    hN_eq (Classical.arbitrary S) ▸ condNorm_pos p hp_pos i (x0 (Classical.arbitrary S))
  have hweight : ∀ s : S, condWeight p i (x0 (Classical.arbitrary S)) s = p (x0 s) := by
    intro s
    unfold condWeight
    rw [hupd' (Classical.arbitrary S) s]
  have hN_sum : N = ∑ s : S, p (x0 s) := by
    rw [hN_def]
    show condNorm p i (x0 (Classical.arbitrary S)) = _
    unfold condNorm
    exact Finset.sum_congr rfl fun s _ => hweight s
  calc ∑ s : S, p (x0 s) * resampleE p i (x0 s) f
      = ∑ s : S, p (x0 s) * ∑ t : S, (p (x0 t) / N) * f (x0 t) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        unfold resampleE
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hcp s t, hN_eq s, hupd' s t]
    _ = (∑ s : S, p (x0 s)) * ∑ t : S, (p (x0 t) / N) * f (x0 t) := by rw [Finset.sum_mul]
    _ = N * ∑ t : S, (p (x0 t) / N) * f (x0 t) := by rw [← hN_sum]
    _ = ∑ t : S, N * ((p (x0 t) / N) * f (x0 t)) := by rw [Finset.mul_sum]
    _ = ∑ t : S, p (x0 t) * f (x0 t) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        field_simp

omit [Fintype ι] [Nonempty ι] [Nonempty S] in
/-- **`resampleE p k · f` does not depend on the resampled coordinate `k`**: since `condProb`
depends only on the off-`k` part (`condProb_indep_of_agree`) and the resampling always
overwrites site `k`, two configurations differing only at `k` give the same resampled
expectation. Hence its oscillation at `k` is `0`. -/
theorem resampleE_indep_at (_hp_pos : ∀ x, 0 < p x) (k : ι) (f : FinConfig ι S → ℝ)
    (x y : FinConfig ι S) (hxy : ∀ j, j ≠ k → x j = y j) :
    resampleE p k x f = resampleE p k y f := by
  unfold resampleE
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [condProb_indep_of_agree p k x y hxy s]
  congr 2
  funext j
  by_cases hj : j = k
  · subst hj; simp
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact hxy j hj

omit [Nonempty ι] in
theorem finOsc_resampleE_self (hp_pos : ∀ x, 0 < p x) (k : ι) (f : FinConfig ι S → ℝ) :
    finOsc k (fun x => resampleE p k x f) = 0 := by
  obtain ⟨s0⟩ := (inferInstance : Nonempty S)
  obtain ⟨z0⟩ := (inferInstance : Nonempty (FinConfig ι S))
  have hle : finOsc k (fun x => resampleE p k x f) ≤ 0 := by
    apply Finset.sup'_le
    rintro ⟨a, b, z⟩ -
    have := resampleE_indep_at p hp_pos k f (Function.update z k a) (Function.update z k b)
      (fun j hj => by rw [Function.update_of_ne hj, Function.update_of_ne hj])
    simp [this]
  linarith [hle, abs_nonneg (resampleE p k (Function.update z0 k s0) f
    - resampleE p k (Function.update z0 k s0) f), finOsc_nonneg k (fun x => resampleE p k x f)]

/-- **Dobrushin's interaction matrix** `C i k` (Föllmer's own eq 0.1 normalization, `½‖·‖₁`,
built in exactly — no longer a factor-`2`-looser substitute): the total-variation-type
sensitivity of site-`k`'s conditional law to a change at site `i`,
`sup{½‖condProb(k,x,·) − condProb(k,y,·)‖₁ : x = y off i}`. The built-in `½` is exactly
Föllmer's, via the sharp reference-point bound (`abs_sum_mul_le_half_sum_abs_mul` above): every
downstream bound built from `dobrushinC` (the `D` matrix, the final covariance estimate) now
matches Föllmer's own sharp constant, and the summability hypothesis `Σᵢ C_ik < 1` this file
ultimately needs is exactly Föllmer's own condition (0.2), not a stronger one. -/
noncomputable def dobrushinC (i k : ι) : ℝ :=
  Finset.sup' (Finset.univ : Finset (S × S × FinConfig ι S)) Finset.univ_nonempty
    (fun q : S × S × FinConfig ι S =>
      (1/2) * ∑ t : S,
        |condProb p k (Function.update q.2.2 i q.1) t
          - condProb p k (Function.update q.2.2 i q.2.1) t|)

omit [Nonempty ι] in
/-- **`dobrushinC` is nonnegative.** -/
theorem dobrushinC_nonneg (i k : ι) : 0 ≤ dobrushinC p i k := by
  obtain ⟨s0⟩ := (inferInstance : Nonempty S)
  obtain ⟨z0⟩ := (inferInstance : Nonempty (FinConfig ι S))
  have hterm : (0:ℝ) ≤ (1/2) * ∑ t : S,
      |condProb p k (Function.update z0 i s0) t - condProb p k (Function.update z0 i s0) t| :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun t _ => abs_nonneg _)
  exact hterm.trans (Finset.le_sup'
    (fun q : S × S × FinConfig ι S => (1/2) * ∑ t : S,
      |condProb p k (Function.update q.2.2 i q.1) t
        - condProb p k (Function.update q.2.2 i q.2.1) t|)
    (Finset.mem_univ (s0, s0, z0)))

omit [Nonempty ι] in
/-- **The oscillation-transfer bound** (Föllmer's key single-site estimate, used inside Lemma
2.3): resampling site `k` can only introduce an `i`-dependence bounded by Dobrushin's `C i k`
times the original `k`-oscillation, on top of the original `i`-oscillation. Proved via the sharp
reference-point bound (`abs_sum_mul_le_half_sum_abs_mul`): writing `Δₜ := condProb(k,x,t) −
condProb(k,y,t)` (which sums to `0` over `t`) and `h := fun t ↦ f(update y k t)` (whose
oscillation over `t` is bounded by `finOsc k f`), `|Σₜ Δₜ h(t)| ≤ ½(Σₜ|Δₜ|)·finOsc k f`, and
`½Σₜ|Δₜ|` is exactly the (sup'-bounded) `dobrushinC p i k`. -/
theorem finOsc_resampleE_le (hp_pos : ∀ x, 0 < p x) (i k : ι) (hik : i ≠ k)
    (f : FinConfig ι S → ℝ) :
    finOsc i (fun x => resampleE p k x f) ≤ finOsc i f + dobrushinC p i k * finOsc k f := by
  apply Finset.sup'_le
  rintro ⟨a, b, z⟩ -
  set x := Function.update z i a with hx_def
  set y := Function.update z i b with hy_def
  have hxy : ∀ j, j ≠ i → x j = y j := by
    intro j hj
    rw [hx_def, hy_def, Function.update_of_ne hj, Function.update_of_ne hj]
  change |resampleE p k x f - resampleE p k y f| ≤ finOsc i f + dobrushinC p i k * finOsc k f
  have hupd_agree : ∀ t : S, ∀ j, j ≠ i → Function.update x k t j = Function.update y k t j := by
    intro t j hj
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [Function.update_of_ne hjk, Function.update_of_ne hjk]; exact hxy j hj
  set g : S → ℝ := fun t => f (Function.update y k t) with hg_def
  have hstep1 : |resampleE p k x f - ∑ t : S, condProb p k x t * f (Function.update y k t)|
      ≤ finOsc i f := by
    unfold resampleE
    rw [← Finset.sum_sub_distrib]
    calc |∑ t : S, (condProb p k x t * f (Function.update x k t)
            - condProb p k x t * f (Function.update y k t))|
        ≤ ∑ t : S, |condProb p k x t * f (Function.update x k t)
            - condProb p k x t * f (Function.update y k t)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t : S, condProb p k x t * |f (Function.update x k t) - f (Function.update y k t)| := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (condProb_nonneg p hp_pos k x t)]
      _ ≤ ∑ t : S, condProb p k x t * finOsc i f := by
          refine Finset.sum_le_sum fun t _ => ?_
          exact mul_le_mul_of_nonneg_left
            (abs_sub_le_finOsc i f _ _ (hupd_agree t)) (condProb_nonneg p hp_pos k x t)
      _ = finOsc i f := by rw [← Finset.sum_mul, condProb_sum_one p hp_pos k x, one_mul]
  have hstep2 : |∑ t : S, condProb p k x t * f (Function.update y k t)
      - ∑ t : S, condProb p k y t * f (Function.update y k t)| ≤ dobrushinC p i k * finOsc k f := by
    have hzero : ∑ t : S, (condProb p k x t - condProb p k y t) = 0 := by
      rw [Finset.sum_sub_distrib, condProb_sum_one p hp_pos k x, condProb_sum_one p hp_pos k y,
        sub_self]
    have hosc : ∀ s t : S,
        |f (Function.update y k s) - f (Function.update y k t)| ≤ finOsc k f := fun s t =>
      abs_sub_le_finOsc k f _ _
        (fun j hj => by rw [Function.update_of_ne hj, Function.update_of_ne hj])
    have hsharp := abs_sum_mul_le_half_sum_abs_mul
      (fun t : S => condProb p k x t - condProb p k y t)
      (fun t : S => f (Function.update y k t)) hzero (finOsc k f) hosc
    have hrewrite : ∑ t : S, (condProb p k x t - condProb p k y t) * f (Function.update y k t)
        = ∑ t : S, condProb p k x t * f (Function.update y k t)
          - ∑ t : S, condProb p k y t * f (Function.update y k t) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [hrewrite] at hsharp
    refine hsharp.trans ?_
    have hle : (1/2 : ℝ) * ∑ t : S, |condProb p k x t - condProb p k y t| ≤ dobrushinC p i k :=
      Finset.le_sup'
        (fun q : S × S × FinConfig ι S => (1/2) * ∑ t : S,
          |condProb p k (Function.update q.2.2 i q.1) t
            - condProb p k (Function.update q.2.2 i q.2.1) t|)
        (Finset.mem_univ (a, b, z))
    exact mul_le_mul_of_nonneg_right hle (finOsc_nonneg k f)
  have hstep2' : |∑ t : S, condProb p k x t * f (Function.update y k t) - resampleE p k y f|
      ≤ dobrushinC p i k * finOsc k f := by
    unfold resampleE
    exact hstep2
  calc |resampleE p k x f - resampleE p k y f|
      ≤ |resampleE p k x f - ∑ t : S, condProb p k x t * f (Function.update y k t)|
        + |∑ t : S, condProb p k x t * f (Function.update y k t) - resampleE p k y f| :=
        abs_sub_le _ _ _
    _ ≤ finOsc i f + dobrushinC p i k * finOsc k f := add_le_add hstep1 hstep2'

omit [Nonempty ι] in
/-- **Cross-density resampling discrepancy bound**: at a *fixed* configuration `x`, the gap
between resampling site `k` under `p`'s conditional law versus `q`'s is controlled by
*half* the total-variation distance between the two conditional laws (times the `k`-oscillation
of `f`) — Föllmer's own `½‖·‖₁` normalization, via the sharp reference-point bound
(`abs_sum_mul_le_half_sum_abs_mul`) applied to `Δ t := condProb p k x t - condProb q k x t`
(sums to `0`) and `h := fun t ↦ f(update x k t)` (oscillation over `t` bounded by `finOsc k f`). -/
theorem abs_resampleE_sub_le (hp_pos : ∀ x, 0 < p x) (q : FinConfig ι S → ℝ)
    (hq_pos : ∀ x, 0 < q x) (k : ι) (f : FinConfig ι S → ℝ) (x : FinConfig ι S) :
    |resampleE p k x f - resampleE q k x f|
      ≤ (1/2) * (∑ t : S, |condProb p k x t - condProb q k x t|) * finOsc k f := by
  have hzero : ∑ t : S, (condProb p k x t - condProb q k x t) = 0 := by
    rw [Finset.sum_sub_distrib, condProb_sum_one p hp_pos k x, condProb_sum_one q hq_pos k x,
      sub_self]
  have hosc : ∀ s t : S,
      |f (Function.update x k s) - f (Function.update x k t)| ≤ finOsc k f := fun s t =>
    abs_sub_le_finOsc k f _ _
      (fun j hj => by rw [Function.update_of_ne hj, Function.update_of_ne hj])
  have hsharp := abs_sum_mul_le_half_sum_abs_mul
    (fun t : S => condProb p k x t - condProb q k x t)
    (fun t : S => f (Function.update x k t)) hzero (finOsc k f) hosc
  have hrewrite : ∑ t : S, (condProb p k x t - condProb q k x t) * f (Function.update x k t)
      = resampleE p k x f - resampleE q k x f := by
    unfold resampleE
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rwa [hrewrite] at hsharp

/-- **Dobrushin's `b` coefficient** (Föllmer's `bₖ`, Föllmer's own `½‖·‖₁` normalization built in
exactly): the `q`-average, half-total-variation discrepancy between `p`'s and `q`'s site-`k`
conditional laws. -/
noncomputable def dobrushinB (q : FinConfig ι S → ℝ) (k : ι) : ℝ :=
  ∑ x : FinConfig ι S, q x * ((1/2) * ∑ t : S, |condProb p k x t - condProb q k x t|)

/-- **`a` is an estimate for `(p, q)`** (Föllmer eq 2.1): a coefficient vector bounding the gap
between the two densities' expectations by the per-site oscillation of any test function. -/
def IsEstimate (q : FinConfig ι S → ℝ) (a : ι → ℝ) : Prop :=
  ∀ f : FinConfig ι S → ℝ,
    |∑ x : FinConfig ι S, p x * f x - ∑ x : FinConfig ι S, q x * f x| ≤ ∑ i : ι, a i * finOsc i f

omit [Nonempty ι] in
/-- **Lemma 2.3's single-site inductive step** (Föllmer §2): if `α` is an estimate for `(p, q)`
with nonnegative entries, resampling one site `k` produces a new (still-nonneg-entry) estimate
that agrees with `α` off `k` and replaces the `k`-th entry by `Σᵢ αᵢ·C(i,k) + b(k)`. This is the
single step whose repeated application (Lemma 2.3's own finite induction, then Theorem 2.4's
`n → ∞` limit) builds the full Dobrushin comparison bound. -/
theorem isEstimate_step (hp_pos : ∀ x, 0 < p x) (q : FinConfig ι S → ℝ) (hq_pos : ∀ x, 0 < q x)
    (α : ι → ℝ) (hα_nonneg : ∀ i, 0 ≤ α i) (hα : IsEstimate p q α) (k : ι) :
    IsEstimate p q
      (Function.update α k (∑ i : ι, α i * dobrushinC p i k + dobrushinB p q k)) := by
  intro f
  set g : FinConfig ι S → ℝ := fun x => resampleE p k x f with hg_def
  set h : FinConfig ι S → ℝ := fun x => resampleE q k x f with hh_def
  have hp_tower : ∑ x : FinConfig ι S, p x * f x = ∑ x : FinConfig ι S, p x * g x :=
    (resampleE_tower p hp_pos k f).symm
  have hq_tower : ∑ x : FinConfig ι S, q x * f x = ∑ x : FinConfig ι S, q x * h x :=
    (resampleE_tower q hq_pos k f).symm
  have hqgh : ∑ x : FinConfig ι S, q x * g x - ∑ x : FinConfig ι S, q x * h x
      = ∑ x : FinConfig ι S, q x * (g x - h x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => (mul_sub _ _ _).symm
  have hsplit : ∑ x : FinConfig ι S, p x * f x - ∑ x : FinConfig ι S, q x * f x
      = (∑ x : FinConfig ι S, p x * g x - ∑ x : FinConfig ι S, q x * g x)
        + ∑ x : FinConfig ι S, q x * (g x - h x) := by
    rw [hp_tower, hq_tower, ← hqgh]; ring
  have hfirst : |∑ x : FinConfig ι S, p x * g x - ∑ x : FinConfig ι S, q x * g x|
      ≤ ∑ i : ι, α i * finOsc i g := hα g
  have hsecond : |∑ x : FinConfig ι S, q x * (g x - h x)| ≤ dobrushinB p q k * finOsc k f := by
    calc |∑ x : FinConfig ι S, q x * (g x - h x)|
        ≤ ∑ x : FinConfig ι S, |q x * (g x - h x)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : FinConfig ι S, q x * |g x - h x| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (hq_pos x).le]
      _ ≤ ∑ x : FinConfig ι S,
            q x * ((1/2) * (∑ t : S, |condProb p k x t - condProb q k x t|) * finOsc k f) := by
          refine Finset.sum_le_sum fun x _ => ?_
          exact mul_le_mul_of_nonneg_left (abs_resampleE_sub_le p hp_pos q hq_pos k f x)
            (hq_pos x).le
      _ = dobrushinB p q k * finOsc k f := by
          unfold dobrushinB
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
  have hg_split : ∑ i : ι, α i * finOsc i g
      = (∑ i ∈ Finset.univ.erase k, α i * finOsc i g) + α k * finOsc k g :=
    (Finset.sum_erase_add Finset.univ (fun i => α i * finOsc i g) (Finset.mem_univ k)).symm
  have hgk : finOsc k g = 0 := finOsc_resampleE_self p hp_pos k f
  have hgi : ∀ i ∈ Finset.univ.erase k, α i * finOsc i g
      ≤ α i * (finOsc i f + dobrushinC p i k * finOsc k f) := by
    intro i hi
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    exact mul_le_mul_of_nonneg_left (finOsc_resampleE_le p hp_pos i k hik f) (hα_nonneg i)
  have hg_bound : ∑ i : ι, α i * finOsc i g
      ≤ (∑ i ∈ Finset.univ.erase k, α i * finOsc i f)
        + (∑ i ∈ Finset.univ.erase k, α i * dobrushinC p i k) * finOsc k f := by
    rw [hg_split, hgk, mul_zero, add_zero]
    calc ∑ i ∈ Finset.univ.erase k, α i * finOsc i g
        ≤ ∑ i ∈ Finset.univ.erase k, α i * (finOsc i f + dobrushinC p i k * finOsc k f) :=
          Finset.sum_le_sum hgi
      _ = (∑ i ∈ Finset.univ.erase k, α i * finOsc i f)
          + (∑ i ∈ Finset.univ.erase k, α i * dobrushinC p i k) * finOsc k f := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
  have herase_le : ∑ i ∈ Finset.univ.erase k, α i * dobrushinC p i k
      ≤ ∑ i : ι, α i * dobrushinC p i k := by
    have hk_nonneg : 0 ≤ α k * dobrushinC p k k :=
      mul_nonneg (hα_nonneg k) (dobrushinC_nonneg p k k)
    calc ∑ i ∈ Finset.univ.erase k, α i * dobrushinC p i k
        ≤ (∑ i ∈ Finset.univ.erase k, α i * dobrushinC p i k) + α k * dobrushinC p k k :=
          le_add_of_nonneg_right hk_nonneg
      _ = ∑ i : ι, α i * dobrushinC p i k :=
          Finset.sum_erase_add Finset.univ (fun i => α i * dobrushinC p i k) (Finset.mem_univ k)
  have hfinal_g : ∑ i : ι, α i * finOsc i g
      ≤ (∑ i ∈ Finset.univ.erase k, α i * finOsc i f)
        + (∑ i : ι, α i * dobrushinC p i k) * finOsc k f := by
    refine hg_bound.trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right herase_le (finOsc_nonneg k f))
  have hupdate_sum : ∑ i : ι,
      (Function.update α k (∑ i' : ι, α i' * dobrushinC p i' k + dobrushinB p q k)) i
        * finOsc i f
      = (∑ i ∈ Finset.univ.erase k, α i * finOsc i f)
        + (∑ i' : ι, α i' * dobrushinC p i' k + dobrushinB p q k) * finOsc k f := by
    rw [← Finset.sum_erase_add Finset.univ
      (fun i => (Function.update α k
        (∑ i' : ι, α i' * dobrushinC p i' k + dobrushinB p q k)) i * finOsc i f)
      (Finset.mem_univ k)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    · rw [Function.update_self]
  rw [hupdate_sum, add_mul, ← add_assoc]
  calc |∑ x : FinConfig ι S, p x * f x - ∑ x : FinConfig ι S, q x * f x|
      = |(∑ x : FinConfig ι S, p x * g x - ∑ x : FinConfig ι S, q x * g x)
          + ∑ x : FinConfig ι S, q x * (g x - h x)| := by rw [hsplit]
    _ ≤ |∑ x : FinConfig ι S, p x * g x - ∑ x : FinConfig ι S, q x * g x|
        + |∑ x : FinConfig ι S, q x * (g x - h x)| := abs_add_le _ _
    _ ≤ (∑ i : ι, α i * finOsc i g) + dobrushinB p q k * finOsc k f := add_le_add hfirst hsecond
    _ ≤ ((∑ i ∈ Finset.univ.erase k, α i * finOsc i f)
          + (∑ i : ι, α i * dobrushinC p i k) * finOsc k f) + dobrushinB p q k * finOsc k f :=
        add_le_add hfinal_g le_rfl

omit [Nonempty ι] in
/-- **`IsEstimate` is monotone**: a valid estimate stays valid if any coefficient is increased. -/
theorem isEstimate_mono (q : FinConfig ι S → ℝ) (a a' : ι → ℝ) (hle : ∀ i, a i ≤ a' i)
    (h : IsEstimate p q a) : IsEstimate p q a' := by
  intro f
  refine (h f).trans (Finset.sum_le_sum fun i _ => ?_)
  exact mul_le_mul_of_nonneg_right (hle i) (finOsc_nonneg i f)

/-- **The target vector `aC + b`** (Föllmer's `aC+b`, computed once from the *original* fixed
`a`, not updated as the induction below progresses). -/
noncomputable def targetVec (q : FinConfig ι S → ℝ) (a : ι → ℝ) (i : ι) : ℝ :=
  ∑ j : ι, a j * dobrushinC p j i + dobrushinB p q i

omit [Nonempty ι] [Nonempty S] in
theorem dobrushinB_nonneg (q : FinConfig ι S → ℝ) (hq_pos : ∀ x, 0 < q x) (k : ι) :
    0 ≤ dobrushinB p q k := by
  unfold dobrushinB
  exact Finset.sum_nonneg fun x _ =>
    mul_nonneg (hq_pos x).le
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun t _ => abs_nonneg _))

omit [Nonempty ι] in
theorem targetVec_nonneg (q : FinConfig ι S → ℝ) (hq_pos : ∀ x, 0 < q x) (a : ι → ℝ)
    (ha_nonneg : ∀ i, 0 ≤ a i) (i : ι) : 0 ≤ targetVec p q a i := by
  unfold targetVec
  exact add_nonneg
    (Finset.sum_nonneg fun j _ => mul_nonneg (ha_nonneg j) (dobrushinC_nonneg p j i))
    (dobrushinB_nonneg p q hq_pos i)

/-- **The `min`-clipped partial estimate** (Föllmer's `a^J`): agrees with `a` off `J`, and is
`min(a, target)` on `J`. Clipping to the min prevents the running estimate from ever exceeding
the fixed target `aC+b` as the induction below activates one coordinate at a time. -/
noncomputable def updateOn (J : Finset ι) (a target : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ J then min (a i) (target i) else a i

omit [Fintype ι] [Nonempty ι] in
theorem updateOn_empty (a target : ι → ℝ) : updateOn (∅ : Finset ι) a target = a := by
  funext i; unfold updateOn; simp

omit [Fintype ι] [Nonempty ι] in
theorem updateOn_le (J : Finset ι) (a target : ι → ℝ) (i : ι) : updateOn J a target i ≤ a i := by
  unfold updateOn; split_ifs with h
  · exact min_le_left _ _
  · exact le_refl _

omit [Fintype ι] [Nonempty ι] in
theorem updateOn_nonneg (J : Finset ι) (a target : ι → ℝ) (ha_nonneg : ∀ i, 0 ≤ a i)
    (htarget_nonneg : ∀ i, 0 ≤ target i) (i : ι) : 0 ≤ updateOn J a target i := by
  unfold updateOn; split_ifs with h
  · exact le_min (ha_nonneg i) (htarget_nonneg i)
  · exact ha_nonneg i

omit [Fintype ι] [Nonempty ι] in
theorem updateOn_agree_off (J : Finset ι) (a target : ι → ℝ) (k : ι) (i : ι) (hi : i ≠ k) :
    updateOn (insert k J) a target i = updateOn J a target i := by
  unfold updateOn
  by_cases h : i ∈ J
  · rw [ite_eq_left h, ite_eq_left (Finset.mem_insert_of_mem h)]
  · rw [ite_eq_right h, ite_eq_right (by rw [Finset.mem_insert]; push Not; exact ⟨hi, h⟩)]

omit [Fintype ι] [Nonempty ι] in
theorem updateOn_at (J : Finset ι) (a target : ι → ℝ) (k : ι) :
    updateOn (insert k J) a target k = min (a k) (target k) := by
  unfold updateOn
  simp

omit [Nonempty ι] in
/-- **Lemma 2.3** (the finite induction over `ι`, Föllmer §2): for any `J : Finset ι`, the
`min`-clipped partial estimate `updateOn J a (targetVec p q a)` is a valid estimate for `(p, q)`,
built up one coordinate at a time via `isEstimate_step`. -/
theorem isEstimate_updateOn (hp_pos : ∀ x, 0 < p x) (q : FinConfig ι S → ℝ) (hq_pos : ∀ x, 0 < q x)
    (a : ι → ℝ) (ha_nonneg : ∀ i, 0 ≤ a i) (hα : IsEstimate p q a) (J : Finset ι) :
    IsEstimate p q (updateOn J a (targetVec p q a)) := by
  refine Finset.induction_on J ?_ ?_
  · rwa [updateOn_empty]
  · intro k J hk ih
    set target : ι → ℝ := targetVec p q a with htarget_def
    have htarget_nonneg : ∀ i, 0 ≤ target i := targetVec_nonneg p q hq_pos a ha_nonneg
    set α : ι → ℝ := updateOn J a target with hα_def
    have hα_nonneg' : ∀ i, 0 ≤ α i := updateOn_nonneg J a target ha_nonneg htarget_nonneg
    have hα_le : ∀ i, α i ≤ a i := updateOn_le J a target
    have hαk : α k = a k := by
      rw [hα_def]; unfold updateOn; rw [ite_eq_right hk]
    intro f
    have hβ := isEstimate_step p hp_pos q hq_pos α hα_nonneg' ih k f
    have hα_f := ih f
    have hβ_expand : ∑ i : ι,
        (Function.update α k (∑ j : ι, α j * dobrushinC p j k + dobrushinB p q k)) i
          * finOsc i f
        = (∑ i ∈ Finset.univ.erase k, α i * finOsc i f)
          + (∑ j : ι, α j * dobrushinC p j k + dobrushinB p q k) * finOsc k f := by
      rw [← Finset.sum_erase_add Finset.univ
        (fun i => (Function.update α k
          (∑ j : ι, α j * dobrushinC p j k + dobrushinB p q k)) i * finOsc i f)
        (Finset.mem_univ k)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      · rw [Function.update_self]
    have hα_f_expand : ∑ i : ι, α i * finOsc i f
        = (∑ i ∈ Finset.univ.erase k, α i * finOsc i f) + a k * finOsc k f := by
      rw [← hαk]
      exact (Finset.sum_erase_add Finset.univ (fun i => α i * finOsc i f)
        (Finset.mem_univ k)).symm
    rw [hβ_expand] at hβ
    rw [hα_f_expand] at hα_f
    have hmin : |∑ x : FinConfig ι S, p x * f x - ∑ x : FinConfig ι S, q x * f x|
        - (∑ i ∈ Finset.univ.erase k, α i * finOsc i f)
        ≤ min ((∑ j : ι, α j * dobrushinC p j k + dobrushinB p q k) * finOsc k f)
            (a k * finOsc k f) := by
      exact le_min (by linarith [hβ]) (by linarith [hα_f])
    have hmin_eq : min ((∑ j : ι, α j * dobrushinC p j k + dobrushinB p q k) * finOsc k f)
        (a k * finOsc k f)
        = min (∑ j : ι, α j * dobrushinC p j k + dobrushinB p q k) (a k) * finOsc k f := by
      rw [min_mul_of_nonneg _ _ (finOsc_nonneg k f)]
    rw [hmin_eq] at hmin
    have hsum_le : ∑ j : ι, α j * dobrushinC p j k ≤ ∑ j : ι, a j * dobrushinC p j k :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hα_le j) (dobrushinC_nonneg p j k)
    have htarget_k : (∑ j : ι, α j * dobrushinC p j k + dobrushinB p q k)
        ≤ target k := by
      rw [htarget_def]; unfold targetVec; linarith [hsum_le]
    have hmin_mono : min (∑ j : ι, α j * dobrushinC p j k + dobrushinB p q k) (a k)
        ≤ min (target k) (a k) := min_le_min htarget_k le_rfl
    have hgoal_k : min (∑ j : ι, α j * dobrushinC p j k + dobrushinB p q k) (a k) * finOsc k f
        ≤ min (target k) (a k) * finOsc k f :=
      mul_le_mul_of_nonneg_right hmin_mono (finOsc_nonneg k f)
    have hupdateOn_k : updateOn (insert k J) a target k = min (target k) (a k) := by
      rw [updateOn_at]; exact min_comm _ _
    have hfinal : |∑ x : FinConfig ι S, p x * f x - ∑ x : FinConfig ι S, q x * f x|
        ≤ (∑ i ∈ Finset.univ.erase k, α i * finOsc i f)
          + updateOn (insert k J) a target k * finOsc k f := by
      rw [hupdateOn_k]
      linarith [hmin, hgoal_k]
    have hsum_final : (∑ i ∈ Finset.univ.erase k, α i * finOsc i f)
        + updateOn (insert k J) a target k * finOsc k f
        = ∑ i : ι, updateOn (insert k J) a target i * finOsc i f := by
      rw [← Finset.sum_erase_add Finset.univ
        (fun i => updateOn (insert k J) a target i * finOsc i f) (Finset.mem_univ k)]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [updateOn_agree_off J a target k i (Finset.ne_of_mem_erase hi)]
    rwa [hsum_final] at hfinal

omit [Nonempty ι] in
/-- **Lemma 2.3** (Föllmer's literal statement, eq 2.3): if `a` is a nonnegative estimate for
`(p, q)`, then `aC + b` (the full matrix-vector product against Dobrushin's interaction matrix,
plus the discrepancy vector `b`) is also an estimate. Obtained from `isEstimate_updateOn` at
`J = univ` (which clips to `min(a, aC+b)`) via `isEstimate_mono`: the clip only ever makes the
bound *smaller*, so the un-clipped `aC + b` is a valid — if possibly slightly looser — estimate
too. -/
theorem isEstimate_lemma_2_3 (hp_pos : ∀ x, 0 < p x) (q : FinConfig ι S → ℝ)
    (hq_pos : ∀ x, 0 < q x) (a : ι → ℝ) (ha_nonneg : ∀ i, 0 ≤ a i) (hα : IsEstimate p q a) :
    IsEstimate p q (targetVec p q a) := by
  have h1 := isEstimate_updateOn p hp_pos q hq_pos a ha_nonneg hα Finset.univ
  refine isEstimate_mono p q _ _ ?_ h1
  intro i
  unfold updateOn
  rw [ite_eq_left (Finset.mem_univ i)]
  exact min_le_right _ _

/-! ## The base case: the constant vector `1` is always an estimate

Föllmer's own remark: "`aᵢ ≡ 1` is always an estimate." Proved via a telescoping-through-coordinates
argument (`abs_f_hybrid_sub_le`): interpolate from `x` to `y` one coordinate at a time, so
`|f x − f y|` is bounded by the sum of *all* per-site oscillations, regardless of `x, y`. -/

/-- The configuration agreeing with `y` on `J` and with `x` off `J`. -/
def hybrid (J : Finset ι) (x y : FinConfig ι S) (i : ι) : S := if i ∈ J then y i else x i

omit [Fintype ι] [Nonempty ι] [Fintype S] [Nonempty S] in
theorem hybrid_empty (x y : FinConfig ι S) : hybrid ∅ x y = x := by
  funext i; unfold hybrid; simp

omit [Nonempty ι] [Fintype S] [Nonempty S] in
theorem hybrid_univ (x y : FinConfig ι S) : hybrid Finset.univ x y = y := by
  funext i; unfold hybrid; simp

omit [Nonempty ι] in
/-- **Telescoping bound**: interpolating from `x` towards `y` one coordinate at a time (over any
finite set `J` of activated coordinates) changes `f` by at most the sum of the per-site
oscillations of the activated coordinates. -/
theorem abs_f_hybrid_sub_le (f : FinConfig ι S → ℝ) (x y : FinConfig ι S) (J : Finset ι) :
    |f (hybrid J x y) - f x| ≤ ∑ i ∈ J, finOsc i f := by
  refine Finset.induction_on J ?_ ?_
  · simp [hybrid_empty]
  · intro k J hk ih
    have hagree : ∀ j, j ≠ k → hybrid (insert k J) x y j = hybrid J x y j := by
      intro j hj
      unfold hybrid
      by_cases hjJ : j ∈ J
      · rw [ite_eq_left (Finset.mem_insert_of_mem hjJ), ite_eq_left hjJ]
      · rw [ite_eq_right (by rw [Finset.mem_insert]; push Not; exact ⟨hj, hjJ⟩), ite_eq_right hjJ]
    have hstep : |f (hybrid (insert k J) x y) - f (hybrid J x y)| ≤ finOsc k f :=
      abs_sub_le_finOsc k f _ _ hagree
    calc |f (hybrid (insert k J) x y) - f x|
        ≤ |f (hybrid (insert k J) x y) - f (hybrid J x y)| + |f (hybrid J x y) - f x| :=
          abs_sub_le _ _ _
      _ ≤ finOsc k f + ∑ i ∈ J, finOsc i f := add_le_add hstep ih
      _ = ∑ i ∈ insert k J, finOsc i f := (Finset.sum_insert (f := fun i => finOsc i f) hk).symm

omit [Nonempty ι] in
theorem abs_sub_le_sum_finOsc (f : FinConfig ι S → ℝ) (x y : FinConfig ι S) :
    |f y - f x| ≤ ∑ i : ι, finOsc i f := by
  have h := abs_f_hybrid_sub_le f x y Finset.univ
  rwa [hybrid_univ] at h

omit [Nonempty ι] in
/-- **The constant vector `1` is always an estimate** (Föllmer's base case for Theorem 2.4). -/
theorem isEstimate_one (q : FinConfig ι S → ℝ) (hp_sum : ∑ x : FinConfig ι S, p x = 1)
    (hq_sum : ∑ x : FinConfig ι S, q x = 1) (hp_nonneg : ∀ x, 0 ≤ p x) (hq_nonneg : ∀ x, 0 ≤ q x) :
    IsEstimate p q (fun _ => 1) := by
  intro f
  have e1 : ∑ x : FinConfig ι S, ∑ y : FinConfig ι S, p x * q y * f x
      = (∑ x : FinConfig ι S, p x * f x) * (∑ y : FinConfig ι S, q y) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  have e2 : ∑ x : FinConfig ι S, ∑ y : FinConfig ι S, p x * q y * f y
      = (∑ x : FinConfig ι S, p x) * (∑ y : FinConfig ι S, q y * f y) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  have hexpand : ∑ x : FinConfig ι S, ∑ y : FinConfig ι S, p x * q y * (f x - f y)
      = ∑ x : FinConfig ι S, p x * f x - ∑ x : FinConfig ι S, q x * f x := by
    have hstep : ∑ x : FinConfig ι S, ∑ y : FinConfig ι S, p x * q y * (f x - f y)
        = (∑ x : FinConfig ι S, ∑ y : FinConfig ι S, p x * q y * f x)
          - ∑ x : FinConfig ι S, ∑ y : FinConfig ι S, p x * q y * f y := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [hstep, e1, e2, hq_sum, hp_sum, mul_one, one_mul]
  rw [← hexpand]
  have hbound : |∑ x : FinConfig ι S, ∑ y : FinConfig ι S, p x * q y * (f x - f y)|
      ≤ ∑ i : ι, finOsc i f := by
    calc |∑ x : FinConfig ι S, ∑ y : FinConfig ι S, p x * q y * (f x - f y)|
        ≤ ∑ x : FinConfig ι S, |∑ y : FinConfig ι S, p x * q y * (f x - f y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : FinConfig ι S, ∑ y : FinConfig ι S, |p x * q y * (f x - f y)| :=
          Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : FinConfig ι S, ∑ y : FinConfig ι S, p x * q y * |f x - f y| := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hp_nonneg x) (hq_nonneg y))]
      _ ≤ ∑ x : FinConfig ι S, ∑ y : FinConfig ι S, p x * q y * (∑ i : ι, finOsc i f) := by
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp_nonneg x) (hq_nonneg y))
          exact abs_sub_le_sum_finOsc f y x
      _ = (∑ x : FinConfig ι S, ∑ y : FinConfig ι S, p x * q y) * ∑ i : ι, finOsc i f := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
      _ = ∑ i : ι, finOsc i f := by
          have hpq1 : ∑ x : FinConfig ι S, ∑ y : FinConfig ι S, p x * q y = 1 := by
            have : ∑ x : FinConfig ι S, ∑ y : FinConfig ι S, p x * q y
                = (∑ x : FinConfig ι S, p x) * (∑ y : FinConfig ι S, q y) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
            rw [this, hp_sum, hq_sum, one_mul]
          rw [hpq1, one_mul]
  refine hbound.trans_eq ?_
  exact Finset.sum_congr rfl fun i _ => (one_mul _).symm

/-! ## Theorem 2.4: the Dobrushin comparison theorem, via an `n → ∞` limit

Föllmer applies Lemma 2.3 repeatedly starting from `a ≡ 1`: `aCⁿ + Σ_{m<n} bCᵐ` is an estimate for
every `n`, and (under the summability condition) this converges to `bD` where `D = Σₙ Cⁿ`. Since
`ι` is finite, the matrix power `Cⁿ` is just an ordinary `Finset.sum` recursion (`myCpow`, mirroring
`DobrushinDecay.lean`'s `Cpow` but in `ℝ` rather than `ℝ≥0∞`), and its column-sum geometric decay
bound (`myCpow_col_sum_le`) is the same induction as `Cpow_col_sum_le`. -/

end FiniteProb

section FiniteProb

variable (p : FinConfig ι S → ℝ)

/-- **The real-valued matrix power of Dobrushin's `C`** (mirrors `DobrushinDecay.Cpow`, but as a
finite `Finset.sum` recursion since `ι` is a `Fintype` — no `tsum`/`ℝ≥0∞` needed). -/
noncomputable def myCpow : ℕ → ι → ι → ℝ
  | 0 => fun i k => if i = k then 1 else 0
  | (n+1) => fun i k => ∑ j : ι, myCpow n i j * dobrushinC p j k

omit [Nonempty ι] in
theorem myCpow_nonneg : ∀ n i k, 0 ≤ myCpow p n i k := by
  intro n
  induction n with
  | zero => intro i k; unfold myCpow; split_ifs <;> norm_num
  | succ n ih =>
      intro i k
      unfold myCpow
      exact Finset.sum_nonneg fun j _ => mul_nonneg (ih i j) (dobrushinC_nonneg p j k)

omit [Nonempty ι] in
/-- **Geometric column-sum decay of `myCpow`** (mirrors `Cpow_col_sum_le`): if `C`'s column sums
are uniformly `≤ c < 1` (Föllmer's summability condition), then `myCpow n`'s column sums are
`≤ cⁿ`. -/
theorem myCpow_col_sum_le (c : ℝ) (hc_nonneg : 0 ≤ c)
    (hc : ∀ k, ∑ i : ι, dobrushinC p i k ≤ c) :
    ∀ n k, ∑ i : ι, myCpow p n i k ≤ c ^ n := by
  intro n
  induction n with
  | zero =>
      intro k
      have : ∀ i, myCpow p 0 i k = if i = k then (1:ℝ) else 0 := fun i => rfl
      simp only [this, pow_zero]
      rw [Finset.sum_ite_eq' Finset.univ k (fun _ => (1:ℝ))]
      simp
  | succ n ih =>
      intro k
      have hrec : ∀ i, myCpow p (n+1) i k = ∑ j : ι, myCpow p n i j * dobrushinC p j k :=
        fun i => rfl
      calc ∑ i : ι, myCpow p (n+1) i k
          = ∑ i : ι, ∑ j : ι, myCpow p n i j * dobrushinC p j k :=
            Finset.sum_congr rfl fun i _ => hrec i
        _ = ∑ j : ι, ∑ i : ι, myCpow p n i j * dobrushinC p j k := Finset.sum_comm
        _ = ∑ j : ι, (∑ i : ι, myCpow p n i j) * dobrushinC p j k :=
            Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul]
        _ ≤ ∑ j : ι, c ^ n * dobrushinC p j k :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (ih j) (dobrushinC_nonneg p j k)
        _ = c ^ n * ∑ j : ι, dobrushinC p j k := by rw [Finset.mul_sum]
        _ ≤ c ^ n * c := mul_le_mul_of_nonneg_left (hc k) (pow_nonneg hc_nonneg n)
        _ = c ^ (n + 1) := by rw [pow_succ]

/-- **The `n`-th iterate of Lemma 2.3 starting from `a ≡ 1`** (Föllmer's `aCⁿ + Σ_{m<n} bCᵐ`,
built as a genuine `ℕ`-recursion rather than `Function.iterate` so both defining equations hold
by `rfl`). -/
noncomputable def iterEstimate (q : FinConfig ι S → ℝ) : ℕ → ι → ℝ
  | 0 => fun _ => 1
  | (n+1) => targetVec p q (iterEstimate q n)

omit [Nonempty ι] in
theorem iterEstimate_nonneg (q : FinConfig ι S → ℝ) (hq_pos : ∀ x, 0 < q x) :
    ∀ n i, 0 ≤ iterEstimate p q n i := by
  intro n
  induction n with
  | zero => intro i; norm_num [iterEstimate]
  | succ n ih =>
      intro i
      exact targetVec_nonneg p q hq_pos (iterEstimate p q n) ih i

omit [Nonempty ι] in
/-- **Every iterate is a valid estimate** (Lemma 2.3 applied `n` times, starting from the base
case `a ≡ 1`). -/
theorem isEstimate_iterEstimate (hp_pos : ∀ x, 0 < p x) (q : FinConfig ι S → ℝ)
    (hq_pos : ∀ x, 0 < q x) (hp_sum : ∑ x : FinConfig ι S, p x = 1)
    (hq_sum : ∑ x : FinConfig ι S, q x = 1) :
    ∀ n, IsEstimate p q (iterEstimate p q n) := by
  intro n
  induction n with
  | zero =>
      exact isEstimate_one p q hp_sum hq_sum (fun x => (hp_pos x).le) (fun x => (hq_pos x).le)
  | succ n ih =>
      exact isEstimate_lemma_2_3 p hp_pos q hq_pos (iterEstimate p q n)
        (iterEstimate_nonneg p q hq_pos n) ih

omit [Nonempty ι] in
/-- **Closed form**: the `n`-th iterate equals `1·Cⁿ + Σ_{m<n} b·Cᵐ`, matching Föllmer's own
unrolling of the Lemma 2.3 recursion. -/
theorem iterEstimate_eq (q : FinConfig ι S → ℝ) :
    ∀ n k, iterEstimate p q n k
      = (∑ i : ι, myCpow p n i k)
        + ∑ m ∈ Finset.range n, ∑ j : ι, myCpow p m j k * dobrushinB p q j := by
  intro n
  induction n with
  | zero =>
      intro k
      have h0 : ∀ i, myCpow p 0 i k = if i = k then (1:ℝ) else 0 := fun i => rfl
      simp only [iterEstimate, Finset.range_zero, Finset.sum_empty, add_zero, h0]
      rw [Finset.sum_ite_eq' Finset.univ k (fun _ => (1:ℝ))]
      simp
  | succ n ih =>
      intro k
      have hstep : iterEstimate p q (n+1) k = targetVec p q (iterEstimate p q n) k := rfl
      rw [hstep]
      unfold targetVec
      have hrewrite : ∀ j, iterEstimate p q n j * dobrushinC p j k
          = (∑ i : ι, myCpow p n i j) * dobrushinC p j k
            + (∑ m ∈ Finset.range n, ∑ l : ι, myCpow p m l j * dobrushinB p q l)
                * dobrushinC p j k := by
        intro j
        rw [ih j, add_mul]
      rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hrewrite j), Finset.sum_add_distrib]
      have hpart1 : ∑ j : ι, (∑ i : ι, myCpow p n i j) * dobrushinC p j k
          = ∑ i : ι, myCpow p (n+1) i k := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rfl
      have hpart2 : ∑ j : ι,
          (∑ m ∈ Finset.range n, ∑ l : ι, myCpow p m l j * dobrushinB p q l) * dobrushinC p j k
          = ∑ m ∈ Finset.range n, ∑ l : ι, myCpow p (m+1) l k * dobrushinB p q l := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        have heq : ∀ j, myCpow p m l j * dobrushinB p q l * dobrushinC p j k
            = dobrushinB p q l * (myCpow p m l j * dobrushinC p j k) := fun j => by ring
        simp_rw [heq, ← Finset.mul_sum]
        rw [mul_comm]
        rfl
      rw [hpart1, hpart2]
      rw [add_assoc]
      congr 1
      have hzero : dobrushinB p q k = ∑ l : ι, myCpow p 0 l k * dobrushinB p q l := by
        have h0 : ∀ l, myCpow p 0 l k = if l = k then (1:ℝ) else 0 := fun l => rfl
        simp only [h0, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq' Finset.univ k (fun l => dobrushinB p q l)]
        simp
      rw [hzero, ← Finset.sum_range_succ' (fun m => ∑ l : ι, myCpow p m l k * dobrushinB p q l) n]

/-! ## The `n → ∞` limit: Theorem 2.4 (Föllmer's Dobrushin comparison theorem)

Under Dobrushin's summability condition (`c := sup_k Σᵢ C(i,k) < 1`), `myCpow`'s column sums decay
geometrically (`myCpow_col_sum_le`), so the "1-part" of `iterEstimate` vanishes in the limit and
the "`b`-part" converges to a genuine `tsum` (dominated by a geometric series). Gluing: since
`isEstimate_iterEstimate` gives a valid bound at every finite `n`, and the bound's RHS converges,
the *limit* is also a valid bound (`le_of_tendsto'`). -/

/-- **Föllmer's `D` coefficient vector**: the `n → ∞` limit of the iterated estimate,
`Σᵢ bᵢ · Dᵢₖ` where `D = Σₙ Cⁿ` is the Neumann series of Dobrushin's interaction matrix. -/
noncomputable def dobrushinDcoef (q : FinConfig ι S → ℝ) (k : ι) : ℝ :=
  ∑' m : ℕ, ∑ j : ι, myCpow p m j k * dobrushinB p q j

omit [Nonempty S] in
theorem dobrushinB_le_sup (q : FinConfig ι S → ℝ) (j : ι) :
    dobrushinB p q j ≤ Finset.univ.sup' Finset.univ_nonempty (dobrushinB p q) :=
  Finset.le_sup' (dobrushinB p q) (Finset.mem_univ j)

/-- **The `b`-series is summable**, dominated by a geometric series via `myCpow_col_sum_le`. -/
theorem summable_myCpow_dobrushinB (q : FinConfig ι S → ℝ) (hq_pos : ∀ x, 0 < q x)
    (c : ℝ) (hc_nonneg : 0 ≤ c) (hc_lt : c < 1) (hc : ∀ k, ∑ i : ι, dobrushinC p i k ≤ c)
    (k : ι) : Summable (fun m : ℕ => ∑ j : ι, myCpow p m j k * dobrushinB p q j) := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (dobrushinB p q) with hM_def
  have hM_nonneg : 0 ≤ M :=
    le_trans (dobrushinB_nonneg p q hq_pos (Classical.arbitrary ι))
      (dobrushinB_le_sup p q (Classical.arbitrary ι))
  refine Summable.of_nonneg_of_le
    (fun m => Finset.sum_nonneg fun j _ => mul_nonneg (myCpow_nonneg p m j k)
      (dobrushinB_nonneg p q hq_pos j))
    (fun m => ?_) ((summable_geometric_of_lt_one hc_nonneg hc_lt).mul_left M)
  calc ∑ j : ι, myCpow p m j k * dobrushinB p q j
      ≤ ∑ j : ι, myCpow p m j k * M :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (dobrushinB_le_sup p q j) (myCpow_nonneg p m j k)
    _ = (∑ j : ι, myCpow p m j k) * M := by rw [Finset.sum_mul]
    _ ≤ c ^ m * M := mul_le_mul_of_nonneg_right (myCpow_col_sum_le p c hc_nonneg hc m k) hM_nonneg
    _ = M * c ^ m := mul_comm _ _

/-- **`iterEstimate` converges to `dobrushinDcoef`** as `n → ∞`. -/
theorem tendsto_iterEstimate (q : FinConfig ι S → ℝ) (hq_pos : ∀ x, 0 < q x)
    (c : ℝ) (hc_nonneg : 0 ≤ c) (hc_lt : c < 1) (hc : ∀ k, ∑ i : ι, dobrushinC p i k ≤ c)
    (k : ι) :
    Filter.Tendsto (fun n => iterEstimate p q n k) Filter.atTop (nhds (dobrushinDcoef p q k)) := by
  have h1 : Filter.Tendsto (fun n => ∑ i : ι, myCpow p n i k) Filter.atTop (nhds 0) := by
    apply squeeze_zero (fun n => Finset.sum_nonneg fun i _ => myCpow_nonneg p n i k)
      (fun n => myCpow_col_sum_le p c hc_nonneg hc n k)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt
  have h2 : Filter.Tendsto
      (fun n => ∑ m ∈ Finset.range n, ∑ j : ι, myCpow p m j k * dobrushinB p q j)
      Filter.atTop (nhds (dobrushinDcoef p q k)) := by
    unfold dobrushinDcoef
    exact (summable_myCpow_dobrushinB p q hq_pos c hc_nonneg hc_lt hc k).hasSum.tendsto_sum_nat
  have h3 := h1.add h2
  rw [zero_add] at h3
  exact Filter.Tendsto.congr (fun n => (iterEstimate_eq p q n k).symm) h3

/-- **Theorem 2.4** (Föllmer's Dobrushin comparison theorem): under the summability condition,
`dobrushinDcoef` (Föllmer's `bD`) is a valid estimate for `(p, q)`. -/
theorem isEstimate_dobrushin_comparison (hp_pos : ∀ x, 0 < p x) (q : FinConfig ι S → ℝ)
    (hq_pos : ∀ x, 0 < q x) (hp_sum : ∑ x : FinConfig ι S, p x = 1)
    (hq_sum : ∑ x : FinConfig ι S, q x = 1)
    (c : ℝ) (hc_nonneg : 0 ≤ c) (hc_lt : c < 1) (hc : ∀ k, ∑ i : ι, dobrushinC p i k ≤ c) :
    IsEstimate p q (dobrushinDcoef p q) := by
  intro f
  have hn := fun n => isEstimate_iterEstimate p hp_pos q hq_pos hp_sum hq_sum n f
  have htendsto : Filter.Tendsto (fun n => ∑ k : ι, iterEstimate p q n k * finOsc k f)
      Filter.atTop (nhds (∑ k : ι, dobrushinDcoef p q k * finOsc k f)) := by
    apply tendsto_finsetSum
    intro k _
    exact (tendsto_iterEstimate p q hq_pos c hc_nonneg hc_lt hc k).mul_const (finOsc k f)
  exact ge_of_tendsto' htendsto hn

/-! ## Theorem 1.5: Föllmer's covariance estimate

Apply Theorem 2.4 to `(p, q)` with `q := g·p` (a tilted density, `g > 0` pointwise,
`Σₓ p(x)g(x) = 1`), then bound the resulting `dobrushinB p q k` in terms of `finOsc k g`. The key
per-site identity: for fixed `x`, `condProb q k x t = g(update x k t) · condProb p k x t / Z(x)`
where `Z(x) := Σₛ condProb p k x s · g(update x k s)`, so the discrepancy is controlled by how far
`g(update x k t)` is from its `condProb p k x ·`-weighted average `Z(x)` — bounded by `finOsc k g`
via the same "subtract the weighted average" trick. Summing over `x` needs `Σₓ q(x)/Z(x) = 1`,
proved by the same one-coordinate-split grouping as `resampleE_tower`.

**Scope note**: `dobrushinC`/`dobrushinB` now carry Föllmer's own sharp `½‖·‖₁` normalization
exactly (`abs_sum_mul_le_half_sum_abs_mul`), so the Dobrushin-matrix side of this estimate matches
Föllmer's eq (0.1)/(2.2) built-in constant precisely. This theorem's own coefficient bound,
`dobrushinB p q k ≤ finOsc k g` (constant `1`), still falls short of Föllmer's sharp `¼` for the
*tilt* step specifically (which needs a further Cauchy–Schwarz / Popoviciu argument this file does
not attempt) — a gap independent of, and downstream from, `dobrushinC`/`dobrushinB`'s own
sharpness. The resulting covariance estimate is valid but not fully sharp. -/

omit [Nonempty ι] in
theorem tilt_avg_bound (_i k : ι) (g : FinConfig ι S → ℝ) (x : FinConfig ι S)
    (hp_pos : ∀ x, 0 < p x) (t : S) :
    |g (Function.update x k t)
        - ∑ s : S, condProb p k x s * g (Function.update x k s)| ≤ finOsc k g := by
  have hrw : g (Function.update x k t)
      - ∑ s : S, condProb p k x s * g (Function.update x k s)
      = ∑ s : S, condProb p k x s * (g (Function.update x k t) - g (Function.update x k s)) := by
    have h1 : g (Function.update x k t)
        = ∑ s : S, condProb p k x s * g (Function.update x k t) := by
      rw [← Finset.sum_mul, condProb_sum_one p hp_pos k x, one_mul]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hrw]
  calc |∑ s : S, condProb p k x s * (g (Function.update x k t) - g (Function.update x k s))|
      ≤ ∑ s : S, |condProb p k x s * (g (Function.update x k t) - g (Function.update x k s))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : S, condProb p k x s
          * |g (Function.update x k t) - g (Function.update x k s)| := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [abs_mul, abs_of_nonneg (condProb_nonneg p hp_pos k x s)]
    _ ≤ ∑ s : S, condProb p k x s * finOsc k g := by
        refine Finset.sum_le_sum fun s _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (condProb_nonneg p hp_pos k x s)
        exact abs_sub_le_finOsc k g _ _
          (fun j hj => by rw [Function.update_of_ne hj, Function.update_of_ne hj])
    _ = finOsc k g := by rw [← Finset.sum_mul, condProb_sum_one p hp_pos k x, one_mul]

/-- **The `condProb p k x ·`-weighted average of `g`'s `k`-slice at `x`**. -/
noncomputable def tiltZ (k : ι) (g : FinConfig ι S → ℝ) (x : FinConfig ι S) : ℝ :=
  ∑ s : S, condProb p k x s * g (Function.update x k s)

omit [Fintype ι] [Nonempty ι] [Nonempty S] in
theorem tiltZ_indep_of_agree (_hp_pos : ∀ x, 0 < p x) (k : ι) (g : FinConfig ι S → ℝ)
    (x y : FinConfig ι S) (hxy : ∀ j, j ≠ k → x j = y j) : tiltZ p k g x = tiltZ p k g y := by
  unfold tiltZ
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [condProb_indep_of_agree p k x y hxy s]
  congr 2
  funext j
  by_cases hj : j = k
  · subst hj; simp
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact hxy j hj

omit [Fintype ι] [Nonempty ι] [Nonempty S] in
/-- **`Z`'s defining identity**: the tilted density `g·p`'s conditional normalizer factors as
`Z(x) · condNorm p k x`. -/
theorem condNorm_tilt (hp_pos : ∀ x, 0 < p x) (k : ι) (g : FinConfig ι S → ℝ)
    (x : FinConfig ι S) :
    condNorm (fun y => g y * p y) k x = tiltZ p k g x * condNorm p k x := by
  unfold condNorm tiltZ
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun sVal _ => ?_
  change g (Function.update x k sVal) * p (Function.update x k sVal)
      = condProb p k x sVal * g (Function.update x k sVal) * condNorm p k x
  have hc : condProb p k x sVal * condNorm p k x = condWeight p k x sVal := by
    unfold condProb
    exact div_mul_cancel₀ _ (condNorm_pos p hp_pos k x).ne'
  unfold condWeight at hc
  rw [show condProb p k x sVal * g (Function.update x k sVal) * condNorm p k x
      = g (Function.update x k sVal) * (condProb p k x sVal * condNorm p k x) from by ring, hc]

omit [Fintype ι] [Nonempty ι] [Nonempty S] in
theorem condProb_pos (hp_pos : ∀ x, 0 < p x) (k : ι) (x : FinConfig ι S) (s : S) :
    0 < condProb p k x s := by
  unfold condProb condWeight
  exact div_pos (hp_pos _) (condNorm_pos p hp_pos k x)

omit [Fintype ι] [Nonempty ι] in
theorem tiltZ_pos (hp_pos : ∀ x, 0 < p x) (k : ι) (g : FinConfig ι S → ℝ)
    (hg_pos : ∀ x, 0 < g x) (x : FinConfig ι S) : 0 < tiltZ p k g x := by
  unfold tiltZ
  exact Finset.sum_pos (fun s _ => mul_pos (condProb_pos p hp_pos k x s) (hg_pos _))
    Finset.univ_nonempty

omit [Nonempty ι] [Nonempty S] in
/-- **A generic reindexing fact**: summing over `FinConfig ι S` equals summing over the
one-coordinate split `(site value, off-`k` part)`, grouped by the off-`k` part. -/
theorem reindex_sum_splitAt (k : ι) (a : FinConfig ι S → ℝ) :
    ∑ x : FinConfig ι S, a x
      = ∑ w : {j // j ≠ k} → S, ∑ sVal : S, a ((splitAt k).symm (sVal, w)) := by
  rw [← Equiv.sum_comp (splitAt k).symm a, Fintype.sum_prod_type, Finset.sum_comm]

omit [Nonempty ι] in
/-- **The key summing identity**: `Σₓ (g(x)·p(x))/Z(x) = 1`, proved by the same
one-coordinate-split grouping as `resampleE_tower`. -/
theorem sum_tilt_div_Z_eq_one (hp_pos : ∀ x, 0 < p x) (g : FinConfig ι S → ℝ)
    (hg_pos : ∀ x, 0 < g x) (hp_sum : ∑ x : FinConfig ι S, p x = 1) (k : ι) :
    ∑ x : FinConfig ι S, (g x * p x) / tiltZ p k g x = 1 := by
  rw [reindex_sum_splitAt k (fun x => (g x * p x) / tiltZ p k g x), ← hp_sum,
    reindex_sum_splitAt k p]
  refine Finset.sum_congr rfl fun w _ => ?_
  show ∑ s : S, (g ((splitAt k).symm (s, w)) * p ((splitAt k).symm (s, w)))
      / tiltZ p k g ((splitAt k).symm (s, w))
      = ∑ s : S, p ((splitAt k).symm (s, w))
  have hupd' : ∀ s t : S, Function.update ((splitAt k).symm (s, w)) k t
      = (splitAt k).symm (t, w) := by
    intro s t
    rw [update_eq_splitAt_symm k ((splitAt k).symm (s, w)) t]
    refine congrArg (splitAt k).symm (Prod.ext rfl (funext fun j => ?_))
    change ((splitAt k).symm (s, w)) j.1 = w j
    exact splitAt_symm_apply_ne k s w j.1 j.2
  have hZconst : ∀ s, tiltZ p k g ((splitAt k).symm (s, w))
      = tiltZ p k g ((splitAt k).symm (Classical.arbitrary S, w)) := by
    intro s
    apply tiltZ_indep_of_agree p hp_pos k g
    intro j hj
    rw [splitAt_symm_apply_ne k s w j hj, splitAt_symm_apply_ne k (Classical.arbitrary S) w j hj]
  have hZpos : 0 < tiltZ p k g ((splitAt k).symm (Classical.arbitrary S, w)) :=
    tiltZ_pos p hp_pos k g hg_pos _
  have hpsum : ∑ s : S, p ((splitAt k).symm (s, w))
      = condNorm p k ((splitAt k).symm (Classical.arbitrary S, w)) := by
    unfold condNorm condWeight
    exact Finset.sum_congr rfl fun s _ => by rw [hupd']
  have hgpsum : ∑ s : S, g ((splitAt k).symm (s, w)) * p ((splitAt k).symm (s, w))
      = condNorm (fun y => g y * p y) k ((splitAt k).symm (Classical.arbitrary S, w)) := by
    unfold condNorm condWeight
    exact Finset.sum_congr rfl fun s _ => by rw [hupd']
  have hrw : ∀ s, (g ((splitAt k).symm (s, w)) * p ((splitAt k).symm (s, w)))
      / tiltZ p k g ((splitAt k).symm (s, w))
      = (g ((splitAt k).symm (s, w)) * p ((splitAt k).symm (s, w)))
        / tiltZ p k g ((splitAt k).symm (Classical.arbitrary S, w)) := by
    intro s; rw [hZconst s]
  rw [Finset.sum_congr rfl (fun s _ => hrw s), ← Finset.sum_div, hgpsum,
    condNorm_tilt p hp_pos k g ((splitAt k).symm (Classical.arbitrary S, w)), ← hpsum]
  field_simp

omit [Nonempty ι] in
/-- **`dobrushinB p (g·p) k ≤ finOsc k g`** (Theorem 1.5's key coefficient bound). `dobrushinB`
itself now carries Föllmer's own sharp `½‖·‖₁` normalization (via `abs_sum_mul_le_half_sum_abs_mul`
above), so this bound has slack to spare versus Föllmer's own `¼` (which needs a further
Cauchy–Schwarz/Popoviciu argument this file does not attempt, tracked separately from
`dobrushinC`/`dobrushinB`'s own sharpness). -/
theorem dobrushinB_tilt_le (hp_pos : ∀ x, 0 < p x) (g : FinConfig ι S → ℝ)
    (hg_pos : ∀ x, 0 < g x) (hp_sum : ∑ x : FinConfig ι S, p x = 1) (k : ι) :
    dobrushinB p (fun y => g y * p y) k ≤ finOsc k g := by
  have hq_pos : ∀ x, 0 < (fun y => g y * p y) x := fun x => mul_pos (hg_pos x) (hp_pos x)
  have hcond_q : ∀ x t, condProb (fun y => g y * p y) k x t
      = g (Function.update x k t) * condProb p k x t / tiltZ p k g x := by
    intro x t
    have hZ := (tiltZ_pos p hp_pos k g hg_pos x).ne'
    have hN := (condNorm_pos p hp_pos k x).ne'
    unfold condProb condWeight
    rw [condNorm_tilt p hp_pos k g x]
    field_simp
  have hstep_x : ∀ x, tiltZ p k g x
      * ∑ t : S, |condProb (fun y => g y * p y) k x t - condProb p k x t| ≤ finOsc k g := by
    intro x
    have hZx_pos := tiltZ_pos p hp_pos k g hg_pos x
    have heach : ∀ t, tiltZ p k g x
        * |condProb (fun y => g y * p y) k x t - condProb p k x t|
        = condProb p k x t * |g (Function.update x k t) - tiltZ p k g x| := by
      intro t
      rw [hcond_q x t]
      rw [show g (Function.update x k t) * condProb p k x t / tiltZ p k g x - condProb p k x t
          = condProb p k x t * (g (Function.update x k t) - tiltZ p k g x) / tiltZ p k g x
          from by field_simp]
      rw [abs_div, abs_of_pos hZx_pos, abs_mul, abs_of_nonneg (condProb_nonneg p hp_pos k x t)]
      have hZne := hZx_pos.ne'
      field_simp
    calc tiltZ p k g x * ∑ t : S, |condProb (fun y => g y * p y) k x t - condProb p k x t|
        = ∑ t : S, tiltZ p k g x
            * |condProb (fun y => g y * p y) k x t - condProb p k x t| := by rw [Finset.mul_sum]
      _ = ∑ t : S, condProb p k x t * |g (Function.update x k t) - tiltZ p k g x| :=
          Finset.sum_congr rfl fun t _ => heach t
      _ ≤ ∑ t : S, condProb p k x t * finOsc k g := by
          refine Finset.sum_le_sum fun t _ => ?_
          exact mul_le_mul_of_nonneg_left (tilt_avg_bound p k k g x hp_pos t)
            (condProb_nonneg p hp_pos k x t)
      _ = finOsc k g := by rw [← Finset.sum_mul, condProb_sum_one p hp_pos k x, one_mul]
  unfold dobrushinB
  have hhalf_le : ∀ x : FinConfig ι S, (fun y => g y * p y) x
      * ((1/2) * ∑ t : S, |condProb p k x t - condProb (fun y => g y * p y) k x t|)
      ≤ (fun y => g y * p y) x
        * ∑ t : S, |condProb p k x t - condProb (fun y => g y * p y) k x t| := by
    intro x
    have habs_nonneg : (0:ℝ) ≤ ∑ t : S,
        |condProb p k x t - condProb (fun y => g y * p y) k x t| :=
      Finset.sum_nonneg fun t _ => abs_nonneg _
    have hhalf : (1/2 : ℝ) * ∑ t : S,
        |condProb p k x t - condProb (fun y => g y * p y) k x t|
        ≤ ∑ t : S, |condProb p k x t - condProb (fun y => g y * p y) k x t| := by linarith
    exact mul_le_mul_of_nonneg_left hhalf (hq_pos x).le
  refine (Finset.sum_le_sum (fun x _ => hhalf_le x)).trans ?_
  calc ∑ x : FinConfig ι S, (fun y => g y * p y) x
        * ∑ t : S, |condProb p k x t - condProb (fun y => g y * p y) k x t|
      = ∑ x : FinConfig ι S, ((fun y => g y * p y) x / tiltZ p k g x)
          * (tiltZ p k g x
            * ∑ t : S, |condProb p k x t - condProb (fun y => g y * p y) k x t|) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hZne := (tiltZ_pos p hp_pos k g hg_pos x).ne'
        field_simp
    _ ≤ ∑ x : FinConfig ι S, ((fun y => g y * p y) x / tiltZ p k g x) * finOsc k g := by
        refine Finset.sum_le_sum fun x _ => ?_
        refine mul_le_mul_of_nonneg_left ?_
          (div_nonneg (hq_pos x).le (tiltZ_pos p hp_pos k g hg_pos x).le)
        rw [Finset.sum_congr rfl (fun t _ =>
          abs_sub_comm (condProb p k x t) (condProb (fun y => g y * p y) k x t))]
        exact hstep_x x
    _ = (∑ x : FinConfig ι S, (fun y => g y * p y) x / tiltZ p k g x) * finOsc k g := by
        rw [Finset.sum_mul]
    _ = finOsc k g := by
        rw [sum_tilt_div_Z_eq_one p hp_pos g hg_pos hp_sum k, one_mul]

/-- **Generic summability of a `myCpow`-weighted column series**, for any nonnegative
coefficient sequence `b` — the same domination argument as `summable_myCpow_dobrushinB`, made
reusable so it can also bound the `finOsc · g` series appearing in Theorem 1.5. -/
theorem summable_myCpow_coef (b : ι → ℝ) (hb_nonneg : ∀ i, 0 ≤ b i)
    (c : ℝ) (hc_nonneg : 0 ≤ c) (hc_lt : c < 1) (hc : ∀ k, ∑ i : ι, dobrushinC p i k ≤ c)
    (k : ι) : Summable (fun m : ℕ => ∑ j : ι, myCpow p m j k * b j) := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty b with hM_def
  have hM_nonneg : 0 ≤ M := le_trans (hb_nonneg (Classical.arbitrary ι))
    (Finset.le_sup' b (Finset.mem_univ (Classical.arbitrary ι)))
  refine Summable.of_nonneg_of_le
    (fun m => Finset.sum_nonneg fun j _ => mul_nonneg (myCpow_nonneg p m j k) (hb_nonneg j))
    (fun m => ?_) ((summable_geometric_of_lt_one hc_nonneg hc_lt).mul_left M)
  calc ∑ j : ι, myCpow p m j k * b j
      ≤ ∑ j : ι, myCpow p m j k * M :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (Finset.le_sup' b (Finset.mem_univ j)) (myCpow_nonneg p m j k)
    _ = (∑ j : ι, myCpow p m j k) * M := by rw [Finset.sum_mul]
    _ ≤ c ^ m * M := mul_le_mul_of_nonneg_right (myCpow_col_sum_le p c hc_nonneg hc m k) hM_nonneg
    _ = M * c ^ m := mul_comm _ _

/-- **Föllmer's Theorem 1.5 / covariance estimate**: for a positive tilt `g` normalized so that
`Σₓ g(x)p(x) = 1`, the discrepancy between `p`-expectation and `(g·p)`-expectation of any test
function `f` is controlled by a Dobrushin-type sum of `f`'s oscillations, weighted by coefficients
built purely from `g`'s oscillations (via `dobrushinB_tilt_le`) — no reference to `g`'s
normalizing constant or to `p`'s conditional structure beyond the interaction matrix `C`. -/
theorem foellmer_theorem_1_5 (hp_pos : ∀ x, 0 < p x) (g : FinConfig ι S → ℝ)
    (hg_pos : ∀ x, 0 < g x) (hp_sum : ∑ x : FinConfig ι S, p x = 1)
    (hg_sum : ∑ x : FinConfig ι S, g x * p x = 1)
    (c : ℝ) (hc_nonneg : 0 ≤ c) (hc_lt : c < 1) (hc : ∀ k, ∑ i : ι, dobrushinC p i k ≤ c)
    (f : FinConfig ι S → ℝ) :
    |∑ x : FinConfig ι S, p x * f x - ∑ x : FinConfig ι S, (g x * p x) * f x|
      ≤ ∑ k : ι, (∑' m : ℕ, ∑ j : ι, myCpow p m j k * finOsc j g) * finOsc k f := by
  have hq_pos : ∀ x, 0 < (fun y => g y * p y) x := fun x => mul_pos (hg_pos x) (hp_pos x)
  have hstep := isEstimate_dobrushin_comparison p hp_pos (fun y => g y * p y) hq_pos hp_sum
    hg_sum c hc_nonneg hc_lt hc f
  refine le_trans hstep (Finset.sum_le_sum fun k _ => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (finOsc_nonneg k f)
  unfold dobrushinDcoef
  exact Summable.tsum_le_tsum
    (fun m => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left
        (dobrushinB_tilt_le p hp_pos g hg_pos hp_sum j) (myCpow_nonneg p m j k))
    (summable_myCpow_dobrushinB p (fun y => g y * p y) hq_pos c hc_nonneg hc_lt hc k)
    (summable_myCpow_coef p (fun j => finOsc j g) (fun j => finOsc_nonneg j g)
      c hc_nonneg hc_lt hc k)

end FiniteProb

/-! ## A concrete finite-volume instance

Two sites (`ι := Fin 2`), two states each (`S := Fin 2`). `p₀` is the i.i.d. uniform product
measure — Dobrushin's interaction matrix vanishes identically (`c := 0 < 1`), so the
summability condition is trivial. `g₀` is a genuine (non-constant) positive tilt, normalized so
that `Σₓ g₀(x)·p₀(x) = 1`. Instantiating `foellmer_theorem_1_5` at `(p₀, g₀)` therefore produces
a fully concrete covariance-estimate theorem with *no* remaining hypotheses beyond the choice of
test function `f`. -/

section ConcreteInstance

/-- The i.i.d. uniform product measure on two binary sites. -/
noncomputable def p₀ : FinConfig (Fin 2) (Fin 2) → ℝ := fun _ => 1 / 4

theorem p₀_pos : ∀ x, 0 < p₀ x := fun _ => by unfold p₀; norm_num

theorem p₀_sum : ∑ x : FinConfig (Fin 2) (Fin 2), p₀ x = 1 := by
  unfold p₀
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  norm_num

/-- For the i.i.d. `p₀`, every conditional probability is the uniform `1/2`. -/
theorem condProb_p₀ (k : Fin 2) (x : FinConfig (Fin 2) (Fin 2)) (t : Fin 2) :
    condProb p₀ k x t = 1 / 2 := by
  simp only [condProb, condWeight, condNorm, p₀]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- Dobrushin's interaction matrix vanishes for the i.i.d. `p₀`: resampling any site cannot
change any conditional probability, since `p₀` has no cross-site dependence. -/
theorem dobrushinC_p₀ (i k : Fin 2) : dobrushinC p₀ i k = 0 := by
  apply le_antisymm
  · unfold dobrushinC
    refine Finset.sup'_le _ _ fun q _ => ?_
    have h0 : ∀ t, |condProb p₀ k (Function.update q.2.2 i q.1) t
        - condProb p₀ k (Function.update q.2.2 i q.2.1) t| = 0 := by
      intro t; rw [condProb_p₀, condProb_p₀]; simp
    simp [h0]
  · exact dobrushinC_nonneg p₀ i k

theorem hc_p₀ : ∀ k : Fin 2, ∑ i : Fin 2, dobrushinC p₀ i k ≤ (0 : ℝ) := by
  intro k; simp [dobrushinC_p₀]

/-- A genuinely non-constant positive tilt: doubles the weight of site-`0`-value-`0`
configurations relative to site-`0`-value-`1` ones, leaving site `1` untouched. -/
noncomputable def g₀ : FinConfig (Fin 2) (Fin 2) → ℝ := fun x => if x 0 = 0 then 3 / 2 else 1 / 2

theorem g₀_pos : ∀ x, 0 < g₀ x := by
  intro x; unfold g₀; split <;> norm_num

theorem g₀_sum : ∑ x : FinConfig (Fin 2) (Fin 2), g₀ x * p₀ x = 1 := by
  rw [reindex_sum_splitAt (0 : Fin 2) (fun x => g₀ x * p₀ x)]
  have hinner : ∀ w : {j // j ≠ (0 : Fin 2)} → Fin 2,
      ∑ sVal : Fin 2, g₀ ((splitAt (0 : Fin 2)).symm (sVal, w))
          * p₀ ((splitAt (0 : Fin 2)).symm (sVal, w))
        = 1 / 2 := by
    intro w
    simp only [g₀, p₀, splitAt_symm_apply_eq, Fin.sum_univ_two]
    norm_num
  simp only [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_subtype_compl,
    Fintype.card_fin]
  norm_num

/-- **The concrete, hypothesis-free covariance estimate**: for the i.i.d. two-site, two-state
model `p₀` tilted by `g₀`, the discrepancy between `p₀`- and `(g₀·p₀)`-expectations of any test
function `f` is bounded purely by `f`'s own oscillations (the Dobrushin coefficients collapse to
`finOsc · g₀` alone, since `c = 0`). -/
theorem foellmer_concrete_instance (f : FinConfig (Fin 2) (Fin 2) → ℝ) :
    |∑ x : FinConfig (Fin 2) (Fin 2), p₀ x * f x
        - ∑ x : FinConfig (Fin 2) (Fin 2), (g₀ x * p₀ x) * f x|
      ≤ ∑ k : Fin 2, (∑' m : ℕ, ∑ j : Fin 2, myCpow p₀ m j k * finOsc j g₀) * finOsc k f :=
  foellmer_theorem_1_5 p₀ p₀_pos g₀ g₀_pos p₀_sum g₀_sum 0 le_rfl (by norm_num) hc_p₀ f

end ConcreteInstance

end SteinGate
