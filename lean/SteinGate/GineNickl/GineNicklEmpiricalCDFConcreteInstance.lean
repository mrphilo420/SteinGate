/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# A complete, concrete instance of Ossiander's maximal inequality for the genuine empirical CDF

**Continues the M4 bracket-residual chaining thread's item 17**
(`GineNicklOssianderConcreteInstance.lean`, `BRACKET_RESIDUAL_ANDERSON.md`). That file closed a
complete, numerically explicit instance of `ossiander_single_scale_maximal` for the finite-chain
**partial-sum** case — a genuine theorem, but not yet an instance of the actual empirical-process
setting Ossiander's Theorem 3.3 is stated for. This file supplies that: a concrete instance where
`Z` is the **normalized empirical CDF process** `Z_n(t) := √n·(F_n(t) − F(t))` evaluated at a
dyadic grid, i.e. `empiricalProcess n X ν f` for `f` a genuine **function class** — the indicator
functions `1_{(-∞,t)}` — living inside `GineNicklDyadicIntervalCover.lean`'s own cover, rather than
an abstract bounded symmetric summand.

**What this closes.**
- `indLt c x := if x < c then 1 else 0` — the indicator of `(-∞, c)`, the textbook function class
  `F` for the empirical distribution function's own Donsker theorem.
- `bracketResidualHypothesis_unitBracket` — a genuinely more elementary fact than
  `Ossiander.lean`'s `bracketResidualHypothesis_finiteChain_general`: for **any** process
  `Z : Ω → ℕ → ℝ` (no independence, symmetry, or even measurability needed), a *unit* bracket
  `[l, l+1]` on an `ℕ`-chain satisfies `BracketResidualHypothesis` with constant `C = 1`, trivially
  — the only `f` with `l ≤ f ≤ l+1` are `f = l` (contributing nothing, since
  `η < |Z ω l − Z ω l| = 0` is false for `η > 0`) and `f = l+1` (giving exactly the hypothesis's
  own right-hand side), so the two sides of the bound are literally equal sets. This works for
  *any* chain, not just partial sums, because a unit bracket's "sup over the bracket" is not a
  genuine supremum at all — it is why no Lévy/Ottaviani machinery is needed here, unlike the
  general multi-point-bracket case `BracketResidualHypothesis` still leaves open.
- **`ossiander_single_scale_maximal_empiricalCDFInstance`**: for a genuine i.i.d. sample
  `X : Fin n → Ω → ℝ` with law `ν` (`IsIIDSample`) and any dyadic grid resolution `K`,
  `outerProb μ {ω | ∃f≤2^K, η < |Z_n(f/2^K)(ω) − Z_n(0)(ω)|} ≤ ENNReal.ofReal(2·2^K·2·exp(-(η/2)²/2))`
  where `Z_n(t) := empiricalProcess n X ν (indLt t)` is the actual normalized empirical CDF
  process. Unlike the partial-sum instance, the sub-Gaussian parameter here is **exactly `1`,
  independent of both `n` and the grid resolution `K`** — a genuine improvement over the
  partial-sum case's `N·M²`-scaled parameter, because indicator functions are uniformly bounded in
  `[0,1]` regardless of the interval width they indicate, so `hasSubgaussianMGF_empiricalProcess`
  gives the *same* parameter `((1-(-1))/2)² = 1` for every grid cell and every net-comparison to
  the origin — no widening/neighborhood trick (`HasSubgaussianMGF.of_le`) is needed at all.

**Honest scope note.** This still does **not** close `BracketResidualHypothesis` in the general
case Ossiander's own Theorem 3.3 needs (an arbitrary bracket `[l,u]` inside the *uncountable*
function class `F = {1_{(-∞,t)} : t ∈ ℝ}`, not merely a bracket between two adjacent *grid* points)
— it closes the maximal inequality for the empirical CDF evaluated at finitely many grid points, a
genuine but restricted instance. Extending from "finitely many grid points" to "every `t ∈ [0,1]`"
is exactly the recursive dyadic bracket-splitting content `BRACKET_RESIDUAL_ANDERSON.md` diagnoses
as still open (the atomic bracket-residual for a genuine uncountable bracket) — this file
demonstrates the maximal-inequality machinery on the actual empirical-process function class for
the first time, but the general hypothesis itself remains exactly as open as before. -/
import Mathlib
import SteinGate.GineNickl.GineNicklEmpiricalProcessSubGaussian
import SteinGate.GineNickl.GineNicklOssianderConcreteInstance

namespace SteinGate

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-- **The indicator of `(-∞, c)`** — the textbook function class for the empirical distribution
function's own Donsker theorem. -/
noncomputable def indLt (c x : ℝ) : ℝ := if x < c then (1:ℝ) else 0

theorem measurable_indLt (c : ℝ) : Measurable (indLt c) := by
  unfold indLt
  exact measurable_const.piecewise (measurableSet_lt measurable_id measurable_const)
    measurable_const

theorem indLt_mem_Icc (c x : ℝ) : indLt c x ∈ Set.Icc (0:ℝ) 1 := by
  unfold indLt
  split <;> norm_num

/-- Two indicator functions' difference is always in `[-1,1]`, **regardless of the gap between
their thresholds** — the fact making the sub-Gaussian parameter below `n`- and `K`-independent. -/
theorem indLt_sub_indLt_mem_Icc (c d x : ℝ) :
    indLt c x - indLt d x ∈ Set.Icc (-1:ℝ) 1 := by
  have h1 := indLt_mem_Icc c x
  have h2 := indLt_mem_Icc d x
  constructor <;> [linarith [h1.1, h2.2]; linarith [h1.2, h2.1]]

theorem measurable_indLt_sub (c d : ℝ) : Measurable (fun x => indLt c x - indLt d x) :=
  (measurable_indLt c).sub (measurable_indLt d)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **A unit bracket on any chain trivially satisfies `BracketResidualHypothesis` with `C = 1`**,
with no independence, symmetry, or measurability hypothesis on `Z` at all: the only `f` with
`l ≤ f ≤ l+1` are `f = l` (vacuous, since `η < 0` is false) and `f = l+1` (exactly the hypothesis's
own conclusion), so the two events coincide. -/
theorem bracketResidualHypothesis_unitBracket (Z : Ω → ℕ → ℝ) (l : ℕ) :
    BracketResidualHypothesis μ Z l (l+1) 1 where
  hC_nonneg := by norm_num
  bound η hη := by
    have hset_eq : {ω | ∃ f:ℕ, l ≤ f ∧ f ≤ l+1 ∧ η < |Z ω f - Z ω l|}
        = {ω | η < |Z ω (l+1) - Z ω l|} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨f, hf1, hf2, hf3⟩
        have hcase : f = l ∨ f = l + 1 := by omega
        rcases hcase with hcase | hcase
        · subst hcase; simp at hf3; linarith
        · subst hcase; exact hf3
      · intro h
        exact ⟨l+1, by omega, le_refl _, h⟩
    unfold outerProb
    rw [hset_eq]
    simp

/-- **Linearity of `empiricalProcess` in its function argument** (not previously exposed as its
own lemma): differencing two normalized empirical processes is the same as the normalized
empirical process of the difference. -/
theorem empiricalProcess_sub {S : Type*} [MeasurableSpace S] (n : ℕ) (X : Fin n → Ω → S)
    (ν : Measure S) (f g : S → ℝ) (hf : Integrable f ν) (hg : Integrable g ν) (ω : Ω) :
    empiricalProcess n X ν f ω - empiricalProcess n X ν g ω
      = empiricalProcess n X ν (fun s => f s - g s) ω := by
  unfold empiricalProcess
  rw [← mul_sub]
  congr 1
  rw [Finset.sum_sub_distrib, integral_sub hf hg]
  ring

/-- **The payoff**: Ossiander's Theorem 3.3 single-scale maximal inequality, genuinely instantiated
for the normalized empirical CDF process (`empiricalProcess n X ν (indLt ·)`) evaluated at a
dyadic grid of resolution `K`, for any genuine i.i.d. sample. The sub-Gaussian parameter is exactly
`1`, independent of `n` and `K`. -/
theorem ossiander_single_scale_maximal_empiricalCDFInstance
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : IsIIDSample μ n X ν) (K : ℕ) (η : ℝ) (hη : 0 < η) :
    outerProb μ {ω | ∃ f : ℕ, f ≤ 2^K ∧ η <
        |empiricalProcess n X ν (indLt ((f:ℝ) / 2^K)) ω
          - empiricalProcess n X ν (indLt ((0:ℝ) / 2^K)) ω|}
      ≤ ENNReal.ofReal (2 * ((2^K : ℕ):ℝ) * (1 + 1) *
          Real.exp (-(η / 2) ^ 2 / (2 * 1 ^ 2))) := by
  set N : ℕ := 2 ^ K with hN
  have hNpos : 0 < N := by positivity
  set Z : Ω → ℕ → ℝ := fun ω k => empiricalProcess n X ν (indLt ((k:ℝ) / N)) ω with hZ
  set Z' : Ω → Fin (N + 1) → ℝ := fun ω k => Z ω (k : ℕ) with hZ'
  have hint : ∀ c : ℝ, Integrable (indLt c) ν := fun c =>
    Integrable.of_mem_Icc 0 1 (measurable_indLt c).aemeasurable (ae_of_all _ (indLt_mem_Icc c))
  have hbracket : ∀ j : Fin N, BracketResidualHypothesis μ Z' (⟨(j:ℕ), by omega⟩ : Fin (N+1))
      (⟨(j:ℕ)+1, by omega⟩ : Fin (N+1)) 1 :=
    fun j => bracketResidualHypothesis_finRestrict
      (bracketResidualHypothesis_unitBracket Z (j:ℕ)) (by omega) (by omega)
  have hcover : ∀ f : Fin (N+1), ∃ j : Fin N,
      (⟨(j:ℕ), by omega⟩ : Fin (N+1)) ≤ f ∧ f ≤ (⟨(j:ℕ)+1, by omega⟩ : Fin (N+1)) := by
    intro f
    rcases lt_or_ge (f:ℕ) N with hlt | hge
    · refine ⟨⟨(f:ℕ), hlt⟩, ?_, ?_⟩ <;> simp [Fin.le_def]
    · refine ⟨⟨N - 1, by omega⟩, ?_, ?_⟩ <;> · simp only [Fin.le_def]; omega
  have hsubG_diff : ∀ c d : ℝ,
      HasSubgaussianMGF (empiricalProcess n X ν (fun s => indLt c s - indLt d s)) ((1:ℝ≥0)) μ := by
    intro c d
    have hbase := hasSubgaussianMGF_empiricalProcess hn h (measurable_indLt_sub c d)
      (a := -1) (b := 1) (fun s => indLt_sub_indLt_mem_Icc c d s)
    have hcoef : ((‖(1:ℝ) - (-1)‖₊ / 2 : ℝ≥0)) ^ 2 = (1 : ℝ≥0) := by
      apply NNReal.coe_injective
      have hval : ((1:ℝ) - (-1)) = 2 := by norm_num
      rw [hval]
      push_cast
      norm_num
    rwa [hcoef] at hbase
  have hedge : ∀ j : Fin N, ∀ t, 0 < t →
      μ {ω | t < |Z' ω (⟨(j:ℕ)+1, by omega⟩ : Fin (N+1)) - Z' ω (⟨(j:ℕ), by omega⟩ : Fin (N+1))|} ≤
        ENNReal.ofReal (2 * Real.exp (-t^2/(2*(1:ℝ)^2))) := by
    intro j t ht
    have hdiff : ∀ ω, Z' ω (⟨(j:ℕ)+1, by omega⟩ : Fin (N+1))
        - Z' ω (⟨(j:ℕ), by omega⟩ : Fin (N+1))
        = empiricalProcess n X ν (fun s => indLt (((j:ℕ)+1:ℝ)/N) s - indLt ((j:ℕ)/N:ℝ) s) ω := by
      intro ω
      simp only [hZ', hZ]
      push_cast
      exact empiricalProcess_sub n X ν _ _ (hint _) (hint _) ω
    have hsubG := hsubG_diff (((j:ℕ)+1:ℝ)/N) ((j:ℕ)/N:ℝ)
    have hle := abs_tail_le_of_hasSubgaussianMGF hsubG ht
    have hsetEq : {ω | t < |Z' ω (⟨(j:ℕ)+1, by omega⟩ : Fin (N+1))
        - Z' ω (⟨(j:ℕ), by omega⟩ : Fin (N+1))|}
        = {ω | t < |empiricalProcess n X ν
            (fun s => indLt (((j:ℕ)+1:ℝ)/N) s - indLt ((j:ℕ)/N:ℝ) s) ω|} := by
      ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hdiff]
    rw [hsetEq]
    push_cast at hle
    convert hle using 3
    norm_num
  have hnet : ∀ j : Fin N, ∀ t, 0 < t →
      μ {ω | t < |Z' ω (⟨(j:ℕ), by omega⟩ : Fin (N+1)) - Z' ω (0 : Fin (N+1))|} ≤
        ENNReal.ofReal (2 * Real.exp (-t^2/(2*(1:ℝ)^2))) := by
    intro j t ht
    have hdiff : ∀ ω, Z' ω (⟨(j:ℕ), by omega⟩ : Fin (N+1)) - Z' ω (0 : Fin (N+1))
        = empiricalProcess n X ν (fun s => indLt ((j:ℕ)/N:ℝ) s - indLt ((0:ℝ)/N) s) ω := by
      intro ω
      simp only [hZ', hZ, Fin.val_zero, Nat.cast_zero]
      exact empiricalProcess_sub n X ν _ _ (hint _) (hint _) ω
    have hsubG := hsubG_diff ((j:ℕ)/N:ℝ) ((0:ℝ)/N)
    have hle := abs_tail_le_of_hasSubgaussianMGF hsubG ht
    have hsetEq : {ω | t < |Z' ω (⟨(j:ℕ), by omega⟩ : Fin (N+1)) - Z' ω (0 : Fin (N+1))|}
        = {ω | t < |empiricalProcess n X ν
            (fun s => indLt ((j:ℕ)/N:ℝ) s - indLt ((0:ℝ)/N) s) ω|} := by
      ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hdiff]
    rw [hsetEq]
    push_cast at hle
    convert hle using 3
    norm_num
  have hkey := ossiander_single_scale_maximal μ Z' (0 : Fin (N+1))
    (fun j : Fin N => (⟨(j:ℕ), by omega⟩ : Fin (N+1)))
    (fun j : Fin N => (⟨(j:ℕ)+1, by omega⟩ : Fin (N+1))) hcover
    (fun _ => 1) hbracket 1 (by norm_num) (fun _ => le_refl 1) 1 hedge hnet η hη
  have hset_eq : {ω | ∃ f : Fin (N+1), η < |Z' ω f - Z' ω (0 : Fin (N+1))|}
      = {ω | ∃ f : ℕ, f ≤ N ∧ η <
          |empiricalProcess n X ν (indLt ((f:ℝ) / N)) ω
            - empiricalProcess n X ν (indLt ((0:ℝ) / N)) ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hZ', hZ, Fin.val_zero, Nat.cast_zero]
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨(f:ℕ), by omega, hf⟩
    · rintro ⟨f, hfN, hf⟩
      exact ⟨⟨f, by omega⟩, hf⟩
  unfold outerProb at hkey ⊢
  rw [hset_eq] at hkey
  simpa [hN] using hkey

end SteinGate
