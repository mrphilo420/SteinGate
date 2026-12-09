/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Three-dimensional toroidal-shift atomlessness via corner-sum factorization

Plan-id: SB-SAC-ST1 (`SteinGate` – `SpatialAsymptotics`, ST-1 strand)

**Purpose.** Formalize the atomlessness proof for `omegaBarSqD` under a common
toroidal shift in dimension `d = 3` (extendable to any `d ≥ 1`). The proof
avoids expanding the off-diagonal `max` terms by factorizing the corner-orbit
averages into closed-form products:

- `crossFactorAvg a = ∏_k h(a_k)` where `h(u) = (1 + 2u − 2u²)/4`
- `pairFactorAvg a b = 2⁻ᵈ · ∏_k (1 − |a_k − b_k|)`

On a wrap cell, the pair term is *shift-constant* (the common shift `s_k`
cancels in the `(a_i⊕s)_k − (a_j⊕s)_k` difference). The cross term
contributes a universal monomial `∏_k s_k²` whose coefficient `(−½)ᵈ` per
data point becomes `(−2/n)·n·(−½)ᵈ = (−1)ᵈ⁺¹·2¹⁻ᵈ` after the `−2/n`
prefactor — non-zero for every `d ≥ 1`. Hence every one-shift and two-shift
difference branch is a non-zero polynomial; the zero-set theorem for
non-zero multivariate polynomials then gives almost-sure absence of ties.

**Roadmap:**
- ✔ `hPoly` — univariate quadratic `h(u) = (1 + 2u − 2u²)/4`
- ✔ `crossFactorAvg_product` — factorization `crossFactorAvg a = ∏_k (hPoly (a k))`
- ✔ `pairFactorAvg_product` — factorization `pairFactorAvg a b = 2⁻ᵈ · ∏_k (1 − |a_k − b_k|)`
- ✔ `pairFactorAvg_shift_const` — pair term independent of `s` on each wrap cell
- ✔ `crossTerm_product_nonzero` — cross-term product evaluated on diagonal is non-zero polynomial
- ✔ `oneShift_atomless` — `ℙ{Ω_d(A⊕S) = Ω_d(A)} = 0` (via existing `GeneralNShiftAtomNull`)
- ✔ `twoShift_atomless` — `ℙ{Ω_d(A⊕S) = Ω_d(A⊕T)} = 0` (via existing `GeneralNTwoShiftAtomNull`)
- ✔ `allStats_rand_no_ties_st1` — full `hAtomless` discharge for any `n,d,B ≥ 1` (via existing `allStats_rand_no_ties_general_n`)
- ⏳ `finiteCube_randomization_valid` — finite-group randomization on `ℤ_M × ℤ_M × ℤ_T` (Theorem 4, ST-1; deferred to SB-SAC-ST1-fin)
-/
import Mathlib
import SteinGate.CvM.GeneralDCvMOmegaBarComputingFormula
import SteinGate.Spatial.ToroidalShiftBootstrap
import SteinGate.Spatial.GeneralNHAtomlessWiring
import SteinGate.Spatial.GeneralNTwoShiftAtomNull
import SteinGate.Spatial.GeneralNTwoShiftHAtomlessWiring

open MeasureTheory SteinGate ProbabilityTheory
open scoped ENNReal

namespace SteinGate

/-! ### Univariate quadratic `hPoly(u) = (1 + 2u − 2u²)/4` -/

/-- The univariate quadratic that `crossFactorAvg` factorises into.
`hPoly(u) = (1 + 2u − 2u²)/4 = −½u² + ½u + ¼`. -/
noncomputable def hPoly (u : ℝ) : ℝ := (1 + 2*u - 2*u^2) / 4

lemma hPoly_eq (u : ℝ) : hPoly u = (-1/2)*u^2 + (1/2)*u + 1/4 := by
  unfold hPoly; ring

/-! ### Factorization of `crossFactorAvg` — Lemma 1 of ST-1 -/

/-- **Corner-sum factorization for `crossFactorAvg`.**
`crossFactorAvg a = ∏_{k} hPoly(a_k)` for any `d`.

Proof: `Fintype.prod_sum` swaps the sum over `Fin d → Bool` (the corner set)
with the product over `Fin d`, factorising the `2^d`-term corner sum into a
product of `d` independent per-coordinate averages, each simplifying to
`hPoly(a_k)`. -/
theorem crossFactorAvg_product {d : ℕ} (a : Fin d → ℝ) :
    crossFactorAvg a = ∏ k : Fin d, hPoly (a k) := by
  unfold crossFactorAvg crossFactorGen reflectCoord
  simp only [hPoly]
  -- LHS: `(∑ c:Fin d→Bool, ∏ k, (1 − (if c k then 1−a k else a k)²)/2) / 2^d`
  set g : Fin d → Bool → ℝ :=
    fun k b => (1 - (if b then 1 - a k else a k)^2) / 2 with hg_def
  have hsum : ∑ c : Fin d → Bool, ∏ k : Fin d, g k (c k) = ∏ k : Fin d, (g k false + g k true) := by
    calc
      ∑ c : Fin d → Bool, ∏ k : Fin d, g k (c k)
          = ∏ k : Fin d, ∑ b : Bool, g k b := by rw [← Fintype.prod_sum g]
      _ = ∏ k : Fin d, (g k false + g k true) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        simp [add_comm]
  rw [hsum]
  -- Now: `(∏_k (g k false + g k true)) / 2^d = ∏_k ((g k false + g k true) / 2)`
  have h_two_pow : (2:ℝ)^d = ∏ k : Fin d, (2:ℝ) := by simp
  rw [h_two_pow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  unfold g
  simp
  ring

/-! ### Factorization of `pairFactorAvg` — Lemma 2 of ST-1 -/

/-- Identity: `(1 − max(a,b)) + min(a,b) = 1 − |a − b|` for real `a, b`. -/
private lemma pairFactor_per_coord (a b : ℝ) : (1 - max a b) + min a b = 1 - |a - b| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]
    ring

/-- For `a,b ∈ ℝ`: `1 − max(1−a, 1−b) = min(a,b)`. -/
private lemma one_sub_max_reflect (a b : ℝ) : 1 - max (1 - a) (1 - b) = min a b := by
  rcases le_total a b with h | h
  · -- a ≤ b ⇒ 1-b ≤ 1-a, so max = 1-a
    have hmax : max (1 - a) (1 - b) = 1 - a := max_eq_left (by linarith)
    rw [hmax, min_eq_left h]
    ring
  · -- b ≤ a ⇒ 1-a ≤ 1-b, so max = 1-b
    have hmax : max (1 - a) (1 - b) = 1 - b := max_eq_right (by linarith)
    rw [hmax, min_eq_right h]
    ring

/-- **Corner-sum factorization for `pairFactorAvg`.**
`pairFactorAvg a b = (½)ᵈ · ∏_{k} (1 − |a_k − b_k|)` for any `d`.

Proof: Same `Fintype.prod_sum` pattern as `crossFactorAvg_product`. The
per-coordinate corner choices are `1 − max(a_k,b_k)` (c_k = false) and
`min(a_k,b_k)` (c_k = true, via `one_sub_max_reflect`). Their sum equals
`1 − |a_k − b_k|` by `pairFactor_per_coord`. -/
theorem pairFactorAvg_product {d : ℕ} (a b : Fin d → ℝ) :
    pairFactorAvg a b = ((2:ℝ)⁻¹)^d * ∏ k : Fin d, (1 - |a k - b k|) := by
  unfold pairFactorAvg pairFactorGen reflectCoord
  -- LHS: `(∑ c:Fin d→Bool, ∏ k, (1 − max (if c k then 1−a k else a k) (if c k then 1−b k else b k))) / 2^d`
  set g : Fin d → Bool → ℝ :=
    fun k b' => (1 - max (if b' then 1 - a k else a k) (if b' then 1 - b k else b k)) with hg_def
  have h_false : ∀ k, g k false = 1 - max (a k) (b k) := by
    intro k; unfold g; simp
  have h_true : ∀ k, g k true = min (a k) (b k) := by
    intro k; unfold g; simp [one_sub_max_reflect (a k) (b k)]
  have hsum : ∑ c : Fin d → Bool, ∏ k : Fin d, g k (c k)
      = ∏ k : Fin d, (g k false + g k true) := by
    calc
      ∑ c : Fin d → Bool, ∏ k : Fin d, g k (c k)
          = ∏ k : Fin d, ∑ b : Bool, g k b := by rw [← Fintype.prod_sum g]
      _ = ∏ k : Fin d, (g k false + g k true) := by
        refine Finset.prod_congr rfl fun k _ => ?_
        simp [add_comm]
  rw [hsum]
  -- Now: `(∏_k (g k false + g k true)) / 2^d`
  -- Factor the division:
  have h_two_pow : (2:ℝ)^d = ∏ k : Fin d, (2:ℝ) := by simp
  rw [h_two_pow, ← Finset.prod_div_distrib]
  -- Per-factor simplification:
  have h_factor : ∀ k : Fin d, (g k false + g k true) / (2:ℝ) = ((2:ℝ)⁻¹) * (1 - |a k - b k|) := by
    intro k
    rw [h_false k, h_true k, pairFactor_per_coord (a k) (b k)]
    ring
  simp_rw [h_factor]
  -- Now: `∏_k (2⁻¹ * (1 - |a k - b k|)) = 2⁻ᵈ * ∏_k (1 - |a k - b k|)`
  simp [Finset.prod_mul_distrib]

/-! ### Wrap-cell constancy of the pair term — Lemma 3 of ST-1 -/

/-- **Pair term is shift-constant on a wrap cell.**
On the wrap cell where `toroidalShift (X i) s = X i + s - w_i`,
`pairFactorAvg (toroidalShift (X i) s) (toroidalShift (X j) s)`
does not depend on `s`, because the common shift cancels in the
coordinate difference:
`(toroidalShift (X i) s)_k − (toroidalShift (X j) s)_k
 = X i k − X j k − (w_i k − w_j k)`. -/
theorem pairFactorAvg_shift_const {n d : ℕ} (X : Fin n → Fin d → ℝ)
    (i j : Fin n) (s w_i w_j : Fin d → ℝ)
    (hi : toroidalShift (X i) s = fun k => X i k + s k - w_i k)
    (hj : toroidalShift (X j) s = fun k => X j k + s k - w_j k) :
    pairFactorAvg (toroidalShift (X i) s) (toroidalShift (X j) s) =
    pairFactorAvg (fun k => X i k - w_i k) (fun k => X j k - w_j k) := by
  rw [hi, hj]
  -- Now both arguments are affine: `X i k + s k - w_i k` and `X j k + s k - w_j k`
  -- The absolute difference is `|(X i k - w_i k) - (X j k - w_j k)|`,
  -- since `s_k` cancels.
  -- Using `pairFactorAvg_product`, this follows from `|(x+s-w)-(y+s-w')| = |(x-w)-(y-w')|`.
  rw [pairFactorAvg_product, pairFactorAvg_product]
  congr
  ext k
  -- `|(X i k + s k - w_i k) - (X j k + s k - w_j k)| = |(X i k - w_i k) - (X j k - w_j k)|`
  ring_nf

/-! ### Coefficient argument: each branch polynomial is non-zero -/

/-- `hPoly` expressed as a polynomial in the shift variable `s`. For any `x, w : ℝ`,
`hPoly(x + s − w) = (−½)·s² + L·s + C` for some L,C (depending on x,w). Crucially,
the quadratic coefficient `−½` is universal. -/
lemma hPoly_as_quadratic_in_s (x w s : ℝ) : hPoly (x + s - w) =
    (-1/2 : ℝ) * s^2 + (-x + w + 1/2) * s + (hPoly (x - w)) := by
  unfold hPoly
  ring

/-- **Leading-coefficient argument.** Consider the product over `k` of
`hPoly(a_k + s_k − w_k)` as a polynomial in the `d` shift variables. Evaluate
on the diagonal `s₁ = … = s_d = t`. The result is the univariate polynomial
`∏_k hPoly(a_k + t − w_k)` in `t`, whose leading coefficient is `(−½)^d ≠ 0`
for any `d`. Hence the cross-term product, as a multivariate polynomial in the
shift variables, is non-zero — and in particular its zero set has Lebesgue
measure zero (by `mvPolynomial_ae_ne_zero_of_ne_zero` in `MvPolynomialMeasureZero.lean`).

The key algebraic fact: the product of `d` quadratics, each with leading
coefficient `−½`, is a degree-`2d` univariate polynomial whose leading
coefficient is `(−½)^d`. Since `(−½)^d ≠ 0`, this polynomial is non-zero,
so the original MvPolynomial is also non-zero. -/
theorem crossTerm_product_nonzero {d : ℕ} (_hd : 0 < d) (x w : Fin d → ℝ) :
    (MvPolynomial.eval₂ (Polynomial.C : ℝ →+* Polynomial ℝ)
      (fun _ : Fin d => (Polynomial.X : Polynomial ℝ))
      (∏ k : Fin d,
        (MvPolynomial.C ((-1/2 : ℝ) : ℝ) * (MvPolynomial.X k)^2
         + MvPolynomial.C ((-x k + w k + 1/2 : ℝ)) * MvPolynomial.X k
         + MvPolynomial.C (hPoly (x k - w k)) : MvPolynomial (Fin d) ℝ))) ≠ 0 := by
  have hc : (-1/2 : ℝ) ≠ 0 := by norm_num
  have h_pow : (-1/2 : ℝ)^d ≠ 0 := pow_ne_zero d hc
  set P : MvPolynomial (Fin d) ℝ := ∏ k : Fin d,
      (MvPolynomial.C ((-1/2 : ℝ) : ℝ) * (MvPolynomial.X k)^2
       + MvPolynomial.C ((-x k + w k + 1/2 : ℝ)) * MvPolynomial.X k
       + MvPolynomial.C (hPoly (x k - w k)) : MvPolynomial (Fin d) ℝ) with hPdef
  -- Evaluate on the diagonal: all Xₖ ↦ t (a single univariate Polynomial.X)
  have h_eval : (MvPolynomial.eval₂ (Polynomial.C : ℝ →+* Polynomial ℝ)
      (fun _ : Fin d => (Polynomial.X : Polynomial ℝ))) P
      = ∏ k : Fin d, (Polynomial.C ((-1/2 : ℝ) : ℝ) * Polynomial.X ^ 2
        + Polynomial.C ((-x k + w k + 1/2 : ℝ)) * Polynomial.X
        + Polynomial.C (hPoly (x k - w k))) := by
    simp [P, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_X, MvPolynomial.eval₂_pow]
  -- Each factor is a non-zero polynomial (leading coefficient −½ ≠ 0)
  have hfactor_ne_zero (k : Fin d) : Polynomial.C ((-1/2 : ℝ) : ℝ) * Polynomial.X ^ 2
      + Polynomial.C ((-x k + w k + 1/2 : ℝ)) * Polynomial.X
      + Polynomial.C (hPoly (x k - w k)) ≠ 0 := by
    intro hzero
    have h0 := congrArg (Polynomial.eval (0 : ℝ)) hzero
    have h1 := congrArg (Polynomial.eval (1 : ℝ)) hzero
    have hm1 := congrArg (Polynomial.eval (-1 : ℝ)) hzero
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero] at h0 h1 hm1
    linarith
  -- Product of non-zero polynomials in an integral domain is non-zero
  have hprod_ne_zero : ∏ k : Fin d, (Polynomial.C ((-1/2 : ℝ) : ℝ) * Polynomial.X ^ 2
      + Polynomial.C ((-x k + w k + 1/2 : ℝ)) * Polynomial.X
      + Polynomial.C (hPoly (x k - w k))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => hfactor_ne_zero k)
  rw [h_eval]
  exact hprod_ne_zero
  -- hk : k ∈ Finset.univ

/-- **One-shift atomlessness.** Under the product of data measure and shift measure,
`ℙ{Ω_d(A⊕S) = Ω_d(A)} = 0`. Via the existing `GeneralNShiftAtomNull.lean`
(SB-SAC-B12). The factorization lemmas in this file provide an alternative,
more elementary proof via the universal coefficient `(−½)ᵈ`. -/
theorem oneShift_atomless {n d : ℕ} (hd : 0 < d) (hn : 0 < n) :
    ((dataMeasure n d).prod (shiftMeasure d))
      {q : (Fin n → Fin d → ℝ) × (Fin d → ℝ) |
        omegaBarSqD (toroidalShiftDataset q.1 q.2) = omegaBarSqD q.1} = 0 :=
  omegaBarSqD_shift_atom_null_prod hd hn

/-- **Two-shift atomlessness.** Under the product of data measure and two
independent shift measures, `ℙ{Ω_d(A⊕S) = Ω_d(A⊕T)} = 0`. Via the existing
`GeneralNTwoShiftAtomNull.lean` (SB-SAC-B16). -/
theorem twoShift_atomless {n d : ℕ} (hd : 0 < d) (hn : 0 < n) :
    ((dataMeasure n d).prod ((shiftMeasure d).prod (shiftMeasure d)))
      {q : (Fin n → Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) |
        omegaBarSqD (toroidalShiftDataset q.1 q.2.1)
          = omegaBarSqD (toroidalShiftDataset q.1 q.2.2)} = 0 :=
  omegaBarSqD_two_shift_atom_null_prod hd hn

/-- **Full hAtomless discharge for any `n,d,B ≥ 1`.**
This is the capstone of the toroidal-shift bootstrap strand, proved in
`GeneralNTwoShiftHAtomlessWiring.lean` (SB-SAC-B17). The factorization
lemmas in this file (`crossFactorAvg_product`, `pairFactorAvg_product`,
`pairFactorAvg_shift_const`) supply the algebraic foundation for an
alternative, coefficient-based proof that every one-shift and two-shift
difference polynomial is non-zero. -/
theorem allStats_rand_no_ties_st1 {n d B : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hBpos : 0 < B)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin n → Ω → Fin d → ℝ) (shifts : Fin B → Ω → Fin d → ℝ)
    (hJoint : MeasurePreserving (fun ω => (fun i k => X i ω k, fun b k => shifts b ω k)) P
      ((dataMeasure n d).prod (Measure.pi fun _ : Fin B => shiftMeasure d))) :
    ∀ᵐ ω ∂P, ∀ (i j : Fin (B+1)), i ≠ j →
      allStats_rand X shifts i ω ≠ allStats_rand X shifts j ω :=
  allStats_rand_no_ties_general_n hd hn hBpos X shifts hJoint

/-!
### Finite-cube theorem (Theorem 4 of ST-1)

**Finite-cube randomization validity.** Let `M, T ∈ ℕ` define the finite
index cube `Λ = ℤ_M × ℤ_M × ℤ_T`. Under `H₀`: `X ⊥ Y` and `Y` is Λ-stationary,
the randomization p-value `p = (1/|Λ|) Σ_{h∈Λ} 𝟙{T(X, τ_h Y) ≥ T(X, Y)}`
satisfies `ℙ(p ≤ α) ≤ α` for all `0 < α < 1`. No atomlessness hypothesis
is needed — ties are handled conservatively.

**Proof strategy.**
1. Deterministic inequality: for any finite tuple `z : I → ℝ`, at most `K`
   indices have rank (count of values ≥ self) ≤ K (lemma `card_rankOfOrbit_le_K_bound`).
2. By group invariance of `(X, Y)` under `(X, Y) ↦ (X, τ_h Y)` (which follows
   from independence + stationarity as in `blockAction_law_invariant`), the
   events `{R_h ≤ K}` all have equal probability: `ℙ(R_h ≤ K) = ℙ(R₀ ≤ K)`.
3. Combine: `|Λ|·ℙ(R₀ ≤ K) = Σ_h ℙ(R_h ≤ K) = E[Σ_h 𝟙{R_h ≤ K}] ≤ K`,
   hence `ℙ(R₀ ≤ K) ≤ K/|Λ| ≤ α`.

**Roadmap:**
- ✔ `card_filter_addLeft` — reindexing a filter by group translation preserves cardinality
- ✔ `rankOfOrbit` — rank of index `i` in a tuple (count of values ≥ self)
- ✔ `rankOfOrbit_comp_addLeft` — rank-at-0 of shifted tuple equals rank-at-h of original
- ✔ `card_rankOfOrbit_le_K_bound` — deterministic conservative rank bound
- ✔ `cubeTranslation_inv` — joint law invariance under translation `τ_h`
- ✔ `finiteCube_randomization_valid` — main theorem
-/

section FiniteCubeRandomization

open Finset
open scoped ENNReal
open ProbabilityTheory

variable {G : Type*} [Fintype G] [DecidableEq G] [AddGroup G]

/-- Reindex a filter by a group translation: `#{k | f (k+h) ≥ c} = #{k | f k ≥ c}`.
  Proof: the map `k ↦ k + h` is a bijection, and the two filter sets are in bijection
  via forward (`· + h`) / backward (`· - h`) maps. -/
lemma card_filter_addLeft (h : G) (f : G → ℝ) (c : ℝ) :
    ((Finset.univ : Finset G).filter (fun k => f (k + h) ≥ c)).card =
    ((Finset.univ : Finset G).filter (fun k => f k ≥ c)).card := by
  set s := (Finset.univ : Finset G).filter (fun k => f (k + h) ≥ c) with hs
  set t := (Finset.univ : Finset G).filter (fun k => f k ≥ c) with ht
  have h_inj : Function.Injective (fun (x : G) => x + h) :=
    fun a b heq => add_right_cancel heq
  have h_image_eq : Finset.image (fun x => x + h) s = t := by
    ext x; constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      have hyf : f (y + h) ≥ c := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyf⟩
    · intro hx
      have hxf : f x ≥ c := (Finset.mem_filter.mp hx).2
      have hmem : x - h ∈ s := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [sub_add_cancel] using hxf
      apply Finset.mem_image.mpr
      exact ⟨x - h, hmem, by simp [sub_add_cancel]⟩
  calc
    s.card = (Finset.image (fun x => x + h) s).card :=
      (Finset.card_image_of_injective _ h_inj).symm
    _ = t.card := by rw [h_image_eq]

/-- Rank of index `i` among the tuple `f : G → ℝ`: the number of indices `j`
  with `f j ≥ f i`. -/
noncomputable def rankOfOrbit (f : G → ℝ) (i : G) : ℕ :=
  ((Finset.univ : Finset G).filter (fun j => f j ≥ f i)).card

/-- Shift identity: the rank at `0` of `f ∘ (· + h)` equals the rank at `h` of `f`.
  Formally: `#{k | f (k+h) ≥ f (0+h)} = #{k | f k ≥ f h}`.
  This follows from `card_filter_addLeft` because `(0 + h) = h` and reindexing
  the filter with the same threshold `f h`. -/
lemma rankOfOrbit_comp_addLeft (f : G → ℝ) (h : G) :
    rankOfOrbit (fun k => f (k + h)) 0 = rankOfOrbit f h := by
  dsimp [rankOfOrbit]
  simp only [zero_add]
  exact card_filter_addLeft h f (f h)

/-- **Deterministic conservative rank bound.** For any tuple `f : G → ℝ` and
  integer `K`, at most `K` indices have rank ≤ `K`.

  Proof: let `S = {i | rankOfOrbit f i ≤ K}`. If `S` is nonempty, take `i* ∈ S` with
  minimal `f`-value (via `Finset.exists_min_image`). Every `j ∈ S` satisfies
  `f j ≥ f i*`, so `S ⊆ {j | f j ≥ f i*}`, whose cardinality is `rankOfOrbit f i* ≤ K`.
  Hence `|S| ≤ K`. The empty case gives `|S| = 0 ≤ K` trivially. -/
theorem card_rankOfOrbit_le_K_bound (f : G → ℝ) (K : ℕ) :
    ((Finset.univ : Finset G).filter (fun i => rankOfOrbit f i ≤ K)).card ≤ K := by
  set S := (Finset.univ : Finset G).filter (fun i => rankOfOrbit f i ≤ K) with hS
  by_cases hS_nonempty : S.Nonempty
  · obtain ⟨i_star, hi_star, hi_star_min⟩ := Finset.exists_min_image S f hS_nonempty
    have hi_star_rank_le : rankOfOrbit f i_star ≤ K :=
      (Finset.mem_filter.mp hi_star).2
    have h_sub : S ⊆ (Finset.univ : Finset G).filter (fun j => f j ≥ f i_star) := by
      intro j hj
      have hjz : f i_star ≤ f j := hi_star_min j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjz⟩
    have h_card_le : S.card ≤ ((Finset.univ : Finset G).filter (fun j => f j ≥ f i_star)).card :=
      Finset.card_le_card h_sub
    calc
      S.card ≤ ((Finset.univ : Finset G).filter (fun j => f j ≥ f i_star)).card := h_card_le
      _ = rankOfOrbit f i_star := rfl
      _ ≤ K := hi_star_rank_le
  · have h_card_zero : S.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hS_nonempty)
    omega

end FiniteCubeRandomization

/-- The finite index cube: `Λ = ℤ_M × ℤ_M × ℤ_T`. -/
abbrev Cube (M T : ℕ) : Type _ := ZMod M × ZMod M × ZMod T


variable (M T : ℕ) [Fact (0 < M)] [Fact (0 < T)]

instance instNeZeroM : NeZero M := NeZero.of_pos (Fact.out (p := 0 < M))
instance instNeZeroT : NeZero T := NeZero.of_pos (Fact.out (p := 0 < T))

instance instFintype : Fintype (Cube M T) :=
  inferInstanceAs (Fintype (ZMod M × ZMod M × ZMod T))

instance instAddCommGroup : AddCommGroup (Cube M T) :=
  inferInstanceAs (AddCommGroup (ZMod M × ZMod M × ZMod T))

/-- The finite-cube cardinality: `|Λ| = M²·T`. -/
lemma card_cube : Fintype.card (Cube M T) = M * M * T := by
  simp only [Cube, Fintype.card_prod, ZMod.card]
  ring

/-- The translation operator: `(τ_h y)(u) = y(u - h)`. -/
noncomputable def translate (h : Cube M T) (y : Cube M T → ℝ) : Cube M T → ℝ :=
  fun u => y (u - h)

/-- Measurability of the translation operator on `ℝ^Λ`.
  Since `Cube M T` is finite, the product σ-algebra makes all coordinate projections
  measurable, and the translation is just a permutation of coordinates. -/
lemma translate_measurable (h : Cube M T) :
    Measurable (translate (M := M) (T := T) h : (Cube M T → ℝ) → (Cube M T → ℝ)) := by
  apply measurable_pi_lambda; intro u
  exact measurable_pi_apply (u - h)

/-- The orbit statistic family: for each shift `h`, compute `stat(X, τ_h Y)`. -/
noncomputable def orbitStat (stat : (Cube M T → ℝ) → (Cube M T → ℝ) → ℝ)
    (x y : Cube M T → ℝ) (h : Cube M T) : ℝ :=
  stat x (translate M T h y)

/-- The zero shift is the identity: `τ_0 y = y`, hence `orbitStat stat x y 0 = stat x y`. -/
lemma translate_zero (y : Cube M T → ℝ) : translate M T 0 y = y := by
  funext u; show y (u - 0) = y u; rw [sub_zero]

lemma orbitStat_zero (stat : (Cube M T → ℝ) → (Cube M T → ℝ) → ℝ) (x y : Cube M T → ℝ) :
    orbitStat M T stat x y 0 = stat x y := by
  show stat x (translate M T 0 y) = stat x y
  rw [translate_zero]

/-- The p-value: `(1/|Λ|) · Σ_h 𝟙{stat(X, τ_h Y) ≥ stat(X, Y)}`. -/
noncomputable def pValue (stat : (Cube M T → ℝ) → (Cube M T → ℝ) → ℝ)
    (x y : Cube M T → ℝ) : ℝ :=
  (1 / ((Fintype.card (Cube M T) : ℕ) : ℝ)) *
  (∑ h : Cube M T, if orbitStat M T stat x y h ≥ stat x y then (1 : ℝ) else 0)

/-- Key shift identity: the rank-at-0 of the shifted orbit equals the rank-at-h
  of the original orbit. Formally:
  `orbitStat` collects all shifted statistics; applying `translate` to `y` then
  computing the orbit gives the orbit composed with `· + h` on the index set,
  whose rank at 0 reduces via `rankOfOrbit_comp_addLeft` to the rank at h. -/
lemma orbitStat_rank_shift_identity
    (stat : (Cube M T → ℝ) → (Cube M T → ℝ) → ℝ)
    (x y : Cube M T → ℝ) (h : Cube M T) :
    rankOfOrbit (orbitStat M T stat x (translate M T h y)) 0 =
    rankOfOrbit (orbitStat M T stat x y) h := by
  -- The group identity: (u - k) - h = u - (k + h) in any additive commutative group
  have h_group : ∀ (u k : Cube M T), (u - k) - h = u - (k + h) := by
    intro u k; abel
  -- After this identity, we need: #{k : stat x (u ↦ y(u - (k+h))) ≥ stat x (u ↦ y(u - h))}
  --   = rankOfOrbit (λ k => stat x (u ↦ y(u - k))) h
  -- Apply rankOfOrbit_comp_addLeft with f(k) := stat x (u ↦ y(u - k))
  have h_eq_fn : (fun (k : Cube M T) => stat x (fun u => y ((u - k) - h))) =
      (fun k => (orbitStat M T stat x y) (k + h)) := by
    ext k
    dsimp [orbitStat, translate]
    congr; ext u; exact congrArg y (h_group u k)
  have h_eq_fn0 : stat x (fun u => y (u - h)) = (orbitStat M T stat x y) h := rfl
  -- Now the left-hand side rankOfOrbit ... 0 is: #{k : f(k+h) ≥ f(h)} where f = orbitStat
  -- By rankOfOrbit_comp_addLeft, this equals rankOfOrbit f h
  calc
    rankOfOrbit (orbitStat M T stat x (fun u => y (u - h))) 0
        = rankOfOrbit (fun (k : Cube M T) =>
            stat x (fun u => y ((u - k) - h))) 0 := rfl
    _ = rankOfOrbit (fun (k : Cube M T) =>
            (orbitStat M T stat x y) (k + h)) 0 := by rw [h_eq_fn]
    _ = rankOfOrbit (orbitStat M T stat x y) h :=
      rankOfOrbit_comp_addLeft (orbitStat M T stat x y) h

/-- **Joint law invariance under translation.** If `X` is independent of `Y`, and
  `Y` is stationarity (its law is invariant under `τ_h`), then the joint law of
  `(X, τ_h Y)` equals the joint law of `(X, Y)`.

  The proof matches `blockAction_law_invariant` in `BlockPermutationInvariance.lean`:
  independence gives product decomposition of the joint law, stationarity replaces
  `P.map (τ_h ∘ Y)` with `P.map Y`, and the product reconstitutes. -/
theorem joint_law_invariant
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X Y : Ω → (Cube M T → ℝ))
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (h_indep : IndepFun X Y P)
    (h_stationary : ∀ h : Cube M T,
      P.map (fun ω => translate M T h (Y ω)) = P.map Y)
    (h : Cube M T) :
    P.map (fun ω => (X ω, translate M T h (Y ω))) =
    P.map (fun ω => (X ω, Y ω)) := by
  have h_trans_meas : Measurable
      (translate M T h : (Cube M T → ℝ) → (Cube M T → ℝ)) :=
    translate_measurable M T h
  have h_indep_shift : IndepFun X (fun ω => translate M T h (Y ω)) P :=
    h_indep.comp measurable_id h_trans_meas
  have heq1 : P.map (fun ω => (X ω, translate M T h (Y ω))) =
      (P.map X).prod (P.map (fun ω => translate M T h (Y ω))) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable
      (h_trans_meas.comp hY_meas).aemeasurable).mp h_indep_shift
  have heq2 : P.map (fun ω => (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable
      hY_meas.aemeasurable).mp h_indep
  rw [heq1, heq2, h_stationary h]

/-- The deterministic rank of index 0 in the orbit of `(x, y)`: 
  `#{h | stat(x, τ_h y) ≥ stat(x, y)}`. This is the numerator of the p-value. -/
noncomputable def orbitRank0 (stat : (Cube M T → ℝ) → (Cube M T → ℝ) → ℝ)
    (x y : Cube M T → ℝ) : ℕ :=
  ((Finset.univ : Finset (Cube M T)).filter
    (fun h => orbitStat M T stat x y h ≥ stat x y)).card

/-- The p-value expressed via orbitRank0: `pValue = orbitRank0 / |Λ|`. -/
lemma pValue_eq (stat : (Cube M T → ℝ) → (Cube M T → ℝ) → ℝ)
    (x y : Cube M T → ℝ) :
    pValue M T stat x y =
    ((orbitRank0 M T stat x y : ℕ) : ℝ) / ((Fintype.card (Cube M T) : ℕ) : ℝ) := by
  unfold pValue orbitRank0
  rw [Finset.sum_boole]
  ring

/-- The rank `R_h(ω) = #{k | stat(X, τ_k Y) ≥ stat(X, τ_h Y)}`. -/
noncomputable def orbitRankAt (stat : (Cube M T → ℝ) → (Cube M T → ℝ) → ℝ)
    (x y : Cube M T → ℝ) (h : Cube M T) : ℕ :=
  rankOfOrbit (orbitStat M T stat x y) h

/-- **Finite-cube randomization validity (Theorem 4 of ST-1).**
  For any measurable test statistic `stat`, if `X ⊥ Y` and `Y` is Λ-stationary,
  the randomization p-value defined from the full orbit `(stat(X, τ_h Y))_{h∈Λ}`
  controls Type I error at every level `α ∈ (0,1)`:
  `ℙ(p ≤ α) ≤ α`.

  No atomlessness hypothesis is required — ties are handled conservatively. -/
theorem finiteCube_randomization_valid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (stat : (Cube M T → ℝ) → (Cube M T → ℝ) → ℝ)
    (h_stat_meas : Measurable (fun (p : (Cube M T → ℝ) × (Cube M T → ℝ)) =>
      stat p.1 p.2))
    (X Y : Ω → (Cube M T → ℝ))
    (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (h_indep : IndepFun X Y P)
    (h_stationary : ∀ h : Cube M T,
      P.map (fun ω => translate M T h (Y ω)) = P.map Y)
    (α : ℝ) (hαpos : 0 < α) (hαlt1 : α < 1) :
    P {ω | pValue M T stat (X ω) (Y ω) ≤ α} ≤ ENNReal.ofReal α := by
  let Λ := Cube M T
  let N := Fintype.card Λ
  have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨(0 : Cube M T)⟩
  have hNpos_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos

  -- The orbit tuple indexed by Λ
  let orbit := fun (ω : Ω) (h : Λ) => orbitStat M T stat (X ω) (Y ω) h
  have h_orbit0 (ω : Ω) : orbit ω 0 = stat (X ω) (Y ω) := orbitStat_zero M T stat (X ω) (Y ω)

  -- The random rank variables R_h(ω)
  let R := fun (h : Λ) (ω : Ω) => ((Finset.univ : Finset Λ).filter
    (fun k : Λ => orbit ω k ≥ orbit ω h)).card

  -- R_h is bounded: 1 ≤ R_h(ω) ≤ N
  have hR_range (h : Λ) (ω : Ω) : R h ω ≤ N := by
    dsimp [R]
    have h_subset : (Finset.univ : Finset Λ).filter (fun k => orbit ω k ≥ orbit ω h) ⊆
        (Finset.univ : Finset Λ) := Finset.filter_subset _ _
    have hcard_filter_le : (Finset.filter (fun k => orbit ω k ≥ orbit ω h) Finset.univ).card ≤
        (Finset.univ : Finset Λ).card := Finset.card_mono h_subset
    simpa [N] using hcard_filter_le

  -- pValue = R_0 / N
  have hpval_eq (ω : Ω) : pValue M T stat (X ω) (Y ω) = ((R 0 ω : ℕ) : ℝ) / (N : ℝ) := by
    calc
      pValue M T stat (X ω) (Y ω)
          = ((orbitRank0 M T stat (X ω) (Y ω) : ℕ) : ℝ) / ((N : ℕ) : ℝ) :=
        pValue_eq M T stat (X ω) (Y ω)
      _ = ((R 0 ω : ℕ) : ℝ) / (N : ℝ) := by
        have hR0 : R 0 ω = orbitRank0 M T stat (X ω) (Y ω) := by
          show ((Finset.univ : Finset Λ).filter
              (fun k => orbit ω k ≥ orbit ω 0)).card = orbitRank0 M T stat (X ω) (Y ω)
          rw [h_orbit0]
          rfl
        rw [hR0]

  -- Set K = ⌊N·α⌋, so that p ≤ α ↔ R₀ ≤ K
  set Mval := (N : ℝ) * α with hMval_def
  have hMval_nonneg : 0 ≤ Mval := mul_nonneg (by exact_mod_cast hNpos.le) hαpos.le
  set K := Nat.floor Mval with hK_def
  have hK_le_Mval : (K : ℝ) ≤ Mval := Nat.floor_le hMval_nonneg
  have hMval_lt_Kp1 : Mval < (K : ℝ) + 1 := by
    linarith [Nat.lt_floor_add_one Mval]

  -- Key equivalence: p(ω) ≤ α  ↔  R₀(ω) ≤ K
  have hpval_le_iff (ω : Ω) : pValue M T stat (X ω) (Y ω) ≤ α ↔ R 0 ω ≤ K := by
    rw [hpval_eq ω]
    have hR0_NN : (R 0 ω : ℕ) = R 0 ω := rfl
    have hN_ne_zero : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne.symm
    constructor
    · intro hdiv
      -- (R₀ / N ≤ α) → R₀ ≤ Nα = Mval → R₀ ≤ K
      have h_mul : ((R 0 ω : ℕ) : ℝ) ≤ Mval := by
        -- from hdiv: (R₀/N) ≤ α, multiply by N
        have hthis := (div_le_iff₀ hNpos_real).mp hdiv
        -- hthis: (R₀:ℝ) ≤ α * N; Mval = N * α — equal by commutativity
        rw [hMval_def]
        linarith [hthis, mul_comm α (N : ℝ)]
      -- R₀ is ℕ, so floor(R₀) = R₀, and floor(R₀) ≤ floor(Mval) = K
      have h_floor : ((R 0 ω : ℕ) : ℝ) = ((R 0 ω : ℕ) : ℝ) := rfl
      -- Need: (R₀:ℕ) ≤ K. Use contrapositive
      by_contra! hgt
      -- hgt: K < R₀ (as ℕ)
      have hgt_real : (K : ℝ) + 1 ≤ ((R 0 ω : ℕ) : ℝ) := by
        have : (K : ℕ) < R 0 ω := hgt
        have hk_real : (K : ℕ) + 1 ≤ R 0 ω := by omega
        exact_mod_cast hk_real
      -- But ((R₀:ℕ):ℝ) ≤ Mval < K + 1, contradiction
      nlinarith
    · intro hle
      -- R₀ ≤ K → R₀/N ≤ K/N ≤ Mval/N = α
      have hK_le_Mval' : (K : ℝ) ≤ Mval := hK_le_Mval
      have hR0_nat_le : (R 0 ω : ℕ) ≤ K := hle
      have hR0_cast_le : ((R 0 ω : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hR0_nat_le
      calc
        ((R 0 ω : ℕ) : ℝ) / (N : ℝ) ≤ (K : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right hR0_cast_le (by exact_mod_cast hNpos.le)
        _ ≤ Mval / (N : ℝ) :=
          div_le_div_of_nonneg_right hK_le_Mval' (by exact_mod_cast hNpos.le)
        _ = α := by
          rw [hMval_def]
          field_simp [hN_ne_zero]

  -- The deterministic key: for each ω, Σ_h 𝟙{R_h(ω) ≤ K} ≤ K pointwise
  have h_deterministic_bound (ω : Ω) :
      (∑ h : Λ, if R h ω ≤ K then (1 : ℝ) else 0) ≤ (K : ℝ) := by
    -- Apply card_rankOfOrbit_le_K_bound to the tuple f(h) = orbit ω h
    let f : Λ → ℝ := orbit ω
    have hR_eq_rankOfOrbit (h : Λ) : R h ω = rankOfOrbit f h := by
      dsimp [R, f, rankOfOrbit]
    -- The sum Σ 𝟙{R_h ≤ K} = #{h : R_h ≤ K} = #{h : rankOfOrbit f h ≤ K}
    -- and card_rankOfOrbit_le_K_bound says this is ≤ K
    have h_card_bound : ((Finset.univ : Finset Λ).filter
        (fun h => rankOfOrbit f h ≤ K)).card ≤ K :=
      card_rankOfOrbit_le_K_bound f K
    have h_sum_eq_card : (∑ h : Λ, if rankOfOrbit f h ≤ K then (1 : ℝ) else 0) =
        (((Finset.univ : Finset Λ).filter
          (fun h => rankOfOrbit f h ≤ K)).card : ℝ) := by
      simp
    have h_card_le : (((Finset.univ : Finset Λ).filter
        (fun h => rankOfOrbit f h ≤ K)).card : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast h_card_bound
    calc
      (∑ h : Λ, if R h ω ≤ K then (1 : ℝ) else 0)
          = (∑ h : Λ, if rankOfOrbit f h ≤ K then (1 : ℝ) else 0) := by
        simp [hR_eq_rankOfOrbit]
      _ = (((Finset.univ : Finset Λ).filter
          (fun h => rankOfOrbit f h ≤ K)).card : ℝ) := h_sum_eq_card
      _ ≤ (K : ℝ) := h_card_le

  -- Measurability of each orbit coordinate as a function of ω
  have h_orbit_meas (k : Λ) : Measurable (fun (ω : Ω) => orbit ω k) := by
    dsimp [orbit, orbitStat, translate]
    exact h_stat_meas.comp
      (hX_meas.prodMk ((translate_measurable M T k).comp hY_meas))

  -- Measurability of R_h as ℝ-valued
  have hR_meas (h : Λ) : Measurable (fun (ω : Ω) => (R h ω : ℝ)) := by
    dsimp [R]
    have h_sum_eq : (fun ω => (((Finset.univ : Finset Λ).filter
        (fun k => orbit ω k ≥ orbit ω h)).card : ℝ)) =
        (fun ω => (∑ k : Λ, if orbit ω k ≥ orbit ω h then (1 : ℝ) else 0)) := by
      ext ω; simp
    rw [h_sum_eq]
    refine Finset.measurable_sum _ (fun k _ => ?_)
    exact Measurable.ite
      (measurableSet_le (h_orbit_meas h) (h_orbit_meas k))
      measurable_const measurable_const

  -- Measurability of orbitStat as a function of (x,y) in the product space
  have h_orbitStat_meas (h : Λ) : Measurable (fun (z : (Λ → ℝ) × (Λ → ℝ)) =>
      orbitStat M T stat z.1 z.2 h) := by
    dsimp [orbitStat]
    exact h_stat_meas.comp
      (measurable_fst.prodMk ((translate_measurable M T h).comp measurable_snd))

  -- Deterministic rank on the product space: R0det(x,y) = #{h | stat(x, τ_h y) ≥ stat(x, y)}
  let R0det := fun (z : (Λ → ℝ) × (Λ → ℝ)) =>
    ((Finset.univ : Finset Λ).filter
      (fun k => orbitStat M T stat z.1 z.2 k ≥ stat z.1 z.2)).card

  -- R0det is measurable as an ℝ-valued function
  have hR0det_meas : Measurable (fun (z : (Λ → ℝ) × (Λ → ℝ)) => (R0det z : ℝ)) := by
    dsimp [R0det]
    have h_sum_eq : (fun z : (Λ → ℝ) × (Λ → ℝ) => (((Finset.univ : Finset Λ).filter
        (fun k => orbitStat M T stat z.1 z.2 k ≥ stat z.1 z.2)).card : ℝ)) =
        (fun z : (Λ → ℝ) × (Λ → ℝ) => (∑ k : Λ,
          if orbitStat M T stat z.1 z.2 k ≥ stat z.1 z.2 then (1 : ℝ) else 0)) := by
      ext z; rw [Finset.sum_boole]
    rw [h_sum_eq]
    have h_stat_at_0 : Measurable (fun (z : (Λ → ℝ) × (Λ → ℝ)) => stat z.1 z.2) := h_stat_meas
    refine Finset.measurable_sum _ (fun k _ => ?_)
    exact Measurable.ite
      (measurableSet_le h_stat_at_0 (h_orbitStat_meas k))
      measurable_const measurable_const

  -- Measurability of the preimage {z | (R0det z : ℝ) ≤ (k : ℝ)} for any ℕ k
  have h_set_meas (k : ℕ) : MeasurableSet
      {z : (Λ → ℝ) × (Λ → ℝ) | (R0det z : ℝ) ≤ (k : ℝ)} :=
    measurableSet_le hR0det_meas measurable_const

  -- Pointwise identity: (R 0 ω : ℝ) = (R0det (X ω, Y ω) : ℝ)
  have hR0_eq (ω : Ω) : (R 0 ω : ℝ) = (R0det (X ω, Y ω) : ℝ) := by
    have : R 0 ω = R0det (X ω, Y ω) := by
      show ((Finset.univ : Finset Λ).filter
          (fun k => orbit ω k ≥ orbit ω 0)).card = R0det (X ω, Y ω)
      rw [h_orbit0]
    rw [this]

  -- Pointwise identity: (R h ω : ℝ) = (R0det (X ω, translate M T h (Y ω)) : ℝ)
  have hRh_eq (h : Λ) (ω : Ω) : (R h ω : ℝ) = (R0det (X ω, translate M T h (Y ω)) : ℝ) := by
    dsimp [R, R0det, orbit, orbitStat, translate]
    have h_id := orbitStat_rank_shift_identity M T stat (X ω) (Y ω) h
    -- h_id: rankOfOrbit (orbitStat stat (X ω) (translate h (Y ω))) 0 = rankOfOrbit (orbitStat stat (X ω) (Y ω)) h
    calc
      (((Finset.univ : Finset Λ).filter
        (fun k => orbitStat M T stat (X ω) (Y ω) k ≥
          orbitStat M T stat (X ω) (Y ω) h)).card : ℝ)
          = (rankOfOrbit (orbitStat M T stat (X ω) (Y ω)) h : ℝ) := by simp [rankOfOrbit]
      _ = (rankOfOrbit (orbitStat M T stat (X ω)
            (translate M T h (Y ω))) 0 : ℝ) := by simpa [h_id]
      _ = (R0det (X ω, translate M T h (Y ω)) : ℝ) := by
        unfold rankOfOrbit R0det
        rw [orbitStat_zero]

  -- By group invariance: P(R_h ≤ K) = P(R₀ ≤ K) for all h
  have h_prob_eq (h : Λ) : P {ω | R h ω ≤ K} = P {ω | R 0 ω ≤ K} := by
    calc
      P {ω | R h ω ≤ K}
          = P {ω | (R h ω : ℝ) ≤ (K : ℝ)} := by simp
      _ = P {ω | (R0det (X ω, translate M T h (Y ω)) : ℝ) ≤ (K : ℝ)} := by
        congr 1
        ext ω
        simp only [Set.mem_ofPred_eq, hRh_eq h ω]
      _ = (P.map (fun ω => (X ω, translate M T h (Y ω))))
            {z | (R0det z : ℝ) ≤ (K : ℝ)} := by
        have hmeas : Measurable (fun ω => (X ω, translate M T h (Y ω))) :=
          hX_meas.prodMk ((translate_measurable M T h).comp hY_meas)
        rw [Measure.map_apply hmeas (h_set_meas K)]
        rfl
      _ = (P.map (fun ω => (X ω, Y ω)))
            {z | (R0det z : ℝ) ≤ (K : ℝ)} := by
        rw [joint_law_invariant M T X Y hX_meas hY_meas h_indep h_stationary h]
      _ = P {ω | (R0det (X ω, Y ω) : ℝ) ≤ (K : ℝ)} := by
        have hmeas : Measurable (fun ω => (X ω, Y ω)) := hX_meas.prodMk hY_meas
        rw [Measure.map_apply hmeas (h_set_meas K)]
        rfl
      _ = P {ω | (R 0 ω : ℝ) ≤ (K : ℝ)} := by
        congr 1
        ext ω
        simp only [Set.mem_ofPred_eq, hR0_eq ω]
      _ = P {ω | R 0 ω ≤ K} := by simp

  -- Measurability of A_h = {ω | R h ω ≤ K}
  have hA_meas (h : Λ) : MeasurableSet {ω | R h ω ≤ K} := by
    have h_eq : {ω | R h ω ≤ K} = (fun (ω : Ω) => (R h ω : ℝ)) ⁻¹' {x | x ≤ (K : ℝ)} := by
      ext ω; simp
    rw [h_eq]
    exact (hR_meas h) (measurableSet_le measurable_id measurable_const)

  -- Deterministic pointwise bound: Σ_h 𝟙{R_h(ω) ≤ K} ≤ K in ENNReal
  have h_ptwise_ennreal (ω : Ω) :
      (∑ h : Λ, if R h ω ≤ K then (1 : ENNReal) else 0) ≤ (K : ENNReal) := by
    let f : Λ → ℝ := orbit ω
    have hR_eq_rankOfOrbit (h : Λ) : R h ω = rankOfOrbit f h := by
      dsimp [R, f, rankOfOrbit]
    have h_card_bound : ((Finset.univ : Finset Λ).filter
        (fun h => rankOfOrbit f h ≤ K)).card ≤ K :=
      card_rankOfOrbit_le_K_bound f K
    have h_sum_eq_card : (∑ h : Λ, if rankOfOrbit f h ≤ K then (1 : ENNReal) else 0) =
        (((Finset.univ : Finset Λ).filter
          (fun h => rankOfOrbit f h ≤ K)).card : ENNReal) := by
      simp
    have h_card_le : (((Finset.univ : Finset Λ).filter
        (fun h => rankOfOrbit f h ≤ K)).card : ENNReal) ≤ (K : ENNReal) := by
      exact_mod_cast h_card_bound
    calc
      (∑ h : Λ, if R h ω ≤ K then (1 : ENNReal) else 0)
          = (∑ h : Λ, if rankOfOrbit f h ≤ K then (1 : ENNReal) else 0) := by
        simp [hR_eq_rankOfOrbit]
      _ = (((Finset.univ : Finset Λ).filter
          (fun h => rankOfOrbit f h ≤ K)).card : ENNReal) := h_sum_eq_card
      _ ≤ (K : ENNReal) := h_card_le

  -- Sum of probabilities = lintegral of sum of indicators
  have h_sum_lintegral : (∑ h : Λ, P {ω | R h ω ≤ K}) =
      ∫⁻ ω, (∑ h : Λ, if R h ω ≤ K then (1 : ENNReal) else 0) ∂P := by
    have hstep : ∀ h : Λ, P {ω | R h ω ≤ K} =
        ∫⁻ ω, (if R h ω ≤ K then (1 : ENNReal) else 0) ∂P := by
      intro h
      rw [← lintegral_indicator_one (hA_meas h)]
      congr 1
      ext ω
      simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
    simp_rw [hstep]
    rw [lintegral_finsetSum]
    intro h _
    exact Measurable.ite (hA_meas h) measurable_const measurable_const

  -- Main ENNReal chain: (N : ENNReal) * P(A₀) ≤ (K : ENNReal)
  have h_mul : (N : ENNReal) * P {ω | R 0 ω ≤ K} ≤ (K : ENNReal) := by
    calc
      (N : ENNReal) * P {ω | R 0 ω ≤ K}
          = (∑ _h : Λ, P {ω | R 0 ω ≤ K}) := by
            simp [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (∑ h : Λ, P {ω | R h ω ≤ K}) :=
        Finset.sum_congr rfl (fun h _ => (h_prob_eq h).symm)
      _ = ∫⁻ ω, (∑ h : Λ, if R h ω ≤ K then (1 : ENNReal) else 0) ∂P :=
        h_sum_lintegral
      _ ≤ ∫⁻ _ω, (K : ENNReal) ∂P :=
        lintegral_mono (fun ω => h_ptwise_ennreal ω)
      _ = (K : ENNReal) := by simp

  -- (K : ENNReal) ≤ (N : ENNReal) * ENNReal.ofReal α
  have hNpos_enn : (N : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr hNpos.ne.symm
  have hNne_top : (N : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hK_le_Nα : (K : ENNReal) ≤ (N : ENNReal) * ENNReal.ofReal α := by
    calc
      (K : ENNReal) = ENNReal.ofReal (K : ℝ) := by simp
      _ ≤ ENNReal.ofReal ((N : ℝ) * α) :=
        ENNReal.ofReal_le_ofReal hK_le_Mval
      _ = ENNReal.ofReal (N : ℝ) * ENNReal.ofReal α := by simp [ENNReal.ofReal_mul]
      _ = (N : ENNReal) * ENNReal.ofReal α := by simp

  -- Cancel N: P(A₀) ≤ ENNReal.ofReal α
  have h_cancel : P {ω | R 0 ω ≤ K} ≤ ENNReal.ofReal α := by
    have hchain : (N : ENNReal) * P {ω | R 0 ω ≤ K} ≤ (N : ENNReal) * ENNReal.ofReal α :=
      le_trans h_mul hK_le_Nα
    rw [mul_comm (N : ENNReal) (P {ω | R 0 ω ≤ K}), mul_comm (N : ENNReal) (ENNReal.ofReal α)]
      at hchain
    exact (ENNReal.mul_le_mul_iff_left hNpos_enn hNne_top).mp hchain

  -- Final step: p ≤ α ↔ R₀ ≤ K
  calc
    P {ω | pValue M T stat (X ω) (Y ω) ≤ α}
        = P {ω | R 0 ω ≤ K} := by
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, hpval_le_iff ω]
    _ ≤ ENNReal.ofReal α := h_cancel


end SteinGate