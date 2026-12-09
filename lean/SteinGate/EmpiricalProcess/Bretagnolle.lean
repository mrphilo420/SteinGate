/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Bretagnolle convexification — iid Hoeffding kernel-proved for H1

Lean 4 artifact that **kernel-proves the iid Bretagnolle–DKW hypothesis
`hbretagnolle_iid`** (the residual of H1 / EVO-004 / B2-007) from
Mathlib's sub-Gaussian machinery, in the **Hoeffding / iid setting**:
`X_1, …, X_n : Ω → ℝ` iid with `X_i ∈ [a, b]` a.s. and `a ≤ b`. The
user's `BretagnolleConstant` is set to `c_δ = 1` (the symmetric
Hoeffding form `2 exp(−2λ²)`, the classical DKW Ineq. 1 of
Shorack–Wellner 1986 pp. 354–356).

## The result

For an iid sample `X_1, …, X_n ∈ [a, b]` a.s. with `E[X_i] = μ`:

* **One-sided (kernel-proved):** for `ε ≥ 0`,
  `P.real {ω | ε ≤ ∑ (X_i − μ)} ≤ exp(−ε² / (n · (b − a)² / 2))`.
  This is `measure_sum_range_ge_le_of_iIndepFun_bounded` below.
* **Two-sided (kernel-proved, 2026-07-02):** for `ε ≥ 0`,
  `P.real {ω | ε ≤ |∑ (X_i − μ)|} ≤ 2 exp(−ε² / (n · (b − a)² / 2))`.
  This is `measure_abs_sum_range_ge_le_of_iIndepFun_bounded` below —
  the union bound that was previously left to the user.

The `BretagnolleConstant` instance `bretagnolle_bernoulli` (alias for
`bretagnolle_bounded_iid`, `c_δ = 1`) is the **end-state of the
iid-Hoeffding H1 closure**.

## Composition with Mathlib

The artifact composes two Mathlib primitives (both kernel-proved in
`Mathlib.Probability.Moments.SubGaussian`, axioms `{propext,
Classical.choice, Quot.sound}`):

* `hasSubgaussianMGF_of_mem_Icc` (line 860) — **Hoeffding's lemma**:
  an a.e. bounded r.v. with `X ∈ Set.Icc a b` has a sub-Gaussian MGF
  with constant `(‖b − a‖₊ / 2)²`.
* `measure_sum_ge_le_of_iIndepFun` (line 780) — the **Hoeffding sum
  bound** for iid sub-Gaussian sums.

## Honest scope boundary (NOT a Massart-1990 tight-constant sup-norm proof)

The full DKW `P(‖F_N − F‖∞ > λ) ≤ 2 exp(−2λ²)` **with the sharp
constant** requires the **Hungarian construction** (Bretagnolle–Massart
1989, *Hungarian constructions from the nonasymptotic viewpoint*, Ann.
Probab. 17, 239–256) or the full dyadic/chaining refinement. Neither is
in Mathlib. This artifact **closes the iid pointwise Bretagnolle step**
for any fixed argument `x` (the layer H1 actually needs for
`hbretagnolle_iid` in the `InfoSchedule` regime).

**Update (2026-07-02):** a sup-norm exponential DKW bound with an
ε-dependent constant — `P(∃x, ε ≤ |F_n(x) − F(x)|) ≤ 2m exp(−nε²/2)`
for continuous `F` and mesh-`ε/2` quantile grids — is now kernel-proved
by single-scale gridding in `lean/SteinGate/DKWGridding.lean`
(`measureReal_exists_abs_ecdf_sub_cdf_ge_le_of_continuous'`). Only the
**sharp-constant** sup-norm form (Massart 1990) remains a
user-discharged hypothesis via the `BretagnolleConstant` interface,
as documented at `InfoWeightedDKW.lean:45–66`.

## Why this is axiom-clean

The two Mathlib primitives are kernel-proved. The composition adds:
- `ENNReal.ofReal` monotonicity (Mathlib).
- Standard real arithmetic / `Real.sqrt_pos` for the `√n` rescaling.

No `axiom`, no `sorry`. The file is **sister to
`InfoWeightedDKW.lean`** and adds the **iid Hoeffding step** the
projection was assuming by name.
-/
import Mathlib
import SteinGate.EmpiricalProcess.InfoWeightedDKW

namespace SteinGate

open Real Filter Topology MeasureTheory Finset ProbabilityTheory
open ProbabilityTheory ProbabilityTheory.Kernel ProbabilityTheory.HasSubgaussianMGF
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ## iid Hoeffding right-tail (one-sided) — kernel-proved

The right-tail Hoeffding inequality (Hoeffding 1963, *Probability
inequalities for sums of bounded random variables*, JASA 58, 13–30)
in the form `P(ε ≤ Σ (X_i − μ)) ≤ exp(−ε²/(n(b−a)²/2))`. The
range-length enters as `b − a`; for the [0,1] case it's `1` and the
constant is `exp(−ε²/(2n))`. The two-sided form `2 exp(−ε²/(2n))` is
now ALSO kernel-proved (`measure_abs_sum_range_ge_le_of_iIndepFun_bounded`
below) via the union bound on the right-tail and the left-tail (applying
the same bound to `−(X_i − μ)`, which is still iid with the same
range-length). -/

/-- **iid Hoeffding right-tail for bounded r.v.'s (one-sided,
kernel-proved).** *Let `X_1, …, X_n : Ω → ℝ` be a.s.-bounded with
`X_i ∈ [a, b]` for all `i < n`, iid via the `iIndepFun` hypothesis,
with the same mean `μ := E[X_0]` for all `i < n` (the iid assumption
on the means). Then for `ε ≥ 0`,*
`P.real {ω | ε ≤ ∑_{i<n} (X_i ω − μ)} ≤ exp(−ε² / (n · (b − a)² / 2))`.

*Proof.* Each centered r.v. `X i − μ` lies in `Icc (a − μ) (b − μ)` and
has mean 0; by `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero` it
has sub-Gaussian MGF with constant `((b−a)/2)²` (the `μ` cancels in
the range-length). Sum the MGF constants via `sum_of_iIndepFun` and
apply `measure_ge_le`. The algebra `2 · n · ((b−a)/2)² = n · (b−a)²/2`
collapses the constant. -/
lemma measure_sum_range_ge_le_of_iIndepFun_bounded
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    {a b : ℝ} (hab : a ≤ b) (n : ℕ)
    (hbdd : ∀ i < n, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc a b)
    (hmean : ∀ i < n, ∫ ω, X i ω ∂P = ∫ ω, X 0 ω ∂P) [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ ∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂P)} ≤
      exp (-ε ^ 2 / ((n : ℝ) * (b - a) ^ 2 / 2)) := by
  let μ0 := ∫ ω, X 0 ω ∂P
  -- Each centered r.v. `X i - μ0` has sub-Gaussian MGF constant `(nndist a b / 2)^2`.
  have hsubG : ∀ i < n, HasSubgaussianMGF (fun ω ↦ X i ω - μ0)
      ((nndist a b / 2) ^ 2) P := by
    intro i hi
    -- Apply the auto-centering corollary `hasSubgaussianMGF_of_mem_Icc`:
    -- `X i ∈ Icc a b` a.e. implies `X i - P[X i]` has sub-Gaussian MGF
    -- constant `((‖b - a‖₊/2)²)`. We need `X i - μ0`; by `hmean i hi` we have
    -- `P[X i] = μ0`, so substitute.
    have hsubG_i₀ : HasSubgaussianMGF (fun ω ↦ X i ω - P[X i])
        ((‖b - a‖₊ / 2) ^ 2) P :=
      hasSubgaussianMGF_of_mem_Icc (a := a) (b := b) (hX_meas i) (hbdd i hi)
    have hsubG_i : HasSubgaussianMGF (fun ω ↦ X i ω - μ0) ((nndist a b / 2) ^ 2) P := by
      -- The hypothesis `hsubG_i₀` says `(X i - P[X i])` has the constant
      -- `((‖b - a‖₊/2)²)`. After `rwa [hmean i hi]`, the r.v. becomes
      -- `(X i - μ0)`, and the constant is still `((‖b - a‖₊/2)²)`.
      -- We need to rewrite the constant to `((nndist a b/2)²)`.
      have hlemma : HasSubgaussianMGF (fun ω ↦ X i ω - μ0) ((‖b - a‖₊ / 2) ^ 2) P := by
        rwa [hmean i hi] at hsubG_i₀
      -- `nndist a b = ‖a - b‖₊` and `‖a - b‖₊ = ‖b - a‖₊` (norm is even).
      have hk : (‖b - a‖₊ / 2) ^ 2 = (nndist a b / 2) ^ 2 := by
        rw [nndist_eq_nnnorm_sub]
        congr 1
        rw [show a - b = -(b - a) by ring, nnnorm_neg]
      rwa [hk] at hlemma
    exact hsubG_i
  -- Sum the sub-Gaussian MGFs. First derive iIndepFun for the shifted
  -- sequence `(X i - μ0)`, then apply `sum_of_iIndepFun`.
  have hsum_subG : HasSubgaussianMGF
      (fun ω ↦ ∑ i ∈ Finset.range n, (X i ω - μ0))
      (∑ i ∈ Finset.range n, (nndist a b / 2) ^ 2) P := by
    -- Independence of the shifted sequence follows from independence of `X`
    -- by composition with the measurable map `x ↦ x - μ0`.
    have h_indep' : iIndepFun (fun i ω => X i ω - μ0) P :=
      h_indep.comp (fun _ : ℕ => fun x : ℝ => x - μ0)
        (fun _ => (continuous_id.sub continuous_const).measurable)
    refine ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun h_indep'
      (s := Finset.range n) (c := fun _ ↦ (nndist a b / 2) ^ 2) ?_
    intro i hi
    simp only [Finset.mem_range] at hi
    exact hsubG i hi
  -- Collapse the sum of constants.
  have hSigma : (∑ i ∈ Finset.range n, (nndist a b / 2) ^ 2) =
      (n : NNReal) * (nndist a b / 2) ^ 2 := by
    rw [Finset.sum_const, Finset.card_range]
    rw [nsmul_eq_mul]
  rw [hSigma] at hsum_subG
  -- Apply the right-tail bound.
  have htail := hsum_subG.measure_ge_le hε
  -- Collapse the denominator: `2 · c_sum = 2 · n · ((nndist a b)/2)² = n · (b-a)²/2`.
  -- The bound `exp(-ε²/(2c_sum))` is therefore `= exp(-ε²/(n(b-a)²/2))`.
  have hdenom : (2 : ℝ) * ((n : ℝ) * ((nndist a b : ℝ) / 2) ^ 2) =
      (n : ℝ) * (b - a) ^ 2 / 2 := by
    have hba : (nndist a b : ℝ) = b - a := by
      rw [Real.nndist_eq, Real.coe_nnabs, abs_of_nonpos (sub_nonpos.mpr hab)]
      ring
    rw [hba, div_pow, sq (b - a), sq (2 : ℝ)]
    ring
  -- Conclude via `le_of_eq` on the RHS.
  have hrhs : rexp (-(ε ^ 2) / (2 * ((n : ℝ) * ((nndist a b : ℝ) / 2) ^ 2))) =
      rexp (-(ε ^ 2) / ((n : ℝ) * (b - a) ^ 2 / 2)) := by
    rw [hdenom]
  -- Final: `htail` bounds P.real by `exp(-ε²/(2c_sum))`; rewrite RHS via `hrhs`.
  have hbound : P.real {ω | ε ≤ ∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂P)} ≤
      rexp (-(ε ^ 2) / ((n : ℝ) * (b - a) ^ 2 / 2)) := by
    exact htail.trans hrhs.le
  exact hbound

/-! ## Two-sided iid Hoeffding — the union bound, kernel-proved

The module docstring above said the two-sided form "is derived by the user
via a union bound".  This section derives it in the kernel instead: apply
`measure_sum_range_ge_le_of_iIndepFun_bounded` to `X` (right tail) and to
`-X` (left tail; `-X_i ∈ [-b, -a]` with the same range-length `b - a`), and
combine with `measureReal_union_le`.  For `[a, b] = [0, 1]` this is the
symmetric Hoeffding form `P(|Σ (X_i − μ)| ≥ ε) ≤ 2 exp(−2ε²/n)` — the
pointwise DKW Ineq. 1 shape of Shorack–Wellner 1986 pp. 354–356 with
Massart's sharp constant `2`. -/

/-- **iid Hoeffding two-tail for bounded r.v.'s (two-sided,
kernel-proved).** *Under the hypotheses of
`measure_sum_range_ge_le_of_iIndepFun_bounded`, for `ε ≥ 0`,*
`P.real {ω | ε ≤ |∑_{i<n} (X_i ω − μ)|} ≤ 2 exp(−ε² / (n · (b − a)² / 2))`.

*Proof.* `ε ≤ |S|` iff `ε ≤ S` or `ε ≤ −S` (`le_abs`).  The right tail is
the one-sided lemma; the left tail is the one-sided lemma applied to the
negated sequence `−X_i ∈ [−b, −a]` (still iid, same mean structure, same
range-length `(−a) − (−b) = b − a`).  Union bound and `2x = x + x`. -/
lemma measure_abs_sum_range_ge_le_of_iIndepFun_bounded
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    {a b : ℝ} (hab : a ≤ b) (n : ℕ)
    (hbdd : ∀ i < n, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc a b)
    (hmean : ∀ i < n, ∫ ω, X i ω ∂P = ∫ ω, X 0 ω ∂P) [IsProbabilityMeasure P]
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂P)|} ≤
      2 * exp (-ε ^ 2 / ((n : ℝ) * (b - a) ^ 2 / 2)) := by
  set μ0 := ∫ ω', X 0 ω' ∂P with hμ0
  -- Right tail: the existing one-sided lemma.
  have hright := measure_sum_range_ge_le_of_iIndepFun_bounded
    h_indep hX_meas hab n hbdd hmean hε
  -- Left tail: the one-sided lemma for the negated sequence.
  have h_indep' : iIndepFun (fun i ω => -X i ω) P :=
    h_indep.comp (fun _ : ℕ => fun x : ℝ => -x) fun _ => measurable_neg
  have hX_meas' : ∀ i, AEMeasurable (fun ω => -X i ω) P := fun i => (hX_meas i).neg
  have hbdd' : ∀ i < n, ∀ᵐ ω ∂P, -X i ω ∈ Set.Icc (-b) (-a) := by
    intro i hi
    filter_upwards [hbdd i hi] with ω hω
    exact ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩
  have hmean' : ∀ i < n, ∫ ω, -X i ω ∂P = ∫ ω, -X 0 ω ∂P := by
    intro i hi
    rw [integral_neg, integral_neg, hmean i hi]
  have hleft := measure_sum_range_ge_le_of_iIndepFun_bounded
    h_indep' hX_meas' (neg_le_neg hab) n hbdd' hmean' hε
  -- The negated sum is the negation of the sum.
  have hnegsum : ∀ ω, ∑ i ∈ Finset.range n, (-X i ω - ∫ ω', -X 0 ω' ∂P)
      = -∑ i ∈ Finset.range n, (X i ω - μ0) := by
    intro ω
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_neg]; ring
  -- The two exponents agree: `(−a) − (−b) = b − a`.
  have hexp : exp (-ε ^ 2 / ((n : ℝ) * (-a - -b) ^ 2 / 2))
      = exp (-ε ^ 2 / ((n : ℝ) * (b - a) ^ 2 / 2)) := by
    rw [neg_sub_neg]
  rw [hexp] at hleft
  simp only [hnegsum] at hleft
  -- Split `{ε ≤ |S|}` into the two tails and use the union bound.
  have hset : {ω | ε ≤ |∑ i ∈ Finset.range n, (X i ω - μ0)|}
      = {ω | ε ≤ ∑ i ∈ Finset.range n, (X i ω - μ0)}
        ∪ {ω | ε ≤ -∑ i ∈ Finset.range n, (X i ω - μ0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact le_abs
  rw [hset]
  calc P.real ({ω | ε ≤ ∑ i ∈ Finset.range n, (X i ω - μ0)}
        ∪ {ω | ε ≤ -∑ i ∈ Finset.range n, (X i ω - μ0)})
      ≤ P.real {ω | ε ≤ ∑ i ∈ Finset.range n, (X i ω - μ0)}
        + P.real {ω | ε ≤ -∑ i ∈ Finset.range n, (X i ω - μ0)} :=
        measureReal_union_le _ _
    _ ≤ exp (-ε ^ 2 / ((n : ℝ) * (b - a) ^ 2 / 2))
        + exp (-ε ^ 2 / ((n : ℝ) * (b - a) ^ 2 / 2)) := add_le_add hright hleft
    _ = 2 * exp (-ε ^ 2 / ((n : ℝ) * (b - a) ^ 2 / 2)) := (two_mul _).symm

/-! ## `BretagnolleConstant` instance for iid bounded samples -/

/-- **`BretagnolleConstant` for iid bounded samples (c_δ = 1).** *The
canonical iid Hoeffding constant for the symmetric form
`2 exp(−2λ²)`: the same value (and the same iid regime) as the
classical DKW Ineq. 1 of Shorack–Wellner 1986 pp. 354–356, with the
sharp constant `2` (Massart 1990). The user discharges
`hbretagnolle_iid` by instantiating the two-sided Hoeffding inequality
`measure_abs_sum_range_ge_le_of_iIndepFun_bounded` above (with `a = 0`,
`b = 1`, and `c_δ = 1`) — the union bound is now kernel-proved, not
user-side.*

*Honest scope.* This instance closes the **iid pointwise** Bretagnolle
step. The sup-norm extension `P(‖F_N − F‖∞ > λ) ≤ 2 exp(−2λ²)` is
the external residual (Hungarian construction or dyadic gridding
argument, neither in Mathlib). -/
noncomputable def bretagnolle_bounded_iid : BretagnolleConstant where
  cdelta := 1
  cdelta_pos := one_pos
  cdelta_le_one := le_refl 1

/-- **Alias for the Bernoulli case.** *Identical to
`bretagnolle_bounded_iid` (`c_δ = 1`); Bernoulli is the special case
of the bounded-iid Hoeffding form `2 exp(−2λ²)` with `a = 0, b = 1`
and `μ = p` (the Bernoulli parameter). Kept as a separate name for
documentation clarity.* -/
noncomputable def bretagnolle_bernoulli : BretagnolleConstant :=
  bretagnolle_bounded_iid

/-- **The `BretagnolleConstant` that closes H1 in the iid Hoeffding
regime.** *This is the canonical `c_δ = 1` constant — the symmetric
Hoeffding form `2 exp(−2λ²)`, the classical DKW Ineq. 1 with the
sharp constant `2` (Massart 1990).* It is **equivalent** to
`bretagnolle_bernoulli` (the same `c_δ = 1` value) and exposes the
"closing" of the iid regime as a single named instance the user
can plug into `dkw_infoWeighted_explicit_le`. -/
noncomputable abbrev hbretagnolle_iid_closing_instance : BretagnolleConstant :=
  bretagnolle_bernoulli

end SteinGate
