/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Toward the asymptotic null distribution: a genuine probabilistic bridge lemma

`BivariateIndependenceCvM.lean` is deliberately probability-free: `bkrStat` and its
computing formula hold for *any* two functions `X, Y : ι → Ω → ℝ`, independent or not, and
its own `bkrStat_eq_zero_of_product_ranks` regression check shows the statistic vanishes
under a purely *deterministic* combinatorial condition (`s.card·N_k = R_k·S_k` at every
sample point) — checked by concrete example (`bkrStat_n4_product_example`), but never
connected to what makes that condition true when `X` and `Y` are *actually* independent
random fields.

This file supplies that connection — the first genuine step of
`docs/`-style scoping's "asymptotic null distribution" layer (recorded as "genuinely
multi-session work" in `BivariateIndependenceCvM.lean`'s own docstring; this is *one*
building block of that layer, not the layer itself). **The key fact:** if the whole
`X`-process is independent of the whole `Y`-process (the natural formalization of "the two
fields are independent," stronger than pairwise per-site independence and exactly what a
real test of `X ⊥ Y` would assume as its null hypothesis), then for *any* two sites `a, k`,
the joint rank-indicator factors in expectation:
$$\mathbb E\bigl[\mathbf 1\{X_a\le X_k\}\cdot\mathbf 1\{Y_a\le Y_k\}\bigr]
  = \mathbb E\bigl[\mathbf 1\{X_a\le X_k\}\bigr]\cdot\mathbb E\bigl[\mathbf 1\{Y_a\le Y_k\}\bigr].$$
This is the population-level analogue of `bkrStat_eq_zero_of_product_ranks`'s deterministic
hypothesis — it explains *why* the product-rank condition is the right thing to expect "on
average" under genuine independence, not just an arbitrary combinatorial coincidence.

**Derivation.** Stating the null as `IndepFun (fun ω i => X i ω) (fun ω i => Y i ω) μ` (the
whole `X`-process, as a function `Ω → (ι → ℝ)`, independent of the whole `Y`-process) lets
`ProbabilityTheory.IndepFun.comp` (functions of independent random elements remain
independent) produce, for any fixed `a, k`, the *pair* independence
`(fun ω => (X a ω, X k ω)) ⟂ᵢ[μ] (fun ω => (Y a ω, Y k ω))` — composing with the
measurable evaluation-pair map `fun h => (h a, h k) : (ι → ℝ) → ℝ × ℝ` on each side. From
there, `ProbabilityTheory.IndepFun.integral_comp_mul_comp` (the standard `E[(f∘X)(g∘Y)] =
E[f∘X]·E[g∘Y]` factorization for independent `X, Y`) applies directly with
`f = g = fun p : ℝ × ℝ => if p.1 ≤ p.2 then (1:ℝ) else 0` — no manual Fubini/disintegration
needed, both pieces are already in mathlib.

**Summed over `a ∈ s`:** `integral_jointRankCount_eq` extends the pointwise (fixed `a, k`)
fact to `E[jointRankCount]` itself — casting `jointRankCount`'s `Finset.filter`-cardinality
to `ℝ` via `Finset.card_filter`, splitting the conjunction indicator into a product of two
indicators pointwise, then applying `integral_indicator_mul_indicator_eq_of_indep` termwise
under the sum (`integral_finsetSum`, using boundedness-by-`1` for termwise integrability).

## What this does NOT do

These are two genuine expectation-level facts, not the asymptotic distribution itself.
Genuinely still needed for that layer (unchanged from `BivariateIndependenceCvM.lean`'s own
scoping): a real two-parameter empirical-process weak-convergence theorem (a bivariate
Donsker theorem, iid case), and the Karhunen–Loève-style eigenvalue-expansion step
connecting that to the chi-square mixture `Σ_{i,j} λ_iλ_j Z_{ij}²` (`λ_j = 1/(π²j²)`
already available via `ClassicalSpectrum.lean`'s `brownianBridge_eigen_eq`). Not attempted
here.

**Correction (2026-07-18): this codebase already has substantial reusable IID/empirical-process
infrastructure for the eventual Donsker step — but reconciling *this file's* hypothesis with
that infrastructure's own standard vocabulary hit a genuine subtlety, recorded here rather
than papered over.** `GineNicklIIDSample.lean`'s `IsIIDSample`, `GineNicklEmpiricalProcess.lean`'s
`empiricalProcess` (`√n·(F̂_n−F)`, structurally the same object as `margEdfX`/`jointEdf`), and
`GineNicklEmpiricalProcessSubGaussian.lean`'s `hasSubgaussianMGF_empiricalProcess` (an
`n`-independent sub-Gaussian bound for bounded iid sums, via Hoeffding's lemma — genuinely
achievable here, unlike Gap A/B's mixing-field case, precisely because iid sampling has no
block-combination obstruction) are all directly relevant future ingredients. **Checked
whether this file's hypothesis (`IndepFun` between the whole `X`-process and whole
`Y`-process) could instead be *derived* from the more standard, `IsIIDSample`-idiomatic
model — "`(X_i,Y_i)` iid pairs across sites" (`IsIIDSample μ n (fun i ω=>(X i ω,Y i ω)) ν`)
plus "`X_i⊥Y_i` within each site" (the actual null) — since that's the textbook way this
test's null hypothesis would normally be stated. It is *not* a free derivation.**

The naive combination "`X` iid (its own coordinates mutually independent), `Y` iid
(likewise), plus `∀i, X_i⊥Y_i`" is **insufficient** — checked via a direct counterexample:
let `X_1, X_2, Z` be iid fair coins, set `Y_1 := Z`, `Y_2 := X_1`. Then `X_1⊥X_2` ✓,
`Y_1⊥Y_2` ✓ (since `Z⊥X_1`), `X_1⊥Y_1=Z` ✓, `X_2⊥Y_2=X_1` ✓ (given `X_1⊥X_2`) — every stated
hypothesis holds, yet `Y_2 = X_1` exactly, so `X_1` and `Y_2` are *perfectly* dependent,
breaking the cross-site factorization this file's theorems need. The mathematically correct
fix is stronger: `IsIIDSample` applied to the *paired* process `(X_i,Y_i)` directly (giving
`iIndepFun (fun i ω=>(X i ω,Y i ω)) μ` — the pairs, not the marginals separately, are
mutually independent across sites) plus the per-site null `∀i, IndepFun (X i) (Y i) μ`. But
even *that* correct combination does not immediately give this file's `(X_a,X_k)⟂(Y_a,Y_k)`
fact via a simple application of `IndepFun.integral_comp_mul_comp` (the separable
`f(X\text{-part})·g(Y\text{-part})` trick this file's proof relies on) — deriving it needs a
genuine **regrouping lemma**: *n* mutually independent pairs, each internally independent,
imply the full `2n`-family of individual scalars (`X_1,Y_1,\dots,X_n,Y_n`) is mutually
independent (true and standard on paper — the pairs' product measures reassociate/reorder
into a product over the `X`-half and `Y`-half — but genuinely new Lean infrastructure;
searched mathlib's `Probability/Independence/*` for an existing combinator and found none).

**Update (2026-07-18): the regrouping lemma is built — the gap is closed, without needing
the general `n`-ary case.** Rescoped down to exactly what this file's downstream use
actually needs: not the full `2n`-family regrouping, but a self-contained *4-variable* fact
(two independent pairs, each internally independent, recombine on the diagonal) — proved in
`lean/SteinGate/IndepFunRegrouping.lean`'s `indepFun_prodMk_prodMk_of_indepFun_prodMk`, via a
π-system argument (rectangles generate the product Borel σ-algebra, `IndepSets.indep'`
reduces the check to rectangles, and on rectangles the factorization is direct algebra
combining the pair-independence and within-pair nulls). `integral_indicator_mul_indicator_eq_of_iidPairs`
below applies it to re-derive this file's core pointwise fact from the standard
`IsIIDSample`-on-pairs model (`(X_i,Y_i)` iid across sites, `X_i ⊥ Y_i` within each site) —
the textbook null hypothesis this test would actually assume — rather than the stronger
whole-process hypothesis used above. Both hypothesis styles now coexist: the whole-process
one for the already-summed `integral_jointRankCount_eq`, and the iid-pairs one as the
standard-vocabulary entry point for future work.

**Update (2026-07-18): the summed form is also closed under the iid-pairs model.**
`integral_jointRankCount_eq_of_iidPairs` mirrors `integral_jointRankCount_eq` exactly but
from the textbook `IsIIDSample`-on-pairs hypothesis: the `a = k` diagonal term (excluded
from `integral_indicator_mul_indicator_eq_of_iidPairs`'s `a ≠ k` side condition, since the
regrouping lemma genuinely needs two *distinct* sites) is handled by direct computation —
both indicators are identically `1` at `a = k`, so the term and the marginal product `1 * 1`
agree trivially. Both `E[jointRankCount]` routes (whole-process and iid-pairs) now reach the
same population-level formula.
-/
import Mathlib
import SteinGate.CvM.BivariateIndependenceCvM
import SteinGate.GineNickl.GineNicklIIDSample
import SteinGate.CvM.IndepFunRegrouping

namespace SteinGate

open MeasureTheory ProbabilityTheory Finset

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **The population-level factorization bridge.** *If the whole `X`-process is
independent of the whole `Y`-process (`X ⊥ Y` as fields), then for any two sites `a, k`,
the joint rank-indicator factors in expectation:*
$$\mathbb E[\mathbf 1\{X_a\le X_k\}\cdot\mathbf 1\{Y_a\le Y_k\}]
  = \mathbb E[\mathbf 1\{X_a\le X_k\}]\cdot\mathbb E[\mathbf 1\{Y_a\le Y_k\}].$$
The population-level explanation for why `bkrStat_eq_zero_of_product_ranks`'s deterministic
condition is the right thing to expect under genuine independence. -/
theorem integral_indicator_mul_indicator_eq_of_indep
    (X Y : ι → Ω → ℝ) (hXmeas : Measurable (fun ω i => X i ω))
    (hYmeas : Measurable (fun ω i => Y i ω))
    (hXY : IndepFun (fun ω i => X i ω) (fun ω i => Y i ω) μ) (a k : ι) :
    ∫ ω, (if X a ω ≤ X k ω then (1 : ℝ) else 0) * (if Y a ω ≤ Y k ω then (1 : ℝ) else 0) ∂μ
      = (∫ ω, if X a ω ≤ X k ω then (1 : ℝ) else 0 ∂μ)
          * (∫ ω, if Y a ω ≤ Y k ω then (1 : ℝ) else 0 ∂μ) := by
  have hφ_meas : Measurable (fun h : ι → ℝ => (h a, h k)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply k)
  have hpair : (fun ω => (X a ω, X k ω)) ⟂ᵢ[μ] (fun ω => (Y a ω, Y k ω)) :=
    hXY.comp hφ_meas hφ_meas
  have hf_meas : Measurable (fun p : ℝ × ℝ => if p.1 ≤ p.2 then (1 : ℝ) else 0) :=
    Measurable.ite measurableSet_le' measurable_const measurable_const
  exact hpair.integral_comp_mul_comp
    (hφ_meas.comp hXmeas).aemeasurable (hφ_meas.comp hYmeas).aemeasurable
    hf_meas.aestronglyMeasurable hf_meas.aestronglyMeasurable

/-- Shared body of both summed `E[jointRankCount]` routes: expand `jointRankCount` to the
sum of joint-indicator products pointwise (`Finset.card_filter`), check termwise
integrability (bounded by `1`), interchange sum and integral (`integral_finsetSum`), then
assemble the per-term factorizations. The caller supplies only the per-site measurability
and the per-term factorization — `integral_jointRankCount_eq` (whole-process hypothesis)
and `integral_jointRankCount_eq_of_iidPairs` (iid-pairs model, handling the `a = k`
diagonal at the call site). -/
private theorem integral_jointRankCount_eq_aux [IsFiniteMeasure μ] (X Y : ι → Ω → ℝ)
    (hXmeas : ∀ a, Measurable (X a)) (hYmeas : ∀ a, Measurable (Y a))
    (s : Finset ι) (k : ι)
    (hterm : ∀ a ∈ s,
      ∫ ω, (if X a ω ≤ X k ω then (1 : ℝ) else 0) * (if Y a ω ≤ Y k ω then (1 : ℝ) else 0) ∂μ
        = (∫ ω, if X a ω ≤ X k ω then (1 : ℝ) else 0 ∂μ)
            * (∫ ω, if Y a ω ≤ Y k ω then (1 : ℝ) else 0 ∂μ)) :
    ∫ ω, (jointRankCount X Y s k ω : ℝ) ∂μ
      = ∑ a ∈ s, (∫ ω, if X a ω ≤ X k ω then (1 : ℝ) else 0 ∂μ)
          * (∫ ω, if Y a ω ≤ Y k ω then (1 : ℝ) else 0 ∂μ) := by
  have hpt : ∀ ω, (jointRankCount X Y s k ω : ℝ)
      = ∑ a ∈ s, (if X a ω ≤ X k ω then (1 : ℝ) else 0)
          * (if Y a ω ≤ Y k ω then (1 : ℝ) else 0) := by
    intro ω
    unfold jointRankCount
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro a _
    by_cases hP : X a ω ≤ X k ω <;> by_cases hQ : Y a ω ≤ Y k ω <;> simp [hP, hQ]
  simp_rw [hpt]
  have hint : ∀ a ∈ s, Integrable
      (fun ω => (if X a ω ≤ X k ω then (1 : ℝ) else 0)
          * (if Y a ω ≤ Y k ω then (1 : ℝ) else 0)) μ := by
    intro a _
    apply Integrable.mono' (integrable_const (1 : ℝ))
    · exact ((Measurable.ite (measurableSet_le (hXmeas a) (hXmeas k))
        measurable_const measurable_const).mul
        (Measurable.ite (measurableSet_le (hYmeas a) (hYmeas k))
          measurable_const measurable_const)).aestronglyMeasurable
    · filter_upwards with ω
      rw [Real.norm_eq_abs]
      by_cases hP : X a ω ≤ X k ω <;> by_cases hQ : Y a ω ≤ Y k ω <;> simp [hP, hQ]
  rw [integral_finsetSum s hint]
  exact Finset.sum_congr rfl hterm

/-- **Summed over `a ∈ s`: `E[jointRankCount]` factors into a sum of products of marginal
probabilities.** *Under the same independence hypothesis, for any finite sample `s` and
site `k`,*
$$\mathbb E[N_k] = \sum_{a\in s} \mathbb E[\mathbf 1\{X_a\le X_k\}]\cdot
  \mathbb E[\mathbf 1\{Y_a\le Y_k\}],$$
*i.e. the expected joint rank count is exactly the sum, over the sample, of the products of
the two marginal "rank probabilities" — the direct population-level analogue of
`jointRankCount`'s own definition as a sum of joint-indicator terms
(`s.filter (fun a => X a ω ≤ X k ω ∧ Y a ω ≤ Y k ω)`), termwise factored via
`integral_indicator_mul_indicator_eq_of_indep`.* -/
theorem integral_jointRankCount_eq
    (X Y : ι → Ω → ℝ) (hXmeas : Measurable (fun ω i => X i ω))
    (hYmeas : Measurable (fun ω i => Y i ω))
    (hXY : IndepFun (fun ω i => X i ω) (fun ω i => Y i ω) μ) [IsProbabilityMeasure μ]
    (s : Finset ι) (k : ι) :
    ∫ ω, (jointRankCount X Y s k ω : ℝ) ∂μ
      = ∑ a ∈ s, (∫ ω, if X a ω ≤ X k ω then (1 : ℝ) else 0 ∂μ)
          * (∫ ω, if Y a ω ≤ Y k ω then (1 : ℝ) else 0 ∂μ) :=
  integral_jointRankCount_eq_aux X Y
    (fun a => (measurable_pi_apply a).comp hXmeas)
    (fun a => (measurable_pi_apply a).comp hYmeas) s k
    (fun a _ => integral_indicator_mul_indicator_eq_of_indep X Y hXmeas hYmeas hXY a k)

/-! ## Closing the loop: the standard `IsIIDSample`-on-pairs model, reconciled -/

/-- **The pointwise factorization fact, now from the standard iid-pairs model.**
`IndepFunRegrouping.lean`'s `indepFun_prodMk_prodMk_of_indepFun_prodMk` closes exactly the
gap flagged above: given `(X_i,Y_i)` genuinely iid across sites (`IsIIDSample`, the standard
textbook model — *not* this file's stronger whole-process hypothesis) and the actual null
`X_i ⊥ Y_i` at every site, the pointwise factorization fact holds for any two *distinct*
sites `a ≠ k`, exactly as it did under the stronger hypothesis. -/
theorem integral_indicator_mul_indicator_eq_of_iidPairs
    [IsProbabilityMeasure μ] {n : ℕ} (X Y : Fin n → Ω → ℝ) (ν : Measure (ℝ × ℝ))
    (hpairs : IsIIDSample μ n (fun i ω => (X i ω, Y i ω)) ν)
    (hsite : ∀ i, IndepFun (X i) (Y i) μ) {a k : Fin n} (hak : a ≠ k) :
    ∫ ω, (if X a ω ≤ X k ω then (1 : ℝ) else 0) * (if Y a ω ≤ Y k ω then (1 : ℝ) else 0) ∂μ
      = (∫ ω, if X a ω ≤ X k ω then (1 : ℝ) else 0 ∂μ)
          * (∫ ω, if Y a ω ≤ Y k ω then (1 : ℝ) else 0 ∂μ) := by
  have hXa_meas : Measurable (X a) := (measurable_fst.comp (hpairs.measurable a))
  have hYa_meas : Measurable (Y a) := (measurable_snd.comp (hpairs.measurable a))
  have hXk_meas : Measurable (X k) := (measurable_fst.comp (hpairs.measurable k))
  have hYk_meas : Measurable (Y k) := (measurable_snd.comp (hpairs.measurable k))
  have hcross : (fun ω => (X a ω, X k ω)) ⟂ᵢ[μ] (fun ω => (Y a ω, Y k ω)) :=
    indepFun_prodMk_prodMk_of_indepFun_prodMk hXa_meas hYa_meas hXk_meas hYk_meas
      (hpairs.indep.indepFun hak) (hsite a) (hsite k)
  have hf_meas : Measurable (fun p : ℝ × ℝ => if p.1 ≤ p.2 then (1 : ℝ) else 0) :=
    Measurable.ite measurableSet_le' measurable_const measurable_const
  exact hcross.integral_comp_mul_comp
    (measurable_fst.comp (hpairs.measurable a) |>.prodMk
      (measurable_fst.comp (hpairs.measurable k))).aemeasurable
    (measurable_snd.comp (hpairs.measurable a) |>.prodMk
      (measurable_snd.comp (hpairs.measurable k))).aemeasurable
    hf_meas.aestronglyMeasurable hf_meas.aestronglyMeasurable

/-- **Summed over `a ∈ s`, from the standard iid-pairs model.** The `Fin n` analogue of
`integral_jointRankCount_eq`, but from the textbook null (`(X_i,Y_i)` iid across sites,
`X_i ⊥ Y_i` within each site) rather than the stronger whole-process hypothesis. The `a = k`
diagonal term is handled separately from `integral_indicator_mul_indicator_eq_of_iidPairs`
(which needs `a ≠ k`): at `a = k` both indicators are identically `1` (`X_k ≤ X_k` and
`Y_k ≤ Y_k` always hold), so the term contributes exactly `1`, matching the product of
marginals `1 * 1` since each marginal integral `∫ if X k ω ≤ X k ω then 1 else 0 ∂μ` is
itself `1` by the same pointwise fact. -/
theorem integral_jointRankCount_eq_of_iidPairs
    [IsProbabilityMeasure μ] {n : ℕ} (X Y : Fin n → Ω → ℝ) (ν : Measure (ℝ × ℝ))
    (hpairs : IsIIDSample μ n (fun i ω => (X i ω, Y i ω)) ν)
    (hsite : ∀ i, IndepFun (X i) (Y i) μ) (s : Finset (Fin n)) (k : Fin n) :
    ∫ ω, (jointRankCount X Y s k ω : ℝ) ∂μ
      = ∑ a ∈ s, (∫ ω, if X a ω ≤ X k ω then (1 : ℝ) else 0 ∂μ)
          * (∫ ω, if Y a ω ≤ Y k ω then (1 : ℝ) else 0 ∂μ) :=
  integral_jointRankCount_eq_aux X Y
    (fun a => measurable_fst.comp (hpairs.measurable a))
    (fun a => measurable_snd.comp (hpairs.measurable a)) s k
    (fun a _ => by
      by_cases hak : a = k
      · subst hak
        simp
      · exact integral_indicator_mul_indicator_eq_of_iidPairs X Y ν hpairs hsite hak)

end SteinGate
