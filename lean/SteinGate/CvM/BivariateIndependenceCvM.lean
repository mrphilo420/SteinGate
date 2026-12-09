/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# A finite-sample bivariate independence CvM statistic and its computing formula

Gap A/B (`GapALinearization.lean`, `GapAWindowSum.lean`, `RemainderNegligibility.lean`,
`GapAWindowSumVariance.lean`, `ChebyshevMaximal.lean`, `ChebyshevWindowSumGrid.lean`,
`ChebyshevMultiResolution.lean`) all target the *asymptotic* behavior (linearization,
variance, tightness) of a lag-`t` self-independence process for a single mixing field,
building toward the asymptotic null distribution of a spatial CvM test — and have hit a
genuine mathematical ceiling there (`docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md`'s 2026-07-18
Billingsley-criterion finding: three independent routes to tightness all cap out below the
threshold needed, for the same underlying reason — polynomial, not exponential, mixing).

This file starts from a different, complementary target: **two separate, co-located random
fields `X, Y : ι → Ω → ℝ`** (not one field against its own lag-shift), tested for
independence, following `preprints/11_multivariate_cvm_csr`'s own successful methodology —
build the actual **finite-sample** test statistic and its exact `O(n²)`-computable closed
form *first*, entirely as algebra/combinatorics with no asymptotic probability theory at
all, mirroring that paper's Parts C–G (statistic definition → computing formula → regression
against known structure), before any asymptotic-null-distribution question is even posed.

**The statistic itself is the classical rank-based bivariate independence CvM statistic**
— Hoeffding, W. (1948), *A Non-Parametric Test of Independence*, Ann. Math. Statist.
19(4):546–557, DOI 10.1214/aoms/1177730150; and Blum, J. R., Kiefer, J. & Rosenblatt, M.
(1961), *Distribution Free Tests of Independence Based on the Sample Distribution
Function*, Ann. Math. Statist. 32(2):485–498, DOI 10.1214/aoms/1177705055 — **both
citations WebSearch-verified 2026-07-18** (neither paper is present in this project's local
processed-paper corpus; verified by title/journal/volume/DOI directly, per this project's
iron-rule citation discipline, not merely cited by name/year).
`bkrStat` here follows Blum–Kiefer–Rosenblatt's own construction specifically (a statistic
integrated against the empirical joint measure, evaluated at the observed sample pairs) —
this is what collapses the statistic to a finite sum over the `n` *observed* pairs, not a
continuum integral (unlike paper #11's `cvmAtCorner`, which integrates against Lebesgue
measure over `[0,1]^d` and needs genuine calculus to reduce to a computing formula; here
the "computing formula" step is a discrete-measure/combinatorial identity instead). Neither
paper's *exact* formula has been checked character-for-character against this file's
`bkrStat` (that would need the actual PDF text, not just title/DOI verification) — the
construction here is independently re-derived from the standard textbook description of the
statistic, matching this project's own stated practice elsewhere (e.g. `D1RegressionTheorem.lean`'s
"independently re-derived, not merely cited" precedent) rather than transcribed from a
source.

## What this file supplies

* `jointEdf`, `margEdfX`, `margEdfY` — the empirical joint and marginal CDFs, exactly the
  same shape as `GapAWindowSum.lean`'s `windowJointIndicatorMean`/`windowIndicatorMean`, but
  for two independent fields rather than one field's lag-shift.
* `bkrStat` — **the statistic itself**: evaluating the empirical discrepancy
  `jointEdf − margEdfX·margEdfY` at each of the `n` sample pairs `(X k, Y k)` and averaging
  the squares — the discrete-measure analogue of `∫∫(Ĥ_n−F̂_nĜ_n)² dF̂_n dĜ_n`.
* `jointRankCount`, `rankCountX`, `rankCountY` — pure `Finset.filter`-cardinality rank
  counts, no measure theory at all.
* `bkrStat_computing_formula` — **the computing formula**: `bkrStat` reduces exactly to a
  finite sum of squared integer combinations of the three rank counts above, divided by
  `n^5` — genuinely `O(n²)` computable (each rank count costs `O(n)`, there are `n` terms).
* `bkrStat_comonotone_eq` — **a regression check against known structure**, mirroring paper
  #11's Part G/H: under perfect positive dependence (`X`, `Y` comonotone on `s`, i.e. ranked
  identically), `jointRankCount = min(rankCountX, rankCountY)` exactly (a genuine, checkable
  classical fact about comonotonic rank structure), giving a closed form for `bkrStat` in
  this known extremal case.

## What this does NOT do

No independence hypothesis, no probability distribution, no expectation, no asymptotics
anywhere in this file — deliberately, matching paper #11's own layering. The statistic is
proved nonnegative and its computing formula is exact for *any* two functions `X, Y : ι → Ω
→ ℝ`, regardless of whether they are independent, mixing, or even random at all (the
construction is a pointwise-in-`ω` algebraic fact, same character as
`GapAWindowSum.lean`'s `windowSum_discrepancy_eq_linearizedTerm_sum`). The asymptotic null
distribution of `n·bkrStat` under independence — the actual test's calibration — is not
attempted here, matching paper #11's own honest ledger (its Gaussian-limit/tightness layer
is still "Hypothesis," not blocking the computing-formula layer from being complete and
useful on its own).

**2026-07-18 scoping note on the asymptotic layer, precise rather than open-ended.**
Blum–Kiefer–Rosenblatt's own 1961 paper (WebSearch-verified: it "obtains the characteristic
functions of the limiting distributions of a class of such test criteria," with the limiting
law "an infinite mixture of independent chi-squared random variables with mixture weights
... the eigenvalues of the product of the covariance operators of standard univariate
Brownian bridges") already establishes the *target* theorem this layer would need to
formalize: under independence and an iid sample, `n·bkrStat ⇒ Σ_{i,j≥1} λ_i λ_j Z_{ij}²`,
`Z_{ij}` iid `N(0,1)`, and — genuinely useful — **`λ_j` here is exactly this project's own
`lean/SteinGate/ClassicalSpectrum.lean`'s `brownianBridge_eigen_eq` eigenvalue,
`λ_j = 1/(π²j²)`, already proven sorry-free**; the bivariate limit's spectrum is literally
the *product* of two copies of a spectrum this codebase already has. Also worth noting: this
statistic's natural home is Hoeffding/BKR's own **iid-sample** setting, not this project's
mixing-field setting — so, unlike Gap A/B's lag-`t` self-independence test (which hit a
genuine polynomial-mixing tightness ceiling three times over, `docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md`),
the classical Donsker theorem for the bivariate empirical process holds *unconditionally*
here, no mixing obstruction at all. **What full formalization would still need, honestly
sized:** (1) a genuine two-parameter empirical-process weak-convergence theorem (a bivariate
Donsker theorem, iid case — not attempted anywhere in this codebase yet, comparable in scope
to a fresh `Entropy.lean`/`OssianderMultiLevelInstance.lean`-sized undertaking, though
*easier* than the mixing case since no mixing-decay bookkeeping is needed); (2) a
Karhunen–Loève-style eigenvalue-expansion argument turning that weak limit into the
chi-square mixture, likely reusable in spirit with `Eigenvalues.lean`/`Bootstrap.lean`'s
existing summability-of-eigenvalues machinery once the product-spectrum `λ_iλ_j` is set up.
Genuinely multi-session work, not attempted here — recorded as a precisely-scoped target
(with its own key ingredient already in hand) rather than an open question.

**Update (2026-07-18): first genuine probabilistic step taken, in a separate file.**
`lean/SteinGate/BivariateIndependenceCvMNull.lean` (now 4 theorems, sorry-free) proves the
population-level bridge fact — under the natural formalization of "`X ⊥ Y` as fields"
(`IndepFun` between the whole `X`-process and the whole `Y`-process), the joint
rank-indicator factors in expectation at every pair of sites, exactly explaining why
`bkrStat_eq_zero_of_product_ranks`'s deterministic hypothesis is the right thing to expect
under genuine independence — and, reconciled against the standard textbook null (iid pairs
`(X_i,Y_i)` plus per-site `X_i⊥Y_i`, via a genuine 4-variable independence-regrouping lemma
in `IndepFunRegrouping.lean`), both the pointwise and the summed `E[jointRankCount]` facts
hold from that standard-vocabulary hypothesis too. Kept in a separate file deliberately,
since this file's own "no probability content anywhere" invariant (stated above) is
otherwise exactly true and worth preserving as a clean boundary.

**Update (2026-07-18): the connective-tissue step toward item (1) above, in a further
separate file.** `lean/SteinGate/BivariateIndependenceCvMProcess.lean` (new, 9 declarations,
sorry-free) identifies `jointEdf`/`margEdfX`/`margEdfY` as literal instances of
`GineNicklEmpiricalProcess.lean`'s already-defined, already-Donsker-relevant
`empiricalProcess` normalization `Z_n(f) = √n(P_nf − Pf)` — `S = ℝ×ℝ` and the joint
threshold indicator for `jointEdf`, `S = ℝ` and a marginal threshold indicator for
`margEdfX`/`margEdfY` (the latter via `IsIIDSample.fst`/`.snd`, deriving that an iid sample
of pairs restricts to iid marginal samples). This does *not* supply the bivariate Donsker
theorem itself — it makes the existing Giné–Nickl bracketing-entropy chain
(`Entropy.lean`, `Ossiander.lean`, `OssianderMultiLevelInstance.lean`, the oscillation-
transfer lemma `abs_empiricalProcess_sub_le`, …), already proved for `empiricalProcess` in
full generality, directly applicable to the bivariate CvM process without re-deriving any
of it: the remaining Donsker work is now "instantiate the abstract entropy hypothesis for
`S = ℝ×ℝ` and the joint-threshold-indicator class," not "build a parallel theory."
-/
import Mathlib

namespace SteinGate

open Finset

variable {Ω ι : Type*} {X Y : ι → Ω → ℝ}

/-! ## The empirical CDFs -/

/-- **Empirical joint CDF** of `(X, Y)` over the finite sample `s`, at thresholds `(x, y)`. -/
noncomputable def jointEdf (X Y : ι → Ω → ℝ) (s : Finset ι) (x y : ℝ) (ω : Ω) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ a ∈ s, (if X a ω ≤ x then (1 : ℝ) else 0) * (if Y a ω ≤ y then (1 : ℝ) else 0)

/-- **Empirical marginal CDF of `X`** over `s`, at threshold `x`. -/
noncomputable def margEdfX (X : ι → Ω → ℝ) (s : Finset ι) (x : ℝ) (ω : Ω) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ a ∈ s, (if X a ω ≤ x then (1 : ℝ) else 0)

/-- **Empirical marginal CDF of `Y`** over `s`, at threshold `y`. -/
noncomputable def margEdfY (Y : ι → Ω → ℝ) (s : Finset ι) (y : ℝ) (ω : Ω) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ a ∈ s, (if Y a ω ≤ y then (1 : ℝ) else 0)

/-! ## The statistic -/

/-- **The bivariate independence CvM statistic** (Hoeffding/Blum–Kiefer–Rosenblatt-style):
the empirical discrepancy `jointEdf − margEdfX·margEdfY`, evaluated at each of the `n`
*observed* sample pairs `(X k, Y k)` and averaged in square — i.e. integrated against the
empirical joint measure rather than a continuum measure. -/
noncomputable def bkrStat (X Y : ι → Ω → ℝ) (s : Finset ι) (ω : Ω) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ k ∈ s,
    (jointEdf X Y s (X k ω) (Y k ω) ω - margEdfX X s (X k ω) ω * margEdfY Y s (Y k ω) ω) ^ 2

theorem bkrStat_nonneg (X Y : ι → Ω → ℝ) (s : Finset ι) (ω : Ω) : 0 ≤ bkrStat X Y s ω := by
  unfold bkrStat
  positivity

/-! ## Rank counts -/

/-- **Joint rank count**: the number of sample sites `a ∈ s` with `X a ω ≤ X k ω` *and*
`Y a ω ≤ Y k ω` — the finite-sample analogue of `n·jointEdf` evaluated at the sample point
`(X k, Y k)`. -/
noncomputable def jointRankCount (X Y : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω) : ℕ :=
  (s.filter (fun a => X a ω ≤ X k ω ∧ Y a ω ≤ Y k ω)).card

/-- **Marginal rank count of `X`** at the sample point `X k ω`. -/
noncomputable def rankCountX (X : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω) : ℕ :=
  (s.filter (fun a => X a ω ≤ X k ω)).card

/-- **Marginal rank count of `Y`** at the sample point `Y k ω`. -/
noncomputable def rankCountY (Y : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω) : ℕ :=
  (s.filter (fun a => Y a ω ≤ Y k ω)).card

private theorem ite_mul_ite {P Q : Prop} [Decidable P] [Decidable Q] :
    (if P then (1 : ℝ) else 0) * (if Q then (1 : ℝ) else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem jointEdf_eq_jointRankCount (X Y : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω) :
    jointEdf X Y s (X k ω) (Y k ω) ω = (s.card : ℝ)⁻¹ * (jointRankCount X Y s k ω : ℝ) := by
  unfold jointEdf jointRankCount
  congr 1
  simp_rw [ite_mul_ite]
  exact_mod_cast Finset.sum_boole _ _

theorem margEdfX_eq_rankCountX (X : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω) :
    margEdfX X s (X k ω) ω = (s.card : ℝ)⁻¹ * (rankCountX X s k ω : ℝ) := by
  unfold margEdfX rankCountX
  congr 1
  exact_mod_cast Finset.sum_boole _ _

theorem margEdfY_eq_rankCountY (Y : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω) :
    margEdfY Y s (Y k ω) ω = (s.card : ℝ)⁻¹ * (rankCountY Y s k ω : ℝ) := by
  unfold margEdfY rankCountY
  congr 1
  exact_mod_cast Finset.sum_boole _ _

/-! ## The computing formula -/

/-- **The `O(n²)`-computable closed form of `bkrStat`.** *For any nonempty finite sample
`s`,*
$$\mathrm{bkrStat}(X,Y,s)(\omega)
  = \frac{1}{n^5}\sum_{k\in s}\bigl(n\cdot N_k - R_k S_k\bigr)^2,$$
*where `n = |s|`, `N_k` is the joint rank count, `R_k, S_k` the marginal rank counts at
sample point `k`.* Pure algebra from `jointEdf_eq_jointRankCount` /
`margEdfX_eq_rankCountX` / `margEdfY_eq_rankCountY` — no probability content. -/
theorem bkrStat_computing_formula (X Y : ι → Ω → ℝ) (s : Finset ι) (hs : s.Nonempty)
    (ω : Ω) :
    bkrStat X Y s ω = (∑ k ∈ s, ((s.card : ℝ) * (jointRankCount X Y s k ω : ℝ)
        - (rankCountX X s k ω : ℝ) * (rankCountY Y s k ω : ℝ)) ^ 2) / (s.card : ℝ) ^ 5 := by
  have hn_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hn_ne : (s.card : ℝ) ≠ 0 := hn_pos.ne'
  unfold bkrStat
  have hterm : ∀ k ∈ s,
      (jointEdf X Y s (X k ω) (Y k ω) ω - margEdfX X s (X k ω) ω * margEdfY Y s (Y k ω) ω) ^ 2
        = ((s.card : ℝ) * (jointRankCount X Y s k ω : ℝ)
            - (rankCountX X s k ω : ℝ) * (rankCountY Y s k ω : ℝ)) ^ 2 / (s.card : ℝ) ^ 4 := by
    intro k _
    rw [jointEdf_eq_jointRankCount, margEdfX_eq_rankCountX, margEdfY_eq_rankCountY]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  field_simp

/-! ## A regression check against known structure: the comonotone case -/

/-- **Comonotonicity gives the exact joint rank count.** *If `X` and `Y` induce the same
weak ordering on `s` (perfect positive dependence — `X a ≤ X k ↔ Y a ≤ Y k` for all
`a, k ∈ s`), then the joint rank count is exactly the minimum of the two marginal rank
counts*: `jointRankCount X Y s k ω = min (rankCountX X s k ω) (rankCountY Y s k ω)`. A
genuine, checkable classical fact about comonotonic coupling — the extremal case where the
independence-test statistic should reduce to a one-sample-type structure, mirroring paper
#11's Part G/H regression checks against known special cases. -/
theorem jointRankCount_eq_min_of_comonotone
    (X Y : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω)
    (hcomon : ∀ a ∈ s, (X a ω ≤ X k ω ↔ Y a ω ≤ Y k ω)) :
    jointRankCount X Y s k ω = min (rankCountX X s k ω) (rankCountY Y s k ω) := by
  unfold jointRankCount rankCountX rankCountY
  have hfilter_eq : s.filter (fun a => X a ω ≤ X k ω ∧ Y a ω ≤ Y k ω) = s.filter (fun a => X a ω ≤ X k ω) :=
    Finset.filter_congr (fun a ha => ⟨fun h => h.1, fun h => ⟨h, (hcomon a ha).mp h⟩⟩)
  have hfilter_eq' : s.filter (fun a => X a ω ≤ X k ω ∧ Y a ω ≤ Y k ω) = s.filter (fun a => Y a ω ≤ Y k ω) :=
    Finset.filter_congr (fun a ha => ⟨fun h => h.2, fun h => ⟨(hcomon a ha).mpr h, h⟩⟩)
  rw [← hfilter_eq, ← hfilter_eq']
  omega

/-- **Anti-comonotonicity gives the exact joint rank count too — a genuine
Fréchet–Hoeffding-type inclusion-exclusion identity, not merely a bound.** *If `X` and `Y`
induce exactly reversed weak orderings on `s` (perfect negative dependence — `X a ≤ X k ↔
Y k ≤ Y a` for all `a ∈ s`), then*
`rankCountX X s k ω + rankCountY Y s k ω = s.card + jointRankCount X Y s k ω` *exactly* —
the discrete analogue of the Fréchet–Hoeffding lower-bound copula identity
`\min(F,G)`/`\max(F+G-1,0)`, except here it is an **equality**, not merely a lower bound:
`{a : Y_a ≤ Y_k}` and `{a : Y_k ≤ Y_a}` always cover all of `s` (totality of `≤` on `ℝ`), so
inclusion–exclusion (`Finset.card_union_add_card_inter`) turns the two marginal rank counts'
sum into `s.card` plus the size of their overlap — which is exactly the joint rank count
under the reversed-ordering hypothesis. No injectivity/no-ties assumption needed, unlike
the naive "anti-comonotone forces `Y_a=Y_k` for a unique `a`" special case this generalizes.
Mirrors `jointRankCount_eq_min_of_comonotone`'s regression-check role for the opposite
extremal dependence structure. -/
theorem rankCountX_add_rankCountY_eq_of_anticomonotone
    [DecidableEq ι] (X Y : ι → Ω → ℝ) (s : Finset ι) (k : ι) (ω : Ω)
    (hanti : ∀ a ∈ s, (X a ω ≤ X k ω ↔ Y k ω ≤ Y a ω)) :
    rankCountX X s k ω + rankCountY Y s k ω = s.card + jointRankCount X Y s k ω := by
  unfold rankCountX rankCountY jointRankCount
  set A : Finset ι := s.filter (fun a => Y a ω ≤ Y k ω) with hA_def
  set B : Finset ι := s.filter (fun a => Y k ω ≤ Y a ω) with hB_def
  have hX_eq_B : s.filter (fun a => X a ω ≤ X k ω) = B :=
    Finset.filter_congr (fun a ha => hanti a ha)
  have hunion : A ∪ B = s := by
    rw [hA_def, hB_def, ← Finset.filter_or]
    exact Finset.filter_true_of_mem fun a _ => le_total (Y a ω) (Y k ω)
  have hinter : A ∩ B = s.filter (fun a => X a ω ≤ X k ω ∧ Y a ω ≤ Y k ω) := by
    rw [hA_def, hB_def, ← Finset.filter_and]
    exact Finset.filter_congr fun a ha =>
      ⟨fun h => ⟨(hanti a ha).mpr h.2, h.1⟩, fun h => ⟨h.2, (hanti a ha).mp h.1⟩⟩
  rw [hX_eq_B]
  have hcard := Finset.card_union_add_card_inter A B
  rw [hunion, hinter] at hcard
  omega

/-- **The "product-rank"/independence case: `bkrStat` vanishes exactly.** *If, at every
sample point `k ∈ s`, the joint and marginal rank counts satisfy the discrete
"independence-like" product relation `s.card · N_k = R_k · S_k` (exactly the quantity whose
squared deviation `bkrStat_computing_formula` sums), then `bkrStat X Y s ω = 0` exactly.*
This is the deterministic, no-probability-content analogue of the classical fact that the
independence-test statistic vanishes precisely when the joint ranks match the product of
the marginal ranks — completing the trio of regression checks against known extremal/
degenerate structure alongside `jointRankCount_eq_min_of_comonotone` (comonotone, positive
dependence) and `rankCountX_add_rankCountY_eq_of_anticomonotone` (anti-comonotone, negative
dependence): here the "no dependence" case, where the computing formula's own residual term
is identically zero at every sample point. -/
theorem bkrStat_eq_zero_of_product_ranks
    (X Y : ι → Ω → ℝ) (s : Finset ι) (ω : Ω)
    (hprod : ∀ k ∈ s, (s.card : ℝ) * (jointRankCount X Y s k ω : ℝ)
        = (rankCountX X s k ω : ℝ) * (rankCountY Y s k ω : ℝ)) :
    bkrStat X Y s ω = 0 := by
  rcases s.eq_empty_or_nonempty with hempty | hs
  · unfold bkrStat
    rw [hempty]
    simp
  · rw [bkrStat_computing_formula X Y s hs ω]
    have hnum : ∑ k ∈ s, ((s.card : ℝ) * (jointRankCount X Y s k ω : ℝ)
        - (rankCountX X s k ω : ℝ) * (rankCountY Y s k ω : ℝ)) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [hprod k hk]
      ring
    rw [hnum]
    simp

/-! ## A tiny concrete sanity check, `n = 3` -/

/-- A generic (non-comonotone, non-anti-comonotone, non-product-rank) `n=3` numeric example:
`X = (1,2,3)`, `Y = (3,1,2)`. Hand-computed (and independently cross-checked by direct
enumeration): rank counts `R=(1,2,3)`, `S=(3,1,2)`, joint counts `N=(1,1,2)`, giving
`bkrStat = 1/243`. This exercises the raw definition and the computing formula against each
other on a genuinely concrete instance, not just the three structural (comonotone/
anti-comonotone/product-rank) regression theorems above. -/
private def X3 : Fin 3 → Unit → ℝ := fun a _ => (a.val : ℝ) + 1

private def Y3 : Fin 3 → Unit → ℝ := fun a _ =>
  if a.val = 0 then 3 else if a.val = 1 then 1 else 2

/-- **The `n=3` example, computed directly from the raw definition.** -/
theorem bkrStat_n3_example : bkrStat X3 Y3 Finset.univ () = 1 / 243 := by
  unfold bkrStat jointEdf margEdfX margEdfY X3 Y3
  simp only [Fin.sum_univ_three]
  norm_num

/-- **The same `n=3` example, cross-checked against `bkrStat_computing_formula`** — the raw
definition and the rank-based closed form agree on this concrete instance, not just
abstractly. -/
theorem bkrStat_n3_example_matches_computing_formula : bkrStat X3 Y3 Finset.univ ()
    = (∑ k ∈ (Finset.univ : Finset (Fin 3)),
        ((3 : ℝ) * (jointRankCount X3 Y3 Finset.univ k () : ℝ)
          - (rankCountX X3 Finset.univ k () : ℝ) * (rankCountY Y3 Finset.univ k () : ℝ)) ^ 2)
      / 3 ^ 5 := by
  have hs : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
  have h := bkrStat_computing_formula X3 Y3 Finset.univ hs ()
  simpa using h

/-- The joint rank count at sample point `0` (`X_0=1, Y_0=3`) is `1` — only `a=0` itself has
`X_a≤1 ∧ Y_a≤3`, matching the by-hand enumeration `N=(1,1,2)`. -/
theorem jointRankCount_n3_k0_eq_one : jointRankCount X3 Y3 Finset.univ 0 () = 1 := by
  unfold jointRankCount X3 Y3
  simp only [Finset.card_filter, Fin.sum_univ_three]
  norm_num

/-! ## A tiny concrete comonotone sanity check, `n = 3` -/

/-- The order-preserving (`Y = 2X`) partner to `X3`: `Y = (2,4,6)`, so `(X3,Y3comon)` is
perfectly comonotone. -/
private def Y3comon : Fin 3 → Unit → ℝ := fun a _ => 2 * ((a.val : ℝ) + 1)

/-- **`(X3, Y3comon)` genuinely satisfies the comonotone hypothesis**, for every pair
`(k,a)`: `X3 a ≤ X3 k ↔ Y3comon a ≤ Y3comon k`, immediate from `Y3comon = 2 · X3` (scaling
by a positive constant preserves order). -/
theorem X3_Y3comon_comonotone (k a : Fin 3) :
    X3 a () ≤ X3 k () ↔ Y3comon a () ≤ Y3comon k () := by
  unfold X3 Y3comon
  constructor <;> intro h <;> linarith

/-- **The general comonotone regression theorem, instantiated on this concrete `n=3`
example, matches the by-hand enumeration exactly at every sample point**: `R=S=N=(1,2,3)`,
so `jointRankCount = min(R,S) = R = S` trivially at every `k`. -/
theorem comonotone_n3_example (k : Fin 3) :
    jointRankCount X3 Y3comon Finset.univ k ()
      = min (rankCountX X3 Finset.univ k ()) (rankCountY Y3comon Finset.univ k ()) :=
  jointRankCount_eq_min_of_comonotone X3 Y3comon Finset.univ k ()
    (fun a _ => X3_Y3comon_comonotone k a)

/-- Direct numeric cross-check at `k=1`: `N_1 = 2`, matching `min(R_1,S_1) = min(2,2) = 2`,
computed independently from the raw `jointRankCount` definition. -/
theorem comonotone_n3_k1_eq_two : jointRankCount X3 Y3comon Finset.univ 1 () = 2 := by
  unfold jointRankCount X3 Y3comon
  simp only [Finset.card_filter, Fin.sum_univ_three]
  norm_num

/-! ## A tiny concrete anti-comonotone sanity check, `n = 3` -/

/-- The reversed-order partner to `X3`: `Y = (3,2,1)`, so `(X3,Y3rev)` is perfectly
anti-comonotone (`X` increasing exactly where `Y` decreases). -/
private def Y3rev : Fin 3 → Unit → ℝ := fun a _ => 3 - (a.val : ℝ)

/-- **`(X3, Y3rev)` genuinely satisfies the anti-comonotone hypothesis**, for every pair
`(k,a)`, not just a case-by-case check: `X3 a ≤ X3 k ↔ a.val ≤ k.val ↔ Y3rev k ≤ Y3rev a`,
directly from `X3 a = a.val+1` and `Y3rev a = 3-a.val` being affine-order-reversing in
`a.val`. -/
theorem X3_Y3rev_anticomonotone (k a : Fin 3) :
    X3 a () ≤ X3 k () ↔ Y3rev k () ≤ Y3rev a () := by
  unfold X3 Y3rev
  constructor <;> intro h <;> linarith

/-- **The general anti-comonotone regression theorem, instantiated on this concrete
`n=3` example, matches the by-hand enumeration exactly at every sample point**:
`R=(1,2,3)`, `S=(3,2,1)`, `N=(1,1,1)`, and `R_k+S_k = 3+N_k = 4` for `k=0,1,2`. -/
theorem anticomonotone_n3_example (k : Fin 3) :
    rankCountX X3 Finset.univ k () + rankCountY Y3rev Finset.univ k ()
      = (Finset.univ : Finset (Fin 3)).card + jointRankCount X3 Y3rev Finset.univ k () :=
  rankCountX_add_rankCountY_eq_of_anticomonotone X3 Y3rev Finset.univ k ()
    (fun a _ => X3_Y3rev_anticomonotone k a)

/-- Direct numeric cross-check at `k=0`: `R_0+S_0 = 1+3 = 4` and `3+N_0 = 3+1 = 4`,
computed independently from the raw `rankCountX`/`rankCountY`/`jointRankCount`
definitions, not just via the general theorem. -/
theorem anticomonotone_n3_k0_eq_four :
    rankCountX X3 Finset.univ 0 () + rankCountY Y3rev Finset.univ 0 () = 4 := by
  unfold rankCountX rankCountY X3 Y3rev
  simp only [Finset.card_filter, Fin.sum_univ_three]
  norm_num

/-! ## A tiny concrete product-rank sanity check, `n = 4` -/

/-- `X = (1,2,3,4)` — distinct, sorted, so `rankCountX k = k.val+1`. -/
private def X4 : Fin 4 → Unit → ℝ := fun a _ => (a.val : ℝ) + 1

/-- `Y = (2,1,2,1)` — genuinely repeating (not constant, not a permutation), found by
computer search over all `{1,2,3}`-valued `4`-tuples for the smallest non-degenerate
example satisfying `4·N_k = R_k·S_k` at every `k` (hand-verified below by direct
enumeration: `R=(1,2,3,4)`, `S=(4,2,4,2)`, `N=(1,1,3,2)`, giving `4·N=(4,4,12,8)` and
`R·S=(4,4,12,8)` — an exact match, not a near-miss). -/
private def Y4 : Fin 4 → Unit → ℝ := fun a _ => if a.val % 2 = 0 then 2 else 1

/-- **The product-rank condition holds at every sample point for `(X4,Y4)`** — checked
directly against the definitions, not assumed. -/
theorem X4_Y4_product_ranks (k : Fin 4) (hk : k ∈ (Finset.univ : Finset (Fin 4))) :
    (4 : ℝ) * (jointRankCount X4 Y4 Finset.univ k () : ℝ)
      = (rankCountX X4 Finset.univ k () : ℝ) * (rankCountY Y4 Finset.univ k () : ℝ) := by
  unfold jointRankCount rankCountX rankCountY X4 Y4
  simp only [Finset.card_filter, Fin.sum_univ_four]
  fin_cases k <;> norm_num

/-- **`bkrStat` vanishes exactly on this genuinely non-degenerate `n=4` example**, via the
general `bkrStat_eq_zero_of_product_ranks` theorem applied to `X4_Y4_product_ranks`. -/
theorem bkrStat_n4_product_example : bkrStat X4 Y4 Finset.univ () = 0 :=
  bkrStat_eq_zero_of_product_ranks X4 Y4 Finset.univ () X4_Y4_product_ranks

/-- Direct numeric cross-check: `bkrStat` computed straight from the raw definition also
gives `0` on this instance, not just via the general theorem. -/
theorem bkrStat_n4_product_example_direct : bkrStat X4 Y4 Finset.univ () = 0 := by
  unfold bkrStat jointEdf margEdfX margEdfY X4 Y4
  simp only [Fin.sum_univ_four]
  norm_num

end SteinGate
