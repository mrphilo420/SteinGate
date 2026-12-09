/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Föllmer (1982)'s method of estimates, for a genuinely infinite (not necessarily countable) site
index set `ι`

**Main result.** `FoellmerEstimate.lean` derived Föllmer's Lemma 2.3 / Theorem 2.4 ("method of
estimates") as honest theorems only for a **finite** index set `ι` (`[Fintype ι]`), by exploiting
an explicit finite density `p` whose single-site conditionals are automatically consistent
(Bayes' rule). That file's own honest-scope note (and `lean/SteinGate/TrivialContraction.lean`'s
"reality check" on `FoellmerCovarianceHypothesis`) assumed extending beyond the finite case would
need genuinely new *infinite-dimensional* measure theory — a measurable function of an
uncountable product a.e. depending on only countably many coordinates, plus a martingale-difference
decomposition over that countable set.

**That assumption was too strong.** Rereading Föllmer's own paper (`references/processed
/unknown_2003_FUNCTIONAL.pdf` — the OCR mangled the umlaut in "Föllmer", which is why earlier
searches for the filename missed it) shows his own generality is a *countable* set of sites `I`,
and — more importantly — **Lemma 2.3's own proof only ever inducts over finite subsets `J ⊂ I`**,
never over all of `I` at once. Nothing in the argument needs `ι` itself to be finite, countable,
or even a `Fintype`; what it needs is exactly conditions (1.1)–(1.3) (Föllmer's own *definition* of
"Gibbs measure with conditional probabilities", which even *he* does not derive — they are the
hypothesis, not a theorem, in the general/infinite case) plus Dobrushin's summability condition
(1.4). This file formalizes Lemma 2.3 (the single-site inductive step + finite-`J` induction) for
an **arbitrary** index type `ι`, given (1.1)/(1.3) as data (matching Föllmer's own definitional
treatment) — closing the gap between the finite-`Fintype ι` case already proved and the fully
abstract `FoellmerCovarianceHypothesis`.

## What this file actually proves (corrected 2026-07-14 — see below)

* **`osc`** — the per-site oscillation of a function `Config ι S → ℝ`, defined via an `ℝ≥0∞`
  supremum over *all* pairs of configurations (no `Fintype` needed on the domain), finite whenever
  `f` is bounded, and provably `0` at any site outside `f`'s (finite) dependency set.
* **`IsEstimateAbs`** — Föllmer's estimate relation (eq 2.1), phrased relative to whatever finite
  Finset witnesses a test function's locality (since the oscillation vanishes outside it, the
  choice of witnessing Finset doesn't matter) — but only as a *generic* two-functional relation
  `IsEstimateAbs E1 E2 a` for arbitrary `E1, E2 : (Config ι S → ℝ) → ℝ`, not yet specialized to a
  genuine pair of densities/kernels the way `FoellmerEstimate.lean`'s finite-`ι` `IsEstimate p q a`
  is.
* **`resample`/`oscR_resample_le`** — a *single-kernel* resampling operator and its oscillation
  bound (the building block Lemma 2.3's induction needs), for one kernel `κ` and an abstract
  sensitivity bound `C : ι → ι → ℝ` supplied as data.

**2026-07-14 correction: `isEstimate_step` and `isEstimate_lemma_2_3` did NOT exist in this file**
at that date, despite being named above in an earlier version of this docstring as if already
proved — a documentation/content mismatch caught and corrected that session. The 2026-07-14 audit
scoped the missing pieces as: (1) a genuinely **two-kernel** `IsEstimate`; (2) the single-site
step re-derived for the two-kernel, abstract-`ι` setting; (3) the `updateOn`/`targetVec` clipping
machinery + the finite-`Finset` induction, then Lemma 2.3 itself.

**2026-07-15 update: items (1)-(3) are now kernel-proved in this file** (the
"## The two-kernel estimate machinery" section below):

1. **`FoellmerKernelPair`** — the two-kernel DLR data (Föllmer's conditions (1.1)-(1.3), taken
   as *data* exactly as Föllmer's own general case takes them): two single-site conditional
   kernels `κ₁, κ₂` (nonneg, sum-one, `κ₁` off-site-independent) and two expectation functionals
   `E1, E2` with the tower/consistency property against their respective kernels, plus the
   sup-norm 1-Lipschitz ("expectation contraction") property for `E2`.
2. **`IsEstimateE`** — the two-functional estimate relation (Föllmer eq 2.1), with
   `ℝ≥0∞`-valued coefficient vectors and an unconditional `tsum`: quantified over *bounded*
   (not just local) test functions, which is forced — `resample κ₁ k · f` is generally
   **not** local even for local `f` (infinite-range kernels), so the induction must pass
   through non-local intermediates. `isEstimateE_step` is the single-site step
   (`abs_resample_sub_resample_le` supplies the cross-kernel `b`-term via the sharp
   reference-point bound, imported from `FoellmerEstimate.lean`).
3. **`updateOnE`/`targetVecE`/`isEstimateE_updateOn`/`isEstimateE_lemma_2_3`** — the
   `min`-clipped finite-`Finset` induction and Lemma 2.3's conclusion. Since `ι` has no
   `Finset.univ`, the final statement is for **local** test functions (`IsEstimateELocal`,
   exactly Föllmer's own test class `C(E)`): running the induction at `f`'s own locality
   witness `J` makes the clipped coefficients `min(a, aC+b)` on `J` suffice, because the
   oscillation weights vanish off `J`. In `ℝ≥0∞` the target vector `(aC)_k + b_k = Σ'_j a_j
   C_{jk} + b_k` always exists — Dobrushin's summability condition (1.4) is *not* needed at
   the Lemma-2.3 stage, only at Theorem 2.4's `n → ∞` limit.

## What is deliberately NOT attempted here

Theorem 2.4's `n → ∞` limit (needing `D = Σₙ Cⁿ` and Dobrushin's summability condition (1.4))
and the covariance-estimate corollary (Theorem 1.5 / eq 0.3) — the two pieces that would actually
let `FoellmerCovarianceHypothesis` be discharged — remain further, separate increments: the
`n → ∞` machinery would reuse `DobrushinDecay.lean`'s existing `Cpow`/`Dsum` `ℝ≥0∞`-tsum
machinery, now applied to a `C : ι → ι → ℝ` matrix given as data rather than derived from an
explicit finite density. Note also the honest structural point recorded with
`isEstimateE_lemma_2_3`: iterating Lemma 2.3 (as Theorem 2.4 requires) needs the *full*
(bounded-test-function) estimate form as input, while Lemma 2.3's output here is the local form —
the iteration will have to run the clipped `updateOnE` induction (whose output IS full-form)
inside a fixed locality witness rather than composing `isEstimateE_lemma_2_3` with itself. See
`OPEN_OBLIGATIONS.md`'s dated log entries for the running account.

**Reference.** H. Föllmer (1982), "A covariance estimate for Gibbs measures," *J. Funct. Anal.*
**46**, 387–395, §§0–2 (the actual paper text, OCR'd in
`references/processed/unknown_2003_FUNCTIONAL.pdf`, corpus.md lines ~580552–580930).
-/
import Mathlib
import SteinGate.Coupling.FoellmerEstimate

namespace SteinGate

open scoped BigOperators ENNReal

variable {ι : Type*} [DecidableEq ι]
variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- A configuration assigning a state in `S` to every site in `ι`. No finiteness assumption on
`ι` — this is the genuinely infinite-dimensional configuration space Föllmer's own paper works
with (`E = S^I`, `I` a countable set of sites in his §0; here `ι` need not even be countable). -/
abbrev Config (ι S : Type*) := ι → S

/-- **A function is `J`-local** if it depends on the configuration only through its restriction to
the finite set `J` — Föllmer's class `C(E)` of functions "depending only on finitely many
coordinates" (§1, before eq (1.1)). -/
def IsLocalOn (J : Finset ι) (f : Config ι S → ℝ) : Prop :=
  ∀ x y : Config ι S, (∀ j ∈ J, x j = y j) → f x = f y

/-- **`f` is local**: `J`-local for some finite `J`. -/
def IsLocal (f : Config ι S → ℝ) : Prop := ∃ J : Finset ι, IsLocalOn J f

/-- **`f` is bounded** by `M`. Föllmer's class `C(E)` is bounded measurable functions (uniform
limits of finitely-supported bounded functions); we only ever need boundedness of the finitely
supported functions actually tested, so this is exactly the hypothesis used downstream. -/
def IsBoundedBy (M : ℝ) (f : Config ι S → ℝ) : Prop := ∀ x, |f x| ≤ M

/-! ## Oscillation at a site, for a genuinely infinite configuration space

Since `Config ι S` need not be a `Fintype` when `ι` is infinite, the site-oscillation is defined
via an `ℝ≥0∞` supremum (always exists, no boundedness assumption needed for the definition itself)
rather than `Finset.sup'`. It agrees with `FoellmerEstimate.lean`'s `finOsc` in the finite case up
to the `ENNReal`/`ℝ` bookkeeping. -/

/-- **Per-site oscillation `δᵢ(f)`** (Föllmer's `δᵢ`, eq before (1.1)), `ℝ≥0∞`-valued so the
supremum always exists. -/
noncomputable def osc (i : ι) (f : Config ι S → ℝ) : ℝ≥0∞ :=
  ⨆ q : S × S × Config ι S,
    ENNReal.ofReal |f (Function.update q.2.2 i q.1) - f (Function.update q.2.2 i q.2.1)|

/-- **`osc` bounds the difference for any agreeing-off-`i` pair.** -/
theorem ofReal_abs_sub_le_osc (i : ι) (f : Config ι S → ℝ) (x y : Config ι S)
    (hxy : ∀ j, j ≠ i → x j = y j) : ENNReal.ofReal |f x - f y| ≤ osc i f := by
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
  calc ENNReal.ofReal |f x - f y|
      = ENNReal.ofReal |f (Function.update y i (x i)) - f (Function.update y i (y i))| := by
        rw [← hx, ← hy]
    _ ≤ osc i f := le_iSup
        (fun q : S × S × Config ι S =>
          ENNReal.ofReal |f (Function.update q.2.2 i q.1) - f (Function.update q.2.2 i q.2.1)|)
        (x i, y i, y)

/-- **`osc` is finite for bounded `f`.** -/
theorem osc_ne_top (i : ι) (f : Config ι S → ℝ) (M : ℝ) (hM : IsBoundedBy M f) :
    osc i f ≠ ⊤ := by
  have hbdd : ∀ q : S × S × Config ι S,
      ENNReal.ofReal |f (Function.update q.2.2 i q.1) - f (Function.update q.2.2 i q.2.1)|
        ≤ ENNReal.ofReal (2 * M) := by
    intro q
    apply ENNReal.ofReal_le_ofReal
    have h1 := abs_le.mp (hM (Function.update q.2.2 i q.1))
    have h2 := abs_le.mp (hM (Function.update q.2.2 i q.2.1))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have : osc i f ≤ ENNReal.ofReal (2 * M) := iSup_le hbdd
  exact (this.trans_lt ENNReal.ofReal_lt_top).ne

/-- **`osc` vanishes off the dependency set.** If `f` is `J`-local and `i ∉ J`, then `δᵢ(f) = 0`:
any resampling at `i` leaves `f` unchanged, since it doesn't touch any coordinate in `J`. -/
theorem osc_eq_zero_of_not_mem (J : Finset ι) (f : Config ι S → ℝ) (hf : IsLocalOn J f)
    (i : ι) (hi : i ∉ J) : osc i f = 0 := by
  have hzero : ∀ q : S × S × Config ι S,
      ENNReal.ofReal |f (Function.update q.2.2 i q.1) - f (Function.update q.2.2 i q.2.1)| = 0 := by
    intro q
    have heq : f (Function.update q.2.2 i q.1) = f (Function.update q.2.2 i q.2.1) := by
      apply hf
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [Function.update_of_ne hji, Function.update_of_ne hji]
    rw [heq, sub_self, abs_zero, ENNReal.ofReal_zero]
  unfold osc
  rw [iSup_congr hzero]
  simp

/-- **Real-valued oscillation.** -/
noncomputable def oscR (i : ι) (f : Config ι S → ℝ) : ℝ := (osc i f).toReal

theorem oscR_nonneg (i : ι) (f : Config ι S → ℝ) : 0 ≤ oscR i f := ENNReal.toReal_nonneg

theorem oscR_eq_zero_of_not_mem (J : Finset ι) (f : Config ι S → ℝ) (hf : IsLocalOn J f)
    (i : ι) (hi : i ∉ J) : oscR i f = 0 := by
  unfold oscR; rw [osc_eq_zero_of_not_mem J f hf i hi]; simp

/-- **`oscR` bounds the difference for any agreeing-off-`i` pair**, given finiteness. -/
theorem abs_sub_le_oscR (i : ι) (f : Config ι S → ℝ) (M : ℝ) (hM : IsBoundedBy M f)
    (x y : Config ι S) (hxy : ∀ j, j ≠ i → x j = y j) : |f x - f y| ≤ oscR i f := by
  have h1 := ofReal_abs_sub_le_osc i f x y hxy
  have h2 := osc_ne_top i f M hM
  have h3 : ENNReal.ofReal |f x - f y| ≤ osc i f := h1
  have := (ENNReal.ofReal_le_iff_le_toReal h2).mp h3
  simpa [oscR] using this

/-! ## The "estimate" relation, Föllmer's `IsEstimateAbs` (eq 2.1) generalized to arbitrary `ι` -/

/-- **`a` is an estimate for `(E1, E2)`** — Föllmer's eq (2.1), `|E1 f − E2 f| ≤ Σᵢ aᵢ δᵢ(f)`,
phrased relative to a witnessing finite Finset `J` for `f`'s locality: since `oscR i f = 0` for
`i ∉ J` (any such `J`), the sum over `J` already equals "the" sum over all of `ι`, and which
witnessing `J` is used doesn't matter (a larger `J'` just adds zero terms). -/
def IsEstimateAbs (E1 E2 : (Config ι S → ℝ) → ℝ) (a : ι → ℝ) : Prop :=
  ∀ (f : Config ι S → ℝ) (J : Finset ι) (_ : IsLocalOn J f) (M : ℝ) (_ : IsBoundedBy M f),
    |E1 f - E2 f| ≤ ∑ i ∈ J, a i * oscR i f

/-- **`IsEstimateAbs` is monotone** in the coefficient vector. -/
theorem isEstimateAbs_mono (E1 E2 : (Config ι S → ℝ) → ℝ) (a a' : ι → ℝ) (hle : ∀ i, a i ≤ a' i)
    (h : IsEstimateAbs E1 E2 a) : IsEstimateAbs E1 E2 a' := by
  intro f J hf M hM
  refine (h f J hf M hM).trans (Finset.sum_le_sum fun i _ => ?_)
  exact mul_le_mul_of_nonneg_right (hle i) (oscR_nonneg i f)

/-! ## The local base case (2026-07-16): `a ≡ 2` is always an `IsEstimateAbs`

**Closes a genuine gap in the published proof, not just a formalization gap.** Föllmer's own
paper asserts "aᵢ ≡ 1 is always an estimate" (§2, remark after eq 2.1) with *zero* justification
for general (possibly infinite) `I` — a direct check confirms this: the finite-`ι` proof
(`FoellmerEstimate.lean`'s `isEstimate_one`) telescopes `f(x)` to `f(y)` one coordinate at a time
across *all* of `ι`, which needs `ι` finite. For infinite `ι`, no such argument appears in
Föllmer's paper or in Friedli–Velenik's structurally analogous Dobrushin-uniqueness proof (their
§6.5.2 sidesteps the issue entirely by only ever needing the bound for local functions, for a
*qualitative* uniqueness conclusion — not Föllmer's *quantitative* bound for all of `C(E)`).

**The resolution used here**: restrict attention to genuinely **local** `f` (Föllmer's own
`IsEstimateAbs` is already phrased this way) rather than his full class `C(E)` (functions merely
*approximable* by local ones) — this suffices for `FoellmerBridge.lean`'s actual downstream use,
which only ever applies the covariance estimate to indicators of local events. For local `f`
(witness `J`), the hybrid-swap `f(hybridAbs J x y) = f(y)` *exactly* (not just approximately,
since `f` only depends on `J` and `hybridAbs J x y` agrees with `y` on `J`), so the same
finite-telescoping argument `FoellmerEstimate.lean` uses works verbatim, with `J` in place of all
of `ι` — no genuine limiting/martingale argument is needed after all, once restricted to local
`f`. -/

/-- **The hybrid interpolation** (named `hybridAbs` to avoid clashing with
`FoellmerEstimate.lean`'s `hybrid`, imported into the same namespace): agrees with `x` off `J`,
with `y` on `J`. -/
def hybridAbs (J : Finset ι) (x y : Config ι S) (i : ι) : S := if i ∈ J then y i else x i

theorem hybridAbs_empty (x y : Config ι S) : hybridAbs (∅ : Finset ι) x y = x := by
  funext i; unfold hybridAbs; simp

theorem hybridAbs_agrees_on (J : Finset ι) (x y : Config ι S) :
    ∀ j ∈ J, hybridAbs J x y j = y j := by
  intro j hj; unfold hybridAbs; rw [ite_eq_left hj]

/-- **Telescoping bound**: interpolating from `x` towards `y` one coordinate at a time (over any
finite `J`) changes `f` by at most the sum of `oscR` over `J` — mirrors
`FoellmerEstimate.lean`'s `abs_f_hybrid_sub_le`, but needs no finiteness of `ι` since `J` is
already finite. -/
theorem abs_f_hybridAbs_sub_le (f : Config ι S → ℝ) (x y : Config ι S) (J : Finset ι)
    (M : ℝ) (hM : IsBoundedBy M f) :
    |f (hybridAbs J x y) - f x| ≤ ∑ i ∈ J, oscR i f := by
  induction J using Finset.induction_on with
  | empty => rw [hybridAbs_empty]; simp
  | insert k J hk ih =>
      have hagree : ∀ j, j ≠ k → hybridAbs (insert k J) x y j = hybridAbs J x y j := by
        intro j hj
        unfold hybridAbs
        by_cases hjJ : j ∈ J
        · rw [ite_eq_left (Finset.mem_insert_of_mem hjJ), ite_eq_left hjJ]
        · rw [ite_eq_right (by rw [Finset.mem_insert]; push Not; exact ⟨hj, hjJ⟩), ite_eq_right hjJ]
      have hstepk : |f (hybridAbs (insert k J) x y) - f (hybridAbs J x y)| ≤ oscR k f :=
        abs_sub_le_oscR k f M hM _ _ hagree
      calc |f (hybridAbs (insert k J) x y) - f x|
          ≤ |f (hybridAbs (insert k J) x y) - f (hybridAbs J x y)|
              + |f (hybridAbs J x y) - f x| := abs_sub_le _ _ _
        _ ≤ oscR k f + ∑ i ∈ J, oscR i f := add_le_add hstepk ih
        _ = ∑ i ∈ insert k J, oscR i f := (Finset.sum_insert (f := fun i => oscR i f) hk).symm

/-- **The exact pointwise fact underlying the local base case**: for `f` local on `J`, *any* two
points' values differ by at most `Σ_{i∈J} oscR i f` — no limiting argument needed, since
`f(hybridAbs J x y)` equals `f y` *exactly*. -/
theorem abs_sub_le_of_local (f : Config ι S → ℝ) (J : Finset ι) (hf : IsLocalOn J f)
    (M : ℝ) (hM : IsBoundedBy M f) (x y : Config ι S) :
    |f x - f y| ≤ ∑ i ∈ J, oscR i f := by
  have htel := abs_f_hybridAbs_sub_le f x y J M hM
  have heq : f (hybridAbs J x y) = f y := hf _ _ (hybridAbs_agrees_on J x y)
  rw [heq] at htel
  rwa [abs_sub_comm]

/-- **The local base case, `a ≡ 2`**: given the natural regularity any genuine expectation
functional satisfies — 1-Lipschitz in sup-norm (`lip1`, mirroring `FoellmerKernelPair.lip₂`) and
fixing constants (`const1`/`const2`, e.g. `E g dμ = c` for the constant function `c`, trivial for
a genuine probability-measure integral) — `a ≡ 2` is an `IsEstimateAbs`, via comparing `f` to the
constant `f x₀` at a fixed reference point `x₀` and combining the two Lipschitz bounds. The
constant `2` (rather than Föllmer's own `1`) costs nothing: iterating Lemma 2.3 from any *fixed*
starting vector converges to the same `Dsum`-based limit, since only the geometric-decay factor
of the starting vector's own contribution matters, not its exact value. -/
theorem isEstimateAbs_two [Nonempty ι] (E1 E2 : (Config ι S → ℝ) → ℝ)
    (lip1 : ∀ (g h : Config ι S → ℝ) (M : ℝ), (∀ x, |g x - h x| ≤ M) → |E1 g - E1 h| ≤ M)
    (lip2 : ∀ (g h : Config ι S → ℝ) (M : ℝ), (∀ x, |g x - h x| ≤ M) → |E2 g - E2 h| ≤ M)
    (const1 : ∀ c : ℝ, E1 (fun _ => c) = c) (const2 : ∀ c : ℝ, E2 (fun _ => c) = c) :
    IsEstimateAbs E1 E2 (fun _ => 2) := by
  intro f J hf M hM
  set x0 : Config ι S := fun _ => Classical.arbitrary S with hx0
  set c : ℝ := f x0 with hc
  set K : ℝ := ∑ i ∈ J, oscR i f with hK
  have hbound : ∀ x, |f x - c| ≤ K := fun x => abs_sub_le_of_local f J hf M hM x x0
  have h1 : |E1 f - E1 (fun _ => c)| ≤ K := lip1 f (fun _ => c) K hbound
  have h2 : |E2 f - E2 (fun _ => c)| ≤ K := lip2 f (fun _ => c) K hbound
  rw [const1 c] at h1
  rw [const2 c] at h2
  have hK_eq : ∑ i ∈ J, (2:ℝ) * oscR i f = 2 * K := by rw [Finset.mul_sum]
  rw [hK_eq]
  calc |E1 f - E2 f| ≤ |E1 f - c| + |c - E2 f| := abs_sub_le _ _ _
    _ = |E1 f - c| + |E2 f - c| := by rw [abs_sub_comm c (E2 f)]
    _ ≤ K + K := add_le_add h1 h2
    _ = 2 * K := by ring

/-! ## Single-site resampling against an abstract conditional kernel

`κ i x s` stands for Föllmer's `μᵢ(s | x)` — the site-`i` conditional probability of state `s`
given the configuration `x`'s off-`i` values. Since `S` is a `Fintype`, resampling is an ordinary
finite sum over `S` regardless of whether `ι` is finite — the infinite-dimensionality only ever
lives in the *site index*, not in the (finite) per-site state space. -/

variable (κ : ι → Config ι S → S → ℝ)

/-- **The resampling expectation** `resample κ i x f`, Föllmer's `∫f dμ̄ᵢ(·|x)`. -/
noncomputable def resample (i : ι) (x : Config ι S) (f : Config ι S → ℝ) : ℝ :=
  ∑ s : S, κ i x s * f (Function.update x i s)

variable (hκ_nonneg : ∀ i x s, 0 ≤ κ i x s) (hκ_sum : ∀ i x, ∑ s : S, κ i x s = 1)
variable (hκ_indep : ∀ i x y, (∀ j, j ≠ i → x j = y j) → ∀ s, κ i x s = κ i y s)

theorem resample_indep_at (hκ_indep : ∀ i x y, (∀ j, j ≠ i → x j = y j) → ∀ s, κ i x s = κ i y s)
    (k : ι) (f : Config ι S → ℝ) (x y : Config ι S)
    (hxy : ∀ j, j ≠ k → x j = y j) :
    resample κ k x f = resample κ k y f := by
  unfold resample
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hκ_indep k x y hxy s]
  congr 2
  funext j
  by_cases hj : j = k
  · subst hj; simp
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact hxy j hj

/-- **`osc` of a `k`-resampling vanishes at `k`.** -/
theorem osc_resample_self_eq_zero
    (hκ_indep : ∀ i x y, (∀ j, j ≠ i → x j = y j) → ∀ s, κ i x s = κ i y s)
    (k : ι) (f : Config ι S → ℝ) :
    osc k (fun x => resample κ k x f) = 0 := by
  have hzero : ∀ q : S × S × Config ι S,
      ENNReal.ofReal |resample κ k (Function.update q.2.2 k q.1) f
        - resample κ k (Function.update q.2.2 k q.2.1) f| = 0 := by
    intro q
    have heq : resample κ k (Function.update q.2.2 k q.1) f
        = resample κ k (Function.update q.2.2 k q.2.1) f := by
      apply resample_indep_at κ hκ_indep
      intro j hj
      rw [Function.update_of_ne hj, Function.update_of_ne hj]
    rw [heq, sub_self, abs_zero, ENNReal.ofReal_zero]
  unfold osc
  rw [iSup_congr hzero]; simp

theorem oscR_resample_self_eq_zero
    (hκ_indep : ∀ i x y, (∀ j, j ≠ i → x j = y j) → ∀ s, κ i x s = κ i y s)
    (k : ι) (f : Config ι S → ℝ) :
    oscR k (fun x => resample κ k x f) = 0 := by
  unfold oscR; rw [osc_resample_self_eq_zero κ hκ_indep k f]; simp

theorem resample_bounded (hκ_nonneg : ∀ i x s, 0 ≤ κ i x s) (hκ_sum : ∀ i x, ∑ s : S, κ i x s = 1)
    (M : ℝ) (i : ι) (f : Config ι S → ℝ) (hM : IsBoundedBy M f) :
    IsBoundedBy M (fun x => resample κ i x f) := by
  intro x
  unfold resample
  calc |∑ s : S, κ i x s * f (Function.update x i s)|
      ≤ ∑ s : S, |κ i x s * f (Function.update x i s)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s : S, κ i x s * |f (Function.update x i s)| := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [abs_mul, abs_of_nonneg (hκ_nonneg i x s)]
    _ ≤ ∑ s : S, κ i x s * M := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (hM _) (hκ_nonneg i x s)
    _ = M := by rw [← Finset.sum_mul, hκ_sum i x, one_mul]

/-- **`osc` at site `i ≠ k` of a `k`-resampling is controlled by `dobrushinC i k`** (the site-`k`
conditional law's sensitivity to a change at `i`) times the original `k`-oscillation, on top of the
original `i`-oscillation — the analogue of `FoellmerEstimate.lean`'s `finOsc_resampleE_le`, now for
an abstract kernel `κ` and an unbounded index type `ι`. `C i k` is supplied as *data* (a real bound
on the total-variation-type sensitivity), matching this project's usual "named interface data"
pattern (`DobrushinContraction`, etc.) instead of re-deriving it from an explicit density. -/
theorem oscR_resample_le (hκ_nonneg : ∀ i x s, 0 ≤ κ i x s)
    (hκ_sum : ∀ i x, ∑ s : S, κ i x s = 1)
    (C : ι → ι → ℝ) (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ k x t - κ k y t| ≤ C i k)
    (i k : ι) (hik : i ≠ k) (Mf : ℝ) (f : Config ι S → ℝ) (hMf : IsBoundedBy Mf f) :
    oscR i (fun x => resample κ k x f) ≤ oscR i f + C i k * oscR k f := by
  have hMf' := hMf
  have hbdd_resample : IsBoundedBy Mf (fun x => resample κ k x f) :=
    resample_bounded κ hκ_nonneg hκ_sum Mf k f hMf
  have hCik_nonneg : 0 ≤ C i k := by
    have hx0 : Config ι S := fun _ => Classical.arbitrary S
    have h := hC_bound i k hx0 hx0 (fun _ _ => rfl)
    simpa using h
  have hCk_nonneg : 0 ≤ C i k * oscR k f := mul_nonneg hCik_nonneg (oscR_nonneg k f)
  apply ENNReal.toReal_le_of_le_ofReal (by linarith [oscR_nonneg i f, hCk_nonneg])
  rw [ENNReal.ofReal_add (oscR_nonneg i f) hCk_nonneg]
  have key : ∀ x y : Config ι S, (∀ j, j ≠ i → x j = y j) →
      ENNReal.ofReal |resample κ k x f - resample κ k y f|
        ≤ ENNReal.ofReal (oscR i f) + ENNReal.ofReal (C i k * oscR k f) := by
    intro x y hxy
    set g : S → ℝ := fun t => f (Function.update y k t) with hg_def
    obtain ⟨t0⟩ := (inferInstance : Nonempty S)
    have hstep1 : |resample κ k x f - ∑ t : S, κ k x t * f (Function.update y k t)|
        ≤ oscR i f := by
      unfold resample
      rw [← Finset.sum_sub_distrib]
      calc |∑ t : S, (κ k x t * f (Function.update x k t) - κ k x t * f (Function.update y k t))|
          ≤ ∑ t : S, |κ k x t * f (Function.update x k t) - κ k x t * f (Function.update y k t)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ t : S, κ k x t * |f (Function.update x k t) - f (Function.update y k t)| := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (hκ_nonneg k x t)]
        _ ≤ ∑ t : S, κ k x t * oscR i f := by
            refine Finset.sum_le_sum fun t _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (hκ_nonneg k x t)
            apply abs_sub_le_oscR i f Mf hMf'
            intro j hj
            by_cases hjk : j = k
            · subst hjk; simp
            · rw [Function.update_of_ne hjk, Function.update_of_ne hjk]; exact hxy j hj
        _ = oscR i f := by rw [← Finset.sum_mul, hκ_sum k x, one_mul]
    have hstep2 : |∑ t : S, κ k x t * f (Function.update y k t)
        - ∑ t : S, κ k y t * f (Function.update y k t)| ≤ C i k * oscR k f := by
      rw [← Finset.sum_sub_distrib]
      have hzero : ∑ t : S, (κ k x t - κ k y t) = 0 := by
        rw [Finset.sum_sub_distrib, hκ_sum k x, hκ_sum k y, sub_self]
      have expand : ∀ t : S, (κ k x t - κ k y t)
          * (f (Function.update y k t) - f (Function.update y k t0))
          = (κ k x t * f (Function.update y k t) - κ k y t * f (Function.update y k t))
            - (κ k x t - κ k y t) * f (Function.update y k t0) := by intro t; ring
      have heq : ∑ t : S,
          (κ k x t * f (Function.update y k t) - κ k y t * f (Function.update y k t))
          = ∑ t : S, (κ k x t - κ k y t)
              * (f (Function.update y k t) - f (Function.update y k t0)) := by
        have step : ∑ t : S, (κ k x t - κ k y t)
            * (f (Function.update y k t) - f (Function.update y k t0))
            = ∑ t : S,
                ((κ k x t * f (Function.update y k t) - κ k y t * f (Function.update y k t))
                  - (κ k x t - κ k y t) * f (Function.update y k t0)) :=
          Finset.sum_congr rfl fun t _ => expand t
        rw [step]
        conv_rhs => rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hzero, zero_mul, sub_zero]
      rw [heq]
      have hagree_k : ∀ t : S, ∀ j, j ≠ k → Function.update y k t j = Function.update y k t0 j := by
        intro t j hj; rw [Function.update_of_ne hj, Function.update_of_ne hj]
      calc |∑ t : S, (κ k x t - κ k y t)
              * (f (Function.update y k t) - f (Function.update y k t0))|
          ≤ ∑ t : S,
              |(κ k x t - κ k y t) * (f (Function.update y k t) - f (Function.update y k t0))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ t : S,
              |κ k x t - κ k y t| * |f (Function.update y k t) - f (Function.update y k t0)| :=
            Finset.sum_congr rfl fun t _ => abs_mul _ _
        _ ≤ ∑ t : S, |κ k x t - κ k y t| * oscR k f := by
            refine Finset.sum_le_sum fun t _ => ?_
            exact mul_le_mul_of_nonneg_left (abs_sub_le_oscR k f Mf hMf' _ _ (hagree_k t))
              (abs_nonneg _)
        _ = (∑ t : S, |κ k x t - κ k y t|) * oscR k f := by rw [Finset.sum_mul]
        _ ≤ C i k * oscR k f := by
            apply mul_le_mul_of_nonneg_right _ (oscR_nonneg k f)
            exact hC_bound i k x y hxy
    have hfin : |resample κ k x f - resample κ k y f|
        ≤ oscR i f + C i k * oscR k f := by
      unfold resample
      calc |(∑ t : S, κ k x t * f (Function.update x k t))
              - (∑ t : S, κ k y t * f (Function.update y k t))|
          ≤ |resample κ k x f - ∑ t : S, κ k x t * f (Function.update y k t)|
            + |∑ t : S, κ k x t * f (Function.update y k t) - resample κ k y f| := by
            unfold resample; exact abs_sub_le _ _ _
        _ ≤ oscR i f + C i k * oscR k f := add_le_add hstep1 hstep2
    calc ENNReal.ofReal |resample κ k x f - resample κ k y f|
        ≤ ENNReal.ofReal (oscR i f + C i k * oscR k f) := ENNReal.ofReal_le_ofReal hfin
      _ = ENNReal.ofReal (oscR i f) + ENNReal.ofReal (C i k * oscR k f) :=
          ENNReal.ofReal_add (oscR_nonneg i f) hCk_nonneg
  calc osc i (fun x => resample κ k x f)
      = ⨆ q : S × S × Config ι S, ENNReal.ofReal
          |resample κ k (Function.update q.2.2 i q.1) f
            - resample κ k (Function.update q.2.2 i q.2.1) f| := rfl
    _ ≤ ENNReal.ofReal (oscR i f) + ENNReal.ofReal (C i k * oscR k f) := by
        apply iSup_le
        rintro ⟨a, b, z⟩
        exact key (Function.update z i a) (Function.update z i b)
          (fun j hj => by rw [Function.update_of_ne hj, Function.update_of_ne hj])

/-! ## The two-kernel estimate machinery (Föllmer Lemma 2.3, abstract `ι`)

The genuinely two-kernel construction the 2026-07-14 scoping identified as the missing content:
Föllmer's comparison is between *two* systems of single-site conditional kernels `κ₁, κ₂` (his
densities `p, q`) with their respective expectation functionals `E1, E2`, and the "new source"
term at the resampled site is the cross-kernel discrepancy `b k` — the analogue of
`FoellmerEstimate.lean`'s `dobrushinB p q k`, which the single-kernel infrastructure above has no
counterpart for.

Design decisions (each forced by the abstract-`ι` setting, recorded here so a future reader does
not "simplify" them away):

* **Coefficients are `ℝ≥0∞` and the estimate sum is a `tsum`.** Over an infinite `ι`, Föllmer's
  target vector `(aC)_k + b_k = Σ_j a_j C_{jk} + b_k` is a genuinely infinite sum; in `ℝ≥0∞` it
  always exists, so *no* summability side conditions (Dobrushin's (1.4)) are needed anywhere in
  Lemma 2.3 — exactly matching Föllmer, for whom (1.4) only enters at Theorem 2.4's limit.
* **The estimate relation quantifies over bounded, not local, test functions.** `resample κ₁ k · f`
  is in general NOT local even for local `f` (the kernel `κ₁ k x s` may depend on every
  coordinate of `x` — infinite-range interactions), so Lemma 2.3's induction necessarily passes
  through non-local intermediates; only the *final* statement (`isEstimateE_lemma_2_3`) restricts
  to local `f`, which is Föllmer's own test class `C(E)`.
* **The DLR consistency conditions (1.1)-(1.3) are data** (`FoellmerKernelPair`), not theorems —
  matching Föllmer's own definitional treatment in the general case (his §1: a "Gibbs measure
  with conditional probabilities" *is* a measure satisfying them). In the finite case they are
  provable (`FoellmerEstimate.lean`'s `resampleE_tower` does exactly that); here they are the
  named-interface data this project uses everywhere (`DobrushinContraction`, etc.).
-/

section TwoKernel

variable (E1 E2 : (Config ι S → ℝ) → ℝ)
variable (κ₁ κ₂ : ι → Config ι S → S → ℝ)

/-- **`osc` = `ofReal ∘ oscR` for bounded `f`** (the roundtrip is lossless because `osc` is
finite): the bridge between the real-valued oscillation calculus (`oscR_resample_le`) and the
`ℝ≥0∞`-valued estimate sums below. -/
theorem osc_eq_ofReal_oscR (i : ι) (f : Config ι S → ℝ) (M : ℝ) (hM : IsBoundedBy M f) :
    osc i f = ENNReal.ofReal (oscR i f) :=
  (ENNReal.ofReal_toReal (osc_ne_top i f M hM)).symm

/-- **Cross-kernel resampling discrepancy bound** (the abstract analogue of
`FoellmerEstimate.lean`'s `abs_resampleE_sub_le`): at a fixed configuration `x`, the gap between
resampling site `k` under `κ₁` versus `κ₂` is controlled by *half* the total-variation distance
between the two conditional laws at `x`, times the `k`-oscillation of `f` — Föllmer's own `½‖·‖₁`
normalization, via the sharp reference-point bound `abs_sum_mul_le_half_sum_abs_mul` applied to
`Δ t := κ₁ k x t − κ₂ k x t` (sums to `0` since both kernels are normalized) and
`h t := f (update x k t)` (oscillation over `t` bounded by `oscR k f`). -/
theorem abs_resample_sub_resample_le
    (hκ₁_sum : ∀ i x, ∑ s : S, κ₁ i x s = 1) (hκ₂_sum : ∀ i x, ∑ s : S, κ₂ i x s = 1)
    (k : ι) (x : Config ι S) (f : Config ι S → ℝ) (Mf : ℝ) (hMf : IsBoundedBy Mf f) :
    |resample κ₁ k x f - resample κ₂ k x f|
      ≤ (1/2) * (∑ t : S, |κ₁ k x t - κ₂ k x t|) * oscR k f := by
  have hzero : ∑ t : S, (κ₁ k x t - κ₂ k x t) = 0 := by
    rw [Finset.sum_sub_distrib, hκ₁_sum k x, hκ₂_sum k x, sub_self]
  have hosc : ∀ s t : S,
      |f (Function.update x k s) - f (Function.update x k t)| ≤ oscR k f := fun s t =>
    abs_sub_le_oscR k f Mf hMf _ _
      (fun j hj => by rw [Function.update_of_ne hj, Function.update_of_ne hj])
  have hsharp := abs_sum_mul_le_half_sum_abs_mul
    (fun t : S => κ₁ k x t - κ₂ k x t)
    (fun t : S => f (Function.update x k t)) hzero (oscR k f) hosc
  have hrewrite : ∑ t : S, (κ₁ k x t - κ₂ k x t) * f (Function.update x k t)
      = resample κ₁ k x f - resample κ₂ k x f := by
    unfold resample
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rwa [hrewrite] at hsharp

/-- **The `ℝ≥0∞` form of the single-kernel resampling oscillation bound** (`oscR_resample_le`
lifted through the `osc = ofReal ∘ oscR` roundtrip): for `i ≠ k` and bounded `f`,
`δᵢ(resample κ₁ k · f) ≤ δᵢ(f) + C i k · δₖ(f)` in `ℝ≥0∞`. -/
theorem osc_resample_le
    (hκ₁_nonneg : ∀ i x s, 0 ≤ κ₁ i x s) (hκ₁_sum : ∀ i x, ∑ s : S, κ₁ i x s = 1)
    (C : ι → ι → ℝ) (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ₁ k x t - κ₁ k y t| ≤ C i k)
    (i k : ι) (hik : i ≠ k) (Mf : ℝ) (f : Config ι S → ℝ) (hMf : IsBoundedBy Mf f) :
    osc i (fun x => resample κ₁ k x f)
      ≤ osc i f + ENNReal.ofReal (C i k) * osc k f := by
  have hg_bdd : IsBoundedBy Mf (fun x => resample κ₁ k x f) :=
    resample_bounded κ₁ hκ₁_nonneg hκ₁_sum Mf k f hMf
  have hR := oscR_resample_le κ₁ hκ₁_nonneg hκ₁_sum C hC_bound i k hik Mf f hMf
  have hC_nonneg : 0 ≤ C i k := by
    have hx0 : Config ι S := fun _ => Classical.arbitrary S
    have h := hC_bound i k hx0 hx0 (fun _ _ => rfl)
    simpa using h
  rw [osc_eq_ofReal_oscR i _ Mf hg_bdd, osc_eq_ofReal_oscR i f Mf hMf,
    osc_eq_ofReal_oscR k f Mf hMf]
  calc ENNReal.ofReal (oscR i (fun x => resample κ₁ k x f))
      ≤ ENNReal.ofReal (oscR i f + C i k * oscR k f) := ENNReal.ofReal_le_ofReal hR
    _ = ENNReal.ofReal (oscR i f) + ENNReal.ofReal (C i k) * ENNReal.ofReal (oscR k f) := by
        rw [ENNReal.ofReal_add (oscR_nonneg i f) (mul_nonneg hC_nonneg (oscR_nonneg k f)),
          ENNReal.ofReal_mul hC_nonneg]

/-- **The two-kernel DLR data** (Föllmer's conditions (1.1)-(1.3), taken as data exactly as his
own general case takes them): two systems of single-site conditional kernels with their
expectation functionals. `tower₁`/`tower₂` are the DLR consistency conditions (eq 1.3 — resampling
any single site under the system's own conditional law leaves the expectation unchanged); `lip₂`
is the sup-norm 1-Lipschitz property of `E2` (true for any expectation functional; it supplies
the `q`-average step in Föllmer's `b`-term bound). Only `κ₁` needs off-site independence
(`κ₁_indep`), because only `κ₁`-resamplings have their oscillations tracked by the induction. -/
structure FoellmerKernelPair : Prop where
  /-- `κ₁ i x ·` is a probability vector: nonneg. -/
  κ₁_nonneg : ∀ i x s, 0 ≤ κ₁ i x s
  /-- `κ₁ i x ·` is a probability vector: sums to `1`. -/
  κ₁_sum : ∀ i x, ∑ s : S, κ₁ i x s = 1
  /-- `κ₂ i x ·` is a probability vector: nonneg. -/
  κ₂_nonneg : ∀ i x s, 0 ≤ κ₂ i x s
  /-- `κ₂ i x ·` is a probability vector: sums to `1`. -/
  κ₂_sum : ∀ i x, ∑ s : S, κ₂ i x s = 1
  /-- `κ₁ i x ·` depends on `x` only off site `i` (Föllmer's eq 1.2 for the first system). -/
  κ₁_indep : ∀ i x y, (∀ j, j ≠ i → x j = y j) → ∀ s, κ₁ i x s = κ₁ i y s
  /-- DLR consistency of `E1` against `κ₁` (Föllmer's eq 1.3 for the first system). -/
  tower₁ : ∀ (k : ι) (f : Config ι S → ℝ) (M : ℝ), IsBoundedBy M f →
    E1 (fun x => resample κ₁ k x f) = E1 f
  /-- DLR consistency of `E2` against `κ₂` (Föllmer's eq 1.3 for the second system). -/
  tower₂ : ∀ (k : ι) (f : Config ι S → ℝ) (M : ℝ), IsBoundedBy M f →
    E2 (fun x => resample κ₂ k x f) = E2 f
  /-- `E2` is 1-Lipschitz for the sup norm (an expectation functional's contraction property):
  a uniform pointwise bound on `|g − h|` bounds `|E2 g − E2 h|`. -/
  lip₂ : ∀ (g h : Config ι S → ℝ) (M : ℝ), (∀ x, |g x - h x| ≤ M) → |E2 g - E2 h| ≤ M

/-- **The two-kernel estimate relation** (Föllmer's eq 2.1, `ℝ≥0∞`-coefficient form): `a` is an
estimate for `(E1, E2)` if `|E1 f − E2 f| ≤ Σ'ᵢ aᵢ·δᵢ(f)` for every *bounded* `f`. Quantifying
over bounded (not just local) `f` is forced: the induction's intermediates `resample κ₁ k · f`
are generally not local (see the section docstring). -/
def IsEstimateE (a : ι → ℝ≥0∞) : Prop :=
  ∀ (f : Config ι S → ℝ) (M : ℝ), IsBoundedBy M f →
    ENNReal.ofReal |E1 f - E2 f| ≤ ∑' i : ι, a i * osc i f

/-- **The local-test-function estimate relation** — Föllmer's own test class `C(E)` (local
bounded functions). Every `IsEstimateE` is an `IsEstimateELocal`; Lemma 2.3's conclusion below
lands in this class (see `isEstimateE_lemma_2_3`'s docstring for why). -/
def IsEstimateELocal (a : ι → ℝ≥0∞) : Prop :=
  ∀ (f : Config ι S → ℝ) (J : Finset ι), IsLocalOn J f → ∀ (M : ℝ), IsBoundedBy M f →
    ENNReal.ofReal |E1 f - E2 f| ≤ ∑' i : ι, a i * osc i f

/-- **`IsEstimateE` is monotone** in the coefficient vector. -/
theorem isEstimateE_mono (a a' : ι → ℝ≥0∞) (hle : ∀ i, a i ≤ a' i)
    (h : IsEstimateE E1 E2 a) : IsEstimateE E1 E2 a' := by
  intro f M hM
  refine (h f M hM).trans (ENNReal.tsum_le_tsum fun i => ?_)
  exact mul_le_mul_left (hle i) _

/-- **`IsEstimateE` restricts to `IsEstimateELocal`.** -/
theorem isEstimateELocal_of_isEstimateE (a : ι → ℝ≥0∞) (h : IsEstimateE E1 E2 a) :
    IsEstimateELocal E1 E2 a := fun f _ _ M hM => h f M hM

/-- **The `ENNReal`-valued local base case, `a ≡ 2`**: the `IsEstimateELocal`-shaped analogue of
`isEstimateAbs_two`, needed as the genuine starting vector for `isEstimateELocal_lemma_2_3`'s
induction. Converts `isEstimateAbs_two`'s real-valued, `Finset`-summed conclusion into the
`ENNReal`/`tsum` shape `IsEstimateELocal` needs, via `osc_eq_ofReal_oscR` (on-witness terms) and
`osc_eq_zero_of_not_mem` (off-witness terms vanish, so the `tsum` over all of `ι` collapses to
the `Finset.sum` over the witness `J`). -/
theorem isEstimateELocal_two [Nonempty ι]
    (lip1 : ∀ (g h : Config ι S → ℝ) (M : ℝ), (∀ x, |g x - h x| ≤ M) → |E1 g - E1 h| ≤ M)
    (lip2 : ∀ (g h : Config ι S → ℝ) (M : ℝ), (∀ x, |g x - h x| ≤ M) → |E2 g - E2 h| ≤ M)
    (const1 : ∀ c : ℝ, E1 (fun _ => c) = c) (const2 : ∀ c : ℝ, E2 (fun _ => c) = c) :
    IsEstimateELocal E1 E2 (fun _ => 2) := by
  intro f J hf M hM
  have hreal := isEstimateAbs_two E1 E2 lip1 lip2 const1 const2 f J hf M hM
  have htsum_eq : ∑' i : ι, (2:ℝ≥0∞) * osc i f = ENNReal.ofReal (∑ i ∈ J, (2:ℝ) * oscR i f) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by
      have := oscR_nonneg i f; positivity)]
    have hsplit : ∀ i : ι, (2:ℝ≥0∞) * osc i f
        = if i ∈ J then ENNReal.ofReal (2 * oscR i f) else 0 := by
      intro i
      by_cases hi : i ∈ J
      · rw [ite_eq_left hi, osc_eq_ofReal_oscR i f M hM, ENNReal.ofReal_mul (by norm_num)]
        norm_num
      · rw [ite_eq_right hi, osc_eq_zero_of_not_mem J f hf i hi, mul_zero]
    simp_rw [hsplit]
    rw [tsum_eq_sum (s := J) (fun i hi => by rw [ite_eq_right hi])]
    exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]
  rw [htsum_eq]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Splitting an estimate `tsum` at one site** (the `ℝ≥0∞` bookkeeping both directions of the
step and the induction use): `Σ'ᵢ cᵢ·δᵢ(f) = cₖ·δₖ(f) + Σ'_{i≠k} cᵢ·δᵢ(f)` with the off-`k` part
in `if`-form. -/
theorem tsum_coeff_osc_split (c : ι → ℝ≥0∞) (k : ι) (f : Config ι S → ℝ) :
    ∑' i : ι, c i * osc i f
      = c k * osc k f + ∑' i : ι, (if i = k then 0 else c i * osc i f) := by
  rw [ENNReal.tsum_eq_add_tsum_ite (f := fun i => c i * osc i f) k]
  congr 1
  refine tsum_congr fun i => ?_
  split_ifs <;> rfl

/-- **The estimate `tsum` of a one-site update**: updating the coefficient vector at `k` replaces
exactly the `k`-term of the split. -/
theorem tsum_update_coeff_osc (c : ι → ℝ≥0∞) (k : ι) (v : ℝ≥0∞) (f : Config ι S → ℝ) :
    ∑' i : ι, Function.update c k v i * osc i f
      = v * osc k f + ∑' i : ι, (if i = k then 0 else c i * osc i f) := by
  rw [tsum_coeff_osc_split (Function.update c k v) k f, Function.update_self]
  congr 1
  refine tsum_congr fun i => ?_
  by_cases hik : i = k
  · rw [ite_eq_left hik, ite_eq_left hik]
  · rw [ite_eq_right hik, ite_eq_right hik, Function.update_of_ne hik]

/-- **Lemma 2.3's single-site inductive step** (Föllmer §2, two-kernel abstract-`ι` form): if `a`
is an estimate for `(E1, E2)`, resampling one site `k` produces a new estimate that agrees with
`a` off `k` and replaces the `k`-th entry by `Σ'ᵢ aᵢ·C(i,k) + b(k)` — the `C`-propagation of the
off-`k` oscillations plus the cross-kernel "new source" term `b(k)`. `C` is `κ₁`'s Dobrushin
sensitivity matrix and `b` the uniform half-total-variation cross-kernel discrepancy, both
supplied as data (this project's named-interface pattern; note `b` is a *uniform-in-`x`* bound
where Föllmer's own `bₖ` is a `q`-average — uniform is what Dobrushin-condition applications
supply, and it is the price of keeping `E2` abstract). -/
theorem isEstimateE_step (hpair : FoellmerKernelPair E1 E2 κ₁ κ₂)
    (C : ι → ι → ℝ) (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ₁ k x t - κ₁ k y t| ≤ C i k)
    (b : ι → ℝ) (hb_bound : ∀ k x, (1/2) * ∑ t : S, |κ₁ k x t - κ₂ k x t| ≤ b k)
    (a : ι → ℝ≥0∞) (ha : IsEstimateE E1 E2 a) (k : ι) :
    IsEstimateE E1 E2 (Function.update a k
      ((∑' i : ι, a i * ENNReal.ofReal (C i k)) + ENNReal.ofReal (b k))) := by
  intro f M hM
  have hb_nonneg : 0 ≤ b k := by
    have hx0 : Config ι S := fun _ => Classical.arbitrary S
    refine le_trans ?_ (hb_bound k hx0)
    positivity
  have hg_bdd : IsBoundedBy M (fun x => resample κ₁ k x f) :=
    resample_bounded κ₁ hpair.κ₁_nonneg hpair.κ₁_sum M k f hM
  -- Real-valued split: `E1 f = E1 g`, `E2 f = E2 h`, so
  -- `|E1 f − E2 f| ≤ |E1 g − E2 g| + |E2 g − E2 h|`.
  have hsplit : |E1 f - E2 f|
      ≤ |E1 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₁ k x f)|
        + |E2 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₂ k x f)| := by
    rw [← hpair.tower₁ k f M hM, ← hpair.tower₂ k f M hM]
    have hdecomp : E1 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₂ k x f)
        = (E1 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₁ k x f))
          + (E2 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₂ k x f)) := by ring
    rw [hdecomp]
    exact abs_add_le _ _
  -- The cross-kernel term: pointwise discrepancy + `E2`'s sup-norm Lipschitz property.
  have hcross : |E2 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₂ k x f)|
      ≤ b k * oscR k f := by
    refine hpair.lip₂ _ _ (b k * oscR k f) fun x => ?_
    calc |resample κ₁ k x f - resample κ₂ k x f|
        ≤ (1/2) * (∑ t : S, |κ₁ k x t - κ₂ k x t|) * oscR k f :=
          abs_resample_sub_resample_le κ₁ κ₂ hpair.κ₁_sum hpair.κ₂_sum k x f M hM
      _ ≤ b k * oscR k f :=
          mul_le_mul_of_nonneg_right (hb_bound k x) (oscR_nonneg k f)
  -- The first term: apply the input estimate to the (bounded, generally non-local) `g`.
  have hfirst : ENNReal.ofReal
      |E1 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₁ k x f)|
      ≤ ∑' i : ι, a i * osc i (fun x => resample κ₁ k x f) :=
    ha (fun x => resample κ₁ k x f) M hg_bdd
  -- Bound the estimate sum of `g`: the `k`-oscillation vanishes, off-`k` oscillations pick up
  -- the `C`-propagation term.
  have hsum_g : ∑' i : ι, a i * osc i (fun x => resample κ₁ k x f)
      ≤ (∑' i : ι, (if i = k then 0 else a i * osc i f))
        + (∑' i : ι, a i * ENNReal.ofReal (C i k)) * osc k f := by
    rw [tsum_coeff_osc_split a k (fun x => resample κ₁ k x f),
      osc_resample_self_eq_zero κ₁ hpair.κ₁_indep k f, mul_zero, zero_add]
    calc ∑' i : ι, (if i = k then 0 else a i * osc i (fun x => resample κ₁ k x f))
        ≤ ∑' i : ι, ((if i = k then 0 else a i * osc i f)
            + (if i = k then 0 else a i * ENNReal.ofReal (C i k)) * osc k f) := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          by_cases hik : i = k
          · rw [ite_eq_left hik, ite_eq_left hik, ite_eq_left hik, zero_mul, add_zero]
          · rw [ite_eq_right hik, ite_eq_right hik, ite_eq_right hik]
            calc a i * osc i (fun x => resample κ₁ k x f)
                ≤ a i * (osc i f + ENNReal.ofReal (C i k) * osc k f) :=
                  mul_le_mul_right (osc_resample_le κ₁ hpair.κ₁_nonneg hpair.κ₁_sum
                    C hC_bound i k hik M f hM) _
              _ = a i * osc i f + a i * ENNReal.ofReal (C i k) * osc k f := by
                  rw [mul_add, mul_assoc]
      _ = (∑' i : ι, (if i = k then 0 else a i * osc i f))
          + (∑' i : ι, (if i = k then 0 else a i * ENNReal.ofReal (C i k))) * osc k f := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
      _ ≤ (∑' i : ι, (if i = k then 0 else a i * osc i f))
          + (∑' i : ι, a i * ENNReal.ofReal (C i k)) * osc k f := by
          refine add_le_add le_rfl (mul_le_mul_left (ENNReal.tsum_le_tsum fun i => ?_) _)
          split_ifs
          · exact bot_le
          · exact le_rfl
  -- Assemble in `ℝ≥0∞`.
  calc ENNReal.ofReal |E1 f - E2 f|
      ≤ ENNReal.ofReal
          (|E1 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₁ k x f)|
            + |E2 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₂ k x f)|) :=
        ENNReal.ofReal_le_ofReal hsplit
    _ = ENNReal.ofReal |E1 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₁ k x f)|
        + ENNReal.ofReal |E2 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₂ k x f)| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ (∑' i : ι, a i * osc i (fun x => resample κ₁ k x f))
        + ENNReal.ofReal (b k * oscR k f) :=
        add_le_add hfirst (ENNReal.ofReal_le_ofReal hcross)
    _ ≤ ((∑' i : ι, (if i = k then 0 else a i * osc i f))
          + (∑' i : ι, a i * ENNReal.ofReal (C i k)) * osc k f)
        + ENNReal.ofReal (b k) * osc k f := by
        refine add_le_add hsum_g ?_
        rw [ENNReal.ofReal_mul hb_nonneg, ← osc_eq_ofReal_oscR k f M hM]
    _ = ∑' i : ι, Function.update a k
          ((∑' i : ι, a i * ENNReal.ofReal (C i k)) + ENNReal.ofReal (b k)) i * osc i f := by
        rw [tsum_update_coeff_osc]
        ring

/-! ## Closing the base-case gap: the induction restricted to local `f` throughout

**2026-07-16.** `isEstimateE_step`/`isEstimateE_updateOn`/`isEstimateE_lemma_2_3` above need a
full `IsEstimateE` (valid for *all* bounded `f`) as their input hypothesis, because `hfirst`
applies it to `resample κ₁ k · f`, which is generally non-local even when `f` is local. No base
case for `IsEstimateE` (as opposed to `IsEstimateAbs`/`IsEstimateELocal`) exists, and — per the
`isEstimateAbs_two` section's docstring — none can exist in general (Föllmer's own paper leaves
this unproved for infinite `ι`, and the natural fix needs a genuinely new monotone-exhaustion
argument).

**The fix**: if `κ₁` has **finite range** (`FiniteRange`, below — a genuine short-range Gibbs
specification, e.g. nearest-neighbor interactions), `resample κ₁ k x f` stays *local* whenever
`f` is local, with witness `(J\{k}) ∪ R k` (Rᵢ finite, so the witness stays finite). This means
`hfirst`'s application of the input estimate is **always** at a genuinely local function, so the
whole induction can be redone with `IsEstimateELocal` (already universally quantified over
`(g, J', hg, M, hM)`) as *both* the input and output type, never needing the full `IsEstimateE` —
sidestepping the unfilled base-case gap entirely, for the local-`f` scope this project's actual
consumer (`FoellmerBridge.lean`) needs. -/

/-- **`κ` has finite range `R`**: `κ i x s` depends on `x` only through the (finite) coordinates
in `R i` — a genuine short-range Gibbs specification. -/
def FiniteRange (κ : ι → Config ι S → S → ℝ) (R : ι → Finset ι) : Prop :=
  ∀ i x y, (∀ j ∈ R i, x j = y j) → ∀ s, κ i x s = κ i y s

/-- **Resampling a local function through a finite-range kernel stays local**, with witness
growing by at most the kernel's own range — the fact that lets the whole induction stay within
`IsEstimateELocal` throughout. -/
theorem resample_local_of_finiteRange {R : ι → Finset ι} (hR : FiniteRange κ R)
    (i : ι) (f : Config ι S → ℝ) (J : Finset ι) (hf : IsLocalOn J f) :
    IsLocalOn ((J \ {i}) ∪ R i) (fun x => resample κ i x f) := by
  intro x y hxy
  unfold resample
  apply Finset.sum_congr rfl
  intro s _
  have hκ_eq : κ i x s = κ i y s := hR i x y (fun j hj => hxy j (by simp [hj])) s
  have hf_eq : f (Function.update x i s) = f (Function.update y i s) := by
    apply hf
    intro j hj
    by_cases hji : j = i
    · subst hji; simp
    · simp only [Function.update_apply, ite_eq_right hji]
      exact hxy j (by simp [hj, hji])
  rw [hκ_eq, hf_eq]

/-- **Lemma 2.3's single-site inductive step, restricted to local `f`**: identical content and
proof to `isEstimateE_step`, except the input estimate is only ever required (and only ever
applied) at genuinely local functions, given `κ₁`'s finite range. -/
theorem isEstimateELocal_step {R : ι → Finset ι} (hR : FiniteRange κ₁ R)
    (hpair : FoellmerKernelPair E1 E2 κ₁ κ₂)
    (C : ι → ι → ℝ) (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ₁ k x t - κ₁ k y t| ≤ C i k)
    (b : ι → ℝ) (hb_bound : ∀ k x, (1/2) * ∑ t : S, |κ₁ k x t - κ₂ k x t| ≤ b k)
    (a : ι → ℝ≥0∞) (ha : IsEstimateELocal E1 E2 a) (k : ι)
    (f : Config ι S → ℝ) (J : Finset ι) (hf : IsLocalOn J f) (M : ℝ) (hM : IsBoundedBy M f) :
    ENNReal.ofReal |E1 f - E2 f| ≤ ∑' i : ι, Function.update a k
      ((∑' i : ι, a i * ENNReal.ofReal (C i k)) + ENNReal.ofReal (b k)) i * osc i f := by
  have hb_nonneg : 0 ≤ b k := by
    have hx0 : Config ι S := fun _ => Classical.arbitrary S
    refine le_trans ?_ (hb_bound k hx0)
    positivity
  have hg_bdd : IsBoundedBy M (fun x => resample κ₁ k x f) :=
    resample_bounded κ₁ hpair.κ₁_nonneg hpair.κ₁_sum M k f hM
  have hg_local : IsLocalOn ((J \ {k}) ∪ R k) (fun x => resample κ₁ k x f) :=
    resample_local_of_finiteRange κ₁ hR k f J hf
  have hsplit : |E1 f - E2 f|
      ≤ |E1 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₁ k x f)|
        + |E2 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₂ k x f)| := by
    rw [← hpair.tower₁ k f M hM, ← hpair.tower₂ k f M hM]
    have hdecomp : E1 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₂ k x f)
        = (E1 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₁ k x f))
          + (E2 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₂ k x f)) := by ring
    rw [hdecomp]
    exact abs_add_le _ _
  have hcross : |E2 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₂ k x f)|
      ≤ b k * oscR k f := by
    refine hpair.lip₂ _ _ (b k * oscR k f) fun x => ?_
    calc |resample κ₁ k x f - resample κ₂ k x f|
        ≤ (1/2) * (∑ t : S, |κ₁ k x t - κ₂ k x t|) * oscR k f :=
          abs_resample_sub_resample_le κ₁ κ₂ hpair.κ₁_sum hpair.κ₂_sum k x f M hM
      _ ≤ b k * oscR k f :=
          mul_le_mul_of_nonneg_right (hb_bound k x) (oscR_nonneg k f)
  have hfirst : ENNReal.ofReal
      |E1 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₁ k x f)|
      ≤ ∑' i : ι, a i * osc i (fun x => resample κ₁ k x f) :=
    ha (fun x => resample κ₁ k x f) ((J \ {k}) ∪ R k) hg_local M hg_bdd
  have hsum_g : ∑' i : ι, a i * osc i (fun x => resample κ₁ k x f)
      ≤ (∑' i : ι, (if i = k then 0 else a i * osc i f))
        + (∑' i : ι, a i * ENNReal.ofReal (C i k)) * osc k f := by
    rw [tsum_coeff_osc_split a k (fun x => resample κ₁ k x f),
      osc_resample_self_eq_zero κ₁ hpair.κ₁_indep k f, mul_zero, zero_add]
    calc ∑' i : ι, (if i = k then 0 else a i * osc i (fun x => resample κ₁ k x f))
        ≤ ∑' i : ι, ((if i = k then 0 else a i * osc i f)
            + (if i = k then 0 else a i * ENNReal.ofReal (C i k)) * osc k f) := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          by_cases hik : i = k
          · rw [ite_eq_left hik, ite_eq_left hik, ite_eq_left hik, zero_mul, add_zero]
          · rw [ite_eq_right hik, ite_eq_right hik, ite_eq_right hik]
            calc a i * osc i (fun x => resample κ₁ k x f)
                ≤ a i * (osc i f + ENNReal.ofReal (C i k) * osc k f) :=
                  mul_le_mul_right (osc_resample_le κ₁ hpair.κ₁_nonneg hpair.κ₁_sum
                    C hC_bound i k hik M f hM) _
              _ = a i * osc i f + a i * ENNReal.ofReal (C i k) * osc k f := by
                  rw [mul_add, mul_assoc]
      _ = (∑' i : ι, (if i = k then 0 else a i * osc i f))
          + (∑' i : ι, (if i = k then 0 else a i * ENNReal.ofReal (C i k))) * osc k f := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
      _ ≤ (∑' i : ι, (if i = k then 0 else a i * osc i f))
          + (∑' i : ι, a i * ENNReal.ofReal (C i k)) * osc k f := by
          refine add_le_add le_rfl (mul_le_mul_left (ENNReal.tsum_le_tsum fun i => ?_) _)
          split_ifs
          · exact bot_le
          · exact le_rfl
  calc ENNReal.ofReal |E1 f - E2 f|
      ≤ ENNReal.ofReal
          (|E1 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₁ k x f)|
            + |E2 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₂ k x f)|) :=
        ENNReal.ofReal_le_ofReal hsplit
    _ = ENNReal.ofReal |E1 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₁ k x f)|
        + ENNReal.ofReal |E2 (fun x => resample κ₁ k x f) - E2 (fun x => resample κ₂ k x f)| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ (∑' i : ι, a i * osc i (fun x => resample κ₁ k x f))
        + ENNReal.ofReal (b k * oscR k f) :=
        add_le_add hfirst (ENNReal.ofReal_le_ofReal hcross)
    _ ≤ ((∑' i : ι, (if i = k then 0 else a i * osc i f))
          + (∑' i : ι, a i * ENNReal.ofReal (C i k)) * osc k f)
        + ENNReal.ofReal (b k) * osc k f := by
        refine add_le_add hsum_g ?_
        rw [ENNReal.ofReal_mul hb_nonneg, ← osc_eq_ofReal_oscR k f M hM]
    _ = ∑' i : ι, Function.update a k
          ((∑' i : ι, a i * ENNReal.ofReal (C i k)) + ENNReal.ofReal (b k)) i * osc i f := by
        rw [tsum_update_coeff_osc]
        ring

/-- **The target vector `aC + b`** (Föllmer's `aC + b`, computed once from the fixed input `a`):
`ℝ≥0∞`-valued, so the infinite matrix-vector product needs no summability hypothesis. -/
noncomputable def targetVecE (C : ι → ι → ℝ) (b : ι → ℝ) (a : ι → ℝ≥0∞) (i : ι) : ℝ≥0∞ :=
  (∑' j : ι, a j * ENNReal.ofReal (C j i)) + ENNReal.ofReal (b i)

/-- **The `min`-clipped partial estimate** (Föllmer's `a^J`, abstract-`ι` form): agrees with `a`
off `J`, and is `min(a, target)` on `J`. -/
noncomputable def updateOnE (J : Finset ι) (a target : ι → ℝ≥0∞) (i : ι) : ℝ≥0∞ :=
  if i ∈ J then min (a i) (target i) else a i

theorem updateOnE_empty (a target : ι → ℝ≥0∞) : updateOnE (∅ : Finset ι) a target = a := by
  funext i; unfold updateOnE; simp

theorem updateOnE_le (J : Finset ι) (a target : ι → ℝ≥0∞) (i : ι) :
    updateOnE J a target i ≤ a i := by
  unfold updateOnE; split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem updateOnE_agree_off (J : Finset ι) (a target : ι → ℝ≥0∞) (k i : ι) (hi : i ≠ k) :
    updateOnE (insert k J) a target i = updateOnE J a target i := by
  unfold updateOnE
  by_cases h : i ∈ J
  · rw [ite_eq_left h, ite_eq_left (Finset.mem_insert_of_mem h)]
  · rw [ite_eq_right h, ite_eq_right (fun hmem => (Finset.mem_insert.mp hmem).elim hi h)]

theorem updateOnE_at (J : Finset ι) (a target : ι → ℝ≥0∞) (k : ι) :
    updateOnE (insert k J) a target k = min (a k) (target k) := by
  unfold updateOnE; simp

theorem updateOnE_mem (J : Finset ι) (a target : ι → ℝ≥0∞) (i : ι) (hi : i ∈ J) :
    updateOnE J a target i = min (a i) (target i) := by
  unfold updateOnE; rw [ite_eq_left hi]

/-- **Lemma 2.3's finite induction** (Föllmer §2, abstract-`ι` form): for any finite `J`, the
`min`-clipped partial estimate `updateOnE J a (targetVecE C b a)` is a valid (full,
bounded-test-function) estimate, built one coordinate at a time via `isEstimateE_step`. The
`min`-clip against the *fixed* target `aC + b` (computed from the original `a`, not the running
estimate) is exactly what makes each step's new `k`-entry comparable to the target: the running
estimate is `≤ a` pointwise, so its propagated entry `Σ'ⱼ αⱼC(j,k) + b(k)` is `≤ target k`. -/
theorem isEstimateE_updateOn (hpair : FoellmerKernelPair E1 E2 κ₁ κ₂)
    (C : ι → ι → ℝ) (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ₁ k x t - κ₁ k y t| ≤ C i k)
    (b : ι → ℝ) (hb_bound : ∀ k x, (1/2) * ∑ t : S, |κ₁ k x t - κ₂ k x t| ≤ b k)
    (a : ι → ℝ≥0∞) (ha : IsEstimateE E1 E2 a) (J : Finset ι) :
    IsEstimateE E1 E2 (updateOnE J a (targetVecE C b a)) := by
  classical
  refine Finset.induction_on J ?_ ?_
  · rwa [updateOnE_empty]
  · intro k J hk ih
    intro f M hM
    -- The updated coefficient vector is a one-site `Function.update` of the running one.
    have hfun : updateOnE (insert k J) a (targetVecE C b a)
        = Function.update (updateOnE J a (targetVecE C b a)) k
            (min (a k) (targetVecE C b a k)) := by
      funext i
      by_cases hik : i = k
      · subst hik; rw [updateOnE_at, Function.update_self]
      · rw [updateOnE_agree_off J a (targetVecE C b a) k i hik, Function.update_of_ne hik]
    -- The two available bounds share the same off-`k` part.
    have hαk : updateOnE J a (targetVecE C b a) k = a k := by
      unfold updateOnE; rw [ite_eq_right hk]
    have hβ := isEstimateE_step E1 E2 κ₁ κ₂ hpair C hC_bound b hb_bound
      (updateOnE J a (targetVecE C b a)) ih k f M hM
    have hα_f := ih f M hM
    rw [tsum_update_coeff_osc] at hβ
    rw [tsum_coeff_osc_split (updateOnE J a (targetVecE C b a)) k f, hαk] at hα_f
    -- The step's propagated `k`-entry is dominated by the fixed target.
    have htarget_k : (∑' j : ι, updateOnE J a (targetVecE C b a) j * ENNReal.ofReal (C j k))
        + ENNReal.ofReal (b k) ≤ targetVecE C b a k := by
      unfold targetVecE
      refine add_le_add (ENNReal.tsum_le_tsum fun j => ?_) le_rfl
      exact mul_le_mul_left (updateOnE_le J a (targetVecE C b a) j) _
    rw [hfun, tsum_update_coeff_osc]
    -- Case on which side of the `min` is active.
    rcases le_total (targetVecE C b a k) (a k) with hle | hle
    · rw [min_eq_right hle]
      refine hβ.trans (add_le_add ?_ le_rfl)
      exact mul_le_mul_left htarget_k _
    · rw [min_eq_left hle]
      exact hα_f

/-- **Lemma 2.3** (Föllmer's eq 2.3, abstract-`ι` form): if `a` is a (full) estimate for
`(E1, E2)`, then the un-clipped target `aC + b` is an estimate *for local test functions*
(`IsEstimateELocal` — Föllmer's own class `C(E)`). Since `ι` has no `Finset.univ`, the finite
induction cannot clip everywhere at once; instead, for each local `f` it is run at `f`'s own
locality witness `J`, where the clipped coefficients `min(a, aC+b)` bound through to `aC + b`
because the oscillation weights vanish off `J`. -/
theorem isEstimateE_lemma_2_3 (hpair : FoellmerKernelPair E1 E2 κ₁ κ₂)
    (C : ι → ι → ℝ) (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ₁ k x t - κ₁ k y t| ≤ C i k)
    (b : ι → ℝ) (hb_bound : ∀ k x, (1/2) * ∑ t : S, |κ₁ k x t - κ₂ k x t| ≤ b k)
    (a : ι → ℝ≥0∞) (ha : IsEstimateE E1 E2 a) :
    IsEstimateELocal E1 E2 (targetVecE C b a) := by
  intro f J hf M hM
  refine (isEstimateE_updateOn E1 E2 κ₁ κ₂ hpair C hC_bound b hb_bound a ha J f M hM).trans
    (ENNReal.tsum_le_tsum fun i => ?_)
  by_cases hi : i ∈ J
  · rw [updateOnE_mem J a (targetVecE C b a) i hi]
    exact mul_le_mul_left (min_le_right _ _) _
  · rw [osc_eq_zero_of_not_mem J f hf i hi, mul_zero, mul_zero]

/-- **`isEstimateE_updateOn`, restricted to local `f`**: identical content and proof, except the
running estimate `ha`/`ih` is only ever an `IsEstimateELocal`, applied at genuinely local
intermediate functions (via `resample_local_of_finiteRange`). -/
theorem isEstimateELocal_updateOn {R : ι → Finset ι} (hR : FiniteRange κ₁ R)
    (hpair : FoellmerKernelPair E1 E2 κ₁ κ₂)
    (C : ι → ι → ℝ) (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ₁ k x t - κ₁ k y t| ≤ C i k)
    (b : ι → ℝ) (hb_bound : ∀ k x, (1/2) * ∑ t : S, |κ₁ k x t - κ₂ k x t| ≤ b k)
    (a : ι → ℝ≥0∞) (ha : IsEstimateELocal E1 E2 a) (Jc : Finset ι) :
    IsEstimateELocal E1 E2 (updateOnE Jc a (targetVecE C b a)) := by
  classical
  refine Finset.induction_on Jc ?_ ?_
  · rwa [updateOnE_empty]
  · intro k Jc hk ih
    intro f Jf hf M hM
    have hfun : updateOnE (insert k Jc) a (targetVecE C b a)
        = Function.update (updateOnE Jc a (targetVecE C b a)) k
            (min (a k) (targetVecE C b a k)) := by
      funext i
      by_cases hik : i = k
      · subst hik; rw [updateOnE_at, Function.update_self]
      · rw [updateOnE_agree_off Jc a (targetVecE C b a) k i hik, Function.update_of_ne hik]
    have hαk : updateOnE Jc a (targetVecE C b a) k = a k := by
      unfold updateOnE; rw [ite_eq_right hk]
    have hβ := isEstimateELocal_step E1 E2 κ₁ κ₂ hR hpair C hC_bound b hb_bound
      (updateOnE Jc a (targetVecE C b a)) ih k f Jf hf M hM
    have hα_f := ih f Jf hf M hM
    rw [tsum_update_coeff_osc] at hβ
    rw [tsum_coeff_osc_split (updateOnE Jc a (targetVecE C b a)) k f, hαk] at hα_f
    have htarget_k : (∑' j : ι, updateOnE Jc a (targetVecE C b a) j * ENNReal.ofReal (C j k))
        + ENNReal.ofReal (b k) ≤ targetVecE C b a k := by
      unfold targetVecE
      refine add_le_add (ENNReal.tsum_le_tsum fun j => ?_) le_rfl
      exact mul_le_mul_left (updateOnE_le Jc a (targetVecE C b a) j) _
    rw [hfun, tsum_update_coeff_osc]
    rcases le_total (targetVecE C b a k) (a k) with hle | hle
    · rw [min_eq_right hle]
      refine hβ.trans (add_le_add ?_ le_rfl)
      exact mul_le_mul_left htarget_k _
    · rw [min_eq_left hle]
      exact hα_f

/-- **Lemma 2.3, restricted to local `f`**: the base-case gap is now genuinely closed for this
project's actual scope — combined with `isEstimateAbs_two`/its `IsEstimateELocal` analogue as the
starting `a`, this gives a real, sorry-free instance of the induction step Föllmer's Theorem 2.4
needs, for a genuine short-range (`FiniteRange`) two-kernel pair. -/
theorem isEstimateELocal_lemma_2_3 {R : ι → Finset ι} (hR : FiniteRange κ₁ R)
    (hpair : FoellmerKernelPair E1 E2 κ₁ κ₂)
    (C : ι → ι → ℝ) (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ₁ k x t - κ₁ k y t| ≤ C i k)
    (b : ι → ℝ) (hb_bound : ∀ k x, (1/2) * ∑ t : S, |κ₁ k x t - κ₂ k x t| ≤ b k)
    (a : ι → ℝ≥0∞) (ha : IsEstimateELocal E1 E2 a) :
    IsEstimateELocal E1 E2 (targetVecE C b a) := by
  intro f J hf M hM
  refine (isEstimateELocal_updateOn E1 E2 κ₁ κ₂ hR hpair C hC_bound b hb_bound a ha J
    f J hf M hM).trans (ENNReal.tsum_le_tsum fun i => ?_)
  by_cases hi : i ∈ J
  · rw [updateOnE_mem J a (targetVecE C b a) i hi]
    exact mul_le_mul_left (min_le_right _ _) _
  · rw [osc_eq_zero_of_not_mem J f hf i hi, mul_zero, mul_zero]

end TwoKernel

end SteinGate
