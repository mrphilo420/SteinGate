/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# The finite-index, independent-coordinates Efron–Stein covariance bound

**Main result.** *For an arbitrary finite index set `ι` and finite state space `S`
(`[Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype S] [Nonempty S]`), a genuine product
density `p := prodDensity ν := fun x => ∏ i, ν i (x i)` built from strictly-positive,
normalized per-site marginals `ν i : S → ℝ`, and any positive tilt `g` normalized so
`Σₓ g(x)p(x) = 1`,*

    |Cov_p(f, g)| = |Σₓ p(x)f(x) − Σₓ (g(x)p(x))f(x)| ≤ Σᵢ finOsc i g · finOsc i f.

This is exactly the finite-index Efron–Stein / bounded-differences covariance bound the
2026-07-07 status-log entry's four-step plan (Fubini peel + oscillation-contraction lemma +
`measurePreserving_piFinSuccAbove` induction) set out to prove for the trivial-coupling
(independent-coordinates) case — but reached here by a different, already-available route:
**reusing `FoellmerEstimate.lean`'s general finite-Gibbs-density machinery, specialized to
`C ≡ 0`**, rather than re-deriving the bound from scratch via a fresh Fubini-peel induction.

## Why this closes the obligation without the four-step plan

`FoellmerEstimate.lean` already proves Föllmer's Theorem 1.5 (`foellmer_theorem_1_5`) for
*any* finite, strictly-positive density `p` satisfying Dobrushin's summability condition
`sup_k Σᵢ C(i,k) ≤ c < 1`, where `C` is built from `p`'s own single-site conditionals
(`dobrushinC`). The only fact needed to instantiate that theorem at `c = 0` is that a
**product** density's conditional law at site `k` doesn't depend on the configuration `x` at
all (`condProb_prodDensity`) — an elementary consequence of `Finset.prod_erase_mul` factoring
the product density around site `k` — which forces `dobrushinC (prodDensity ν) i k = 0` for
every `i, k` (`dobrushinC_prodDensity_eq_zero`), and hence collapses the Neumann series
`D = Σₙ Cⁿ` to the identity kernel (`myCpow_prodDensity_succ_eq_zero`): every `n ≥ 1` term
vanishes, leaving only the `n = 0` (identity) term. Plugging this into `foellmer_theorem_1_5`
directly gives the clean bound above, for *arbitrary* finite `ι` — no induction on `|ι|`
needed, since `FoellmerEstimate.lean`'s own induction (over the Dobrushin-comparison limit,
not over `|ι|`) already handles the general finite case.

This generalizes `FoellmerEstimate.lean`'s own `p₀`/`g₀` concrete instance (two sites, two
states, uniform marginals) to *arbitrary* finite `ι`, `S`, and *arbitrary* (non-uniform,
non-identical) per-site marginals `ν i`.

## Honest scope boundary (unchanged from `EfronSteinBoundedDifference.lean`)

This closes the **finite-index** independent-coordinates case only. The
`FoellmerCovarianceHypothesis` in `FoellmerBridge.lean` is stated for the *possibly uncountable*
index set `Plane = ℝ²`; extending
this finite result there still needs a countable-dependency reduction (a measurable function of an
uncountable product typically depends on only countably many coordinates), which is not attempted
here — the same residual `EfronSteinBoundedDifference.lean` and `TrivialContraction.lean` both flag.
What changes is that the finite-index instance is now closed in full generality (arbitrary `ι`, `S`,
`ν`), not just via a fresh from-scratch induction or a two-site/two-state numerical example.

**Reference.** H. Föllmer (1982), "A covariance estimate for Gibbs measures," *J. Funct. Anal.*
**46**, 387–395, Theorem 1.5 / eq 0.3; B. Efron and C. Stein (1981), "The jackknife estimate of
variance," *Ann. Statist.* **9**, 586–596, Lemma 1.
-/
import Mathlib
import SteinGate.Coupling.FoellmerEstimate

namespace SteinGate

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {S : Type*} [Fintype S] [Nonempty S]

/-! ## Product (independent-coordinates) densities on a finite configuration space -/

/-- **A product density**, built from per-site marginals `ν i : S → ℝ`: the independent-coordinates
Gibbs density `p(x) := ∏ i, ν i (x i)`. -/
noncomputable def prodDensity (ν : ι → S → ℝ) : FinConfig ι S → ℝ :=
  fun x => ∏ i : ι, ν i (x i)

omit [DecidableEq ι] [Nonempty ι] [Fintype S] [Nonempty S] in
theorem prodDensity_pos (ν : ι → S → ℝ) (hν_pos : ∀ i s, 0 < ν i s) :
    ∀ x, 0 < prodDensity ν x := fun x => Finset.prod_pos (fun i _ => hν_pos i (x i))

omit [Nonempty ι] [Nonempty S] in
/-- **Normalization**: if each per-site marginal sums to `1`, so does the product density
(over the whole configuration space) — a direct instance of `Fintype.prod_sum`
(`∏ᵢ Σⱼ f i j = Σₓ ∏ᵢ f i (x i)`), read right-to-left. -/
theorem prodDensity_sum (ν : ι → S → ℝ) (hν_sum : ∀ i, ∑ s : S, ν i s = 1) :
    ∑ x : FinConfig ι S, prodDensity ν x = 1 := by
  unfold prodDensity
  rw [← Fintype.prod_sum]
  simp [hν_sum]

omit [Nonempty ι] [Fintype S] [Nonempty S] in
/-- **The product density factors around any single site `k`**: splitting the product over
`Finset.univ.erase k` and the singleton `k` (via `Finset.prod_erase_mul`), independent of the
value at `k`. -/
theorem prodDensity_eq_erase_mul (ν : ι → S → ℝ) (k : ι) (x : FinConfig ι S) :
    prodDensity ν x = (∏ i ∈ Finset.univ.erase k, ν i (x i)) * ν k (x k) := by
  unfold prodDensity
  rw [Finset.prod_erase_mul Finset.univ (fun i => ν i (x i)) (Finset.mem_univ k)]

omit [Nonempty ι] [Fintype S] [Nonempty S] in
/-- **The off-`k` factor is unaffected by resampling site `k`.** -/
theorem prodDensity_erase_update (ν : ι → S → ℝ) (k : ι) (x : FinConfig ι S) (t : S) :
    (∏ i ∈ Finset.univ.erase k, ν i ((Function.update x k t) i))
      = ∏ i ∈ Finset.univ.erase k, ν i (x i) := by
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_erase] at hi
  rw [Function.update_of_ne hi.1]

omit [Nonempty ι] [Nonempty S] in
/-- **The key structural fact**: a product density's single-site conditional law at site `k`
equals the site's own marginal `ν k`, *independent of the conditioning configuration `x`*.
This is the elementary content of independence — the same fact `TrivialContraction.lean`
establishes for the continuum (`Plane`) setting via a `γ ≡ 0` Dobrushin-contraction instance,
here proved directly from the finite explicit density. -/
theorem condProb_prodDensity (ν : ι → S → ℝ) (hν_pos : ∀ i s, 0 < ν i s)
    (hν_sum : ∀ i, ∑ s : S, ν i s = 1) (k : ι) (x : FinConfig ι S) (t : S) :
    condProb (prodDensity ν) k x t = ν k t := by
  have herase_pos : (0:ℝ) < ∏ i ∈ Finset.univ.erase k, ν i (x i) :=
    Finset.prod_pos (fun i _ => hν_pos i (x i))
  have hweight : condWeight (prodDensity ν) k x t
      = (∏ i ∈ Finset.univ.erase k, ν i (x i)) * ν k t := by
    unfold condWeight
    rw [prodDensity_eq_erase_mul ν k (Function.update x k t)]
    rw [prodDensity_erase_update ν k x t, Function.update_self]
  have hnorm : condNorm (prodDensity ν) k x = ∏ i ∈ Finset.univ.erase k, ν i (x i) := by
    unfold condNorm
    have hpt : ∀ s : S, condWeight (prodDensity ν) k x s
        = (∏ i ∈ Finset.univ.erase k, ν i (x i)) * ν k s := by
      intro s
      unfold condWeight
      rw [prodDensity_eq_erase_mul ν k (Function.update x k s)]
      rw [prodDensity_erase_update ν k x s, Function.update_self]
    rw [Finset.sum_congr rfl (fun s _ => hpt s), ← Finset.mul_sum, hν_sum k, mul_one]
  unfold condProb
  rw [hweight, hnorm]
  field_simp

omit [Nonempty ι] in
/-- **Dobrushin's interaction matrix vanishes identically for a product density**: since
`condProb (prodDensity ν) k x t = ν k t` regardless of `x`, resampling any site `i` cannot
change any conditional probability at any other site `k`. This is the general-`ι`, general-`ν`
version of `FoellmerEstimate.lean`'s concrete `dobrushinC_p₀` (there restricted to `Fin 2`,
uniform marginals). -/
theorem dobrushinC_prodDensity_eq_zero (ν : ι → S → ℝ) (hν_pos : ∀ i s, 0 < ν i s)
    (hν_sum : ∀ i, ∑ s : S, ν i s = 1) (i k : ι) :
    dobrushinC (prodDensity ν) i k = 0 := by
  apply le_antisymm
  · unfold dobrushinC
    refine Finset.sup'_le _ _ fun q _ => ?_
    have h0 : ∀ t : S, |condProb (prodDensity ν) k (Function.update q.2.2 i q.1) t
        - condProb (prodDensity ν) k (Function.update q.2.2 i q.2.1) t| = 0 := by
      intro t
      rw [condProb_prodDensity ν hν_pos hν_sum, condProb_prodDensity ν hν_pos hν_sum]
      simp
    simp [h0]
  · exact dobrushinC_nonneg (prodDensity ν) i k

omit [Nonempty ι] in
/-- **The Dobrushin summability condition holds trivially at `c = 0`.** -/
theorem hc_prodDensity (ν : ι → S → ℝ) (hν_pos : ∀ i s, 0 < ν i s)
    (hν_sum : ∀ i, ∑ s : S, ν i s = 1) :
    ∀ k : ι, ∑ i : ι, dobrushinC (prodDensity ν) i k ≤ (0 : ℝ) := by
  intro k
  simp [dobrushinC_prodDensity_eq_zero ν hν_pos hν_sum]

omit [Nonempty ι] in
/-- **The Neumann series `D = Σₙ Cⁿ` collapses to the identity kernel**: every `n ≥ 1` power of
the (identically-zero) interaction matrix vanishes, so `myCpow` is supported entirely on `n = 0`
(the identity matrix). -/
theorem myCpow_prodDensity_succ_eq_zero (ν : ι → S → ℝ) (hν_pos : ∀ i s, 0 < ν i s)
    (hν_sum : ∀ i, ∑ s : S, ν i s = 1) :
    ∀ n i k, myCpow (prodDensity ν) (n + 1) i k = 0 := by
  intro n i k
  change ∑ j : ι, myCpow (prodDensity ν) n i j * dobrushinC (prodDensity ν) j k = 0
  simp [dobrushinC_prodDensity_eq_zero ν hν_pos hν_sum]

omit [Nonempty ι] in
/-- **The `myCpow`-weighted tsum collapses to `b k`** for a product density and *any* weight
function `b : ι → ℝ`: the `n`-indexed tsum is supported entirely at `n = 0`, where `myCpow` is
the identity kernel. This is the generic form behind both `dobrushinDcoef`'s own collapse (taking
`b := dobrushinB (prodDensity ν) g`) and, more directly useful here, the `finOsc · g`-weighted
sum appearing in `foellmer_theorem_1_5`'s stated bound. -/
theorem tsum_myCpow_prodDensity_eq (ν : ι → S → ℝ) (hν_pos : ∀ i s, 0 < ν i s)
    (hν_sum : ∀ i, ∑ s : S, ν i s = 1) (b : ι → ℝ) (k : ι) :
    (∑' m : ℕ, ∑ j : ι, myCpow (prodDensity ν) m j k * b j) = b k := by
  have hzero : ∀ m : ℕ, m ≠ 0 → (∑ j : ι, myCpow (prodDensity ν) m j k * b j) = 0 := by
    intro m hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simp [myCpow_prodDensity_succ_eq_zero ν hν_pos hν_sum]
  rw [tsum_eq_single 0 hzero]
  have h0 : ∀ j : ι, myCpow (prodDensity ν) 0 j k = if j = k then (1:ℝ) else 0 := fun j => rfl
  simp only [h0, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ k b]
  simp

/-- **The finite-index, independent-coordinates Efron–Stein covariance bound**, for arbitrary
finite `ι`, `S`, and arbitrary strictly-positive, normalized per-site marginals `ν`. Specializes
`foellmer_theorem_1_5` (Föllmer's Theorem 1.5, proved in full generality in
`FoellmerEstimate.lean`) at the product density `p := prodDensity ν`, using
`dobrushinDcoef_prodDensity_eq` to collapse the RHS from a Dobrushin-weighted double sum to the
clean diagonal form `Σᵢ finOsc i g · finOsc i f`. -/
theorem foellmer_product_independent_covariance (ν : ι → S → ℝ) (hν_pos : ∀ i s, 0 < ν i s)
    (hν_sum : ∀ i, ∑ s : S, ν i s = 1) (g : FinConfig ι S → ℝ) (hg_pos : ∀ x, 0 < g x)
    (hg_sum : ∑ x : FinConfig ι S, g x * prodDensity ν x = 1) (f : FinConfig ι S → ℝ) :
    |∑ x : FinConfig ι S, prodDensity ν x * f x
        - ∑ x : FinConfig ι S, (g x * prodDensity ν x) * f x|
      ≤ ∑ k : ι, finOsc k g * finOsc k f := by
  have hp_pos := prodDensity_pos ν hν_pos
  have hp_sum := prodDensity_sum ν hν_sum
  have hbound := foellmer_theorem_1_5 (prodDensity ν) hp_pos g hg_pos hp_sum hg_sum
    0 le_rfl zero_lt_one (hc_prodDensity ν hν_pos hν_sum) f
  have heq : ∑ k : ι, (∑' m : ℕ, ∑ j : ι, myCpow (prodDensity ν) m j k * finOsc j g) * finOsc k f
      = ∑ k : ι, finOsc k g * finOsc k f := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tsum_myCpow_prodDensity_eq ν hν_pos hν_sum (fun j => finOsc j g) k]
  exact heq ▸ hbound

end SteinGate
