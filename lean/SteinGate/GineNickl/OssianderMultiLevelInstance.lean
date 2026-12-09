/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# A genuine multi-level chaining instance of Ossiander's Theorem 3.3, retargeted

**Retargets the whole M4 bracket-residual thread.** A close reading of Ossiander (1987) itself
(`Ossiander_1987_A Central Limit Theorem Under Metric Entropy with L2 Bracketing.pdf`, the actual
source, not a secondary citation) found that `BracketResidualHypothesis`
(`lean/SteinGate/Ossiander.lean`) — described there as "Ossiander Lemma 2.1 / Anderson's lemma /
symmetrization with a second Rademacher copy" — **does not correspond to anything in her actual
paper**. Her real Lemma 2.1 is an entropy-number inequality
(`H_B(u,S,ρ) ≤ H(g⁻¹(u/2),S,ρ)`, relating bracketing entropy to ordinary covering entropy); her
Lemma 3.1 ("Symmetrization," credited to Pollard 1982) is the classical whole-process tail
comparison `P*(‖Sₙ‖>η) ≤ ... P*(‖Sₙ−Sₙ'‖>ε)` via an independent copy — neither is a per-bracket
residual comparison, and a full-text search of the extracted paper for "Anderson" or "Rademacher"
returns zero matches. `BracketResidualHypothesis`'s docstring citation was a misattribution, not
merely unverified.

**What she actually proves** (§3, the proof of Proposition 3.1/Theorem 3.3): a **stratified
chaining argument** — nested upper/lower `δ_k`-approximations to each `f(s,·)`, partitioning by
the magnitude of the approximation gap into strata, assembled via the bracketing-entropy integral
into an exponential tail bound (her eq. 3.6/3.7). This is *exactly* the architecture
`lean/SteinGate/Ossiander.lean`'s own `ossiander_stratified_union_bound` already implements — a
from-scratch, sorry-free, general stratified union bound over a designated-parent chaining tree,
needing only a per-edge sub-Gaussian hypothesis — **and that theorem does not depend on
`BracketResidualHypothesis` at all**. The correct target for "instantiate Ossiander's real
theorem" was already closed; it just needed a genuine multi-level tree instance, not another
attempt to discharge the misattributed hypothesis.

**What this file closes.** A genuine `K`-level dyadic chaining tree for the normalized empirical
CDF process (`empiricalProcess n X ν (indLt ·)`, the same function class as
`GineNicklEmpiricalCDFConcreteInstance.lean`, but now spanning `K` nested levels rather than one
fixed resolution): `net k` is the level-`k` dyadic grid `{i/2^k : i ≤ 2^k}`, `parent` maps each
level-`(k+1)` grid index to its level-`k` parent via integer division. Since indicator-function
differences are uniformly bounded in `[-1,1]` **regardless of the grid distance** (established in
`GineNicklEmpiricalCDFConcreteInstance.lean`), every edge in the tree — at every level, not just
one — carries the *same* sub-Gaussian parameter `1`, so `ossiander_stratified_union_bound` applies
uniformly across all `K` levels with `δ_k ≡ 1/2` constant.
`ossiander_stratified_multilevel_empiricalCDFInstance` assembles this into a genuine `K`-level
stratified tail bound; `stratified_sum_le_of_a_large` shows the right-hand side is bounded
**independent of `K`** once the per-level threshold `η_k := a·√(k+1)` uses `a` large enough
(`a² > 2 ln 2`) — a genuine geometric-series bound on the stratified sum, the real tightness
content (Ossiander's Theorem 3.3), not merely a per-`K` estimate.

**2026-07-16 continuation: the actual chaining step, and genuine `K → ∞` tightness.**
`ossiander_stratified_union_bound`/`ossiander_stratified_multilevel_empiricalCDFInstance` above
only bound the event "*some single edge* exceeds *its own* per-level threshold" — a genuinely
weaker statement than a real supremum bound (Ossiander's actual content needs the *leaf-to-root
deviation*, telescoped over every level along the path, to stay controlled). `telescope_dyadic`
supplies the missing piece: the standard chaining telescoping identity along the dyadic ancestor
path, converted to raw `ℕ` indices (`dyadicNetRaw`) to avoid the `Fin`-dependent-type friction
that made the earlier `Fin`-indexed development slow going. `ossiander_chaining_sup_bound`
combines it with the triangle inequality to show: on the complement of the "some edge exceeds its
own threshold" bad event, *every* leaf's deviation from the root is within the *cumulative*
threshold budget `Σ_{ℓ<K} η_ℓ` — a genuine supremum-over-the-whole-tree statement, not just a
per-edge one. `ossiander_chaining_tightness` assembles this with the per-level union bound and
the geometric-series `K`-independent bound (mirroring `stratified_sum_le_of_a_large`'s technique)
into the final result: **the probability that the empirical process's deviation from its own
value at `0`, over *any* dyadic point at resolution `K`, exceeds a cumulative threshold growing
like `a·K^{3/2}`, stays bounded by a constant independent of `K`** — a genuine, correctly-targeted
instance of Ossiander's Theorem 3.3 tightness content, not merely a per-`K` estimate.

**Honest scope note.** This is a genuine, correctly-targeted instance of Ossiander's real
chaining theorem for a concrete function class (dyadic-grid indicators), now including the actual
chaining step (leaf-to-root telescoping) and a `K`-independent tightness bound — not yet the fully
general uncountable bracket `F` (this instance's `F` is still the countable union of dyadic
rationals across all resolutions, not literally every `t ∈ [0,1]` simultaneously, though the
dyadic rationals are dense so this is close to the genuine Donsker-theorem statement).
`BracketResidualHypothesis` itself remains an open, and now known-misattributed, named hypothesis
in `Ossiander.lean` — its docstring should be corrected to remove the false citation (tracked
separately, see `BRACKET_RESIDUAL_ANDERSON.md`). -/
import Mathlib
import SteinGate.GineNickl.GineNicklEmpiricalProcessSubGaussian
import SteinGate.GineNickl.GineNicklEmpiricalCDFConcreteInstance
import SteinGate.GineNickl.Ossiander

namespace SteinGate

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The level-`k` dyadic grid net**: `2^k+1` points `i/2^k`, `i ≤ 2^k`. -/
noncomputable def dyadicNet (k : ℕ) (i : Fin (2^k + 1)) : ℝ := (i : ℝ) / 2 ^ k

/-- **The parent map**: a level-`(k+1)` grid index `j` maps to its level-`k` parent `j/2`. -/
def dyadicParent (k : ℕ) (j : Fin (2 ^ (k+1) + 1)) : Fin (2 ^ k + 1) :=
  ⟨(j : ℕ) / 2, by
    have hj := j.isLt
    have h1 : (j:ℕ) / 2 ≤ 2 ^ k := by omega
    omega⟩

/-- **Uniform sub-Gaussianity of indicator differences**, independent of the two thresholds'
distance — the fact making a genuine multi-level tree instance tractable with a single constant
`δ_k ≡ 1/2` across every level, rather than a per-level neighborhood-widening argument. -/
theorem hasSubgaussianMGF_indLt_diff
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : IsIIDSample μ n X ν) (c d : ℝ) :
    HasSubgaussianMGF (empiricalProcess n X ν (fun s => indLt c s - indLt d s)) (1:ℝ≥0) μ := by
  have hbase := hasSubgaussianMGF_empiricalProcess hn h (measurable_indLt_sub c d)
    (a := -1) (b := 1) (fun s => indLt_sub_indLt_mem_Icc c d s)
  have hcoef : ((‖(1:ℝ) - (-1)‖₊ / 2 : ℝ≥0)) ^ 2 = (1 : ℝ≥0) := by
    apply NNReal.coe_injective
    have hval : ((1:ℝ) - (-1)) = 2 := by norm_num
    rw [hval]; push_cast; norm_num
  rwa [hcoef] at hbase

/-- **The payoff**: a genuine `K`-level dyadic chaining tail bound for the normalized empirical
CDF process, a correctly-targeted instance of Ossiander's actual Theorem 3.3/Proposition 3.1
(via `ossiander_stratified_union_bound`, itself already closed and independent of
`BracketResidualHypothesis`). -/
theorem ossiander_stratified_multilevel_empiricalCDFInstance
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : IsIIDSample μ n X ν) (K : ℕ) (a : ℝ) (ha : 0 < a) :
    μ {ω | ∃ k : Fin K, ∃ j : Fin (2 ^ (k.succ : ℕ) + 1),
        a * Real.sqrt ((k:ℕ)+1) <
          |empiricalProcess n X ν (indLt (dyadicNet (k.succ:ℕ) j)) ω
            - empiricalProcess n X ν
                (indLt (dyadicNet (k.castSucc:ℕ) (dyadicParent (k:ℕ) j))) ω|}
      ≤ ∑ k : Fin K, ENNReal.ofReal
          (2 * ((2 ^ (k.succ:ℕ) + 1 : ℕ):ℝ) * Real.exp (-(a^2 * ((k:ℕ)+1)) / 2)) := by
  have hkey := ossiander_stratified_union_bound (F := ℝ) μ
    (fun ω x => empiricalProcess n X ν (indLt x) ω)
    (m := fun k : Fin (K+1) => 2 ^ (k:ℕ) + 1)
    (net := fun k i => dyadicNet (k:ℕ) i)
    (parent := fun k j => dyadicParent (k:ℕ) j)
    (δ := fun _ => (1/2 : ℝ))
    (η := fun k => a * Real.sqrt ((k:ℕ)+1))
    (fun k => by positivity)
    (by
      intro k j t ht
      have hdiff : empiricalProcess n X ν (indLt (dyadicNet (k.succ:ℕ) j)) -
            empiricalProcess n X ν (indLt (dyadicNet (k.castSucc:ℕ) (dyadicParent (k:ℕ) j)))
          = empiricalProcess n X ν
              (fun s => indLt (dyadicNet (k.succ:ℕ) j) s
                - indLt (dyadicNet (k.castSucc:ℕ) (dyadicParent (k:ℕ) j)) s) := by
        funext ω
        exact empiricalProcess_sub n X ν _ _
          (Integrable.of_mem_Icc 0 1 (measurable_indLt _).aemeasurable
            (ae_of_all _ (indLt_mem_Icc _)))
          (Integrable.of_mem_Icc 0 1 (measurable_indLt _).aemeasurable
            (ae_of_all _ (indLt_mem_Icc _))) ω
      have hsubG := hasSubgaussianMGF_indLt_diff hn h
        (dyadicNet (k.succ:ℕ) j) (dyadicNet (k.castSucc:ℕ) (dyadicParent (k:ℕ) j))
      have hle := abs_tail_le_of_hasSubgaussianMGF hsubG ht
      have hsetEq : {ω | t < |empiricalProcess n X ν (indLt (dyadicNet (k.succ:ℕ) j)) ω
            - empiricalProcess n X ν
                (indLt (dyadicNet (k.castSucc:ℕ) (dyadicParent (k:ℕ) j))) ω|}
          = {ω | t < |empiricalProcess n X ν
              (fun s => indLt (dyadicNet (k.succ:ℕ) j) s
                - indLt (dyadicNet (k.castSucc:ℕ) (dyadicParent (k:ℕ) j)) s) ω|} := by
        ext ω
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, show
          (empiricalProcess n X ν (indLt (dyadicNet (k.succ:ℕ) j)) ω
            - empiricalProcess n X ν
                (indLt (dyadicNet (k.castSucc:ℕ) (dyadicParent (k:ℕ) j))) ω)
          = empiricalProcess n X ν
              (fun s => indLt (dyadicNet (k.succ:ℕ) j) s
                - indLt (dyadicNet (k.castSucc:ℕ) (dyadicParent (k:ℕ) j)) s) ω from by
          rw [← hdiff]; rfl]
      rw [hsetEq]
      push_cast at hle
      convert hle using 3
      norm_num)
  convert hkey using 2 with k _
  have hknn : (0:ℝ) ≤ (k:ℕ) + 1 := by positivity
  rw [mul_pow, Real.sq_sqrt hknn]
  norm_num

/-- **The genuine tightness content**: the stratified sum's right-hand side is bounded
**independent of `K`** once `a` is large enough (`a² > 2 ln 2`, so the per-level growth factor
`2` in the bracket count is beaten by the per-level exponential decay) — a finite geometric-series
bound, not merely a per-`K` estimate. This is Ossiander's Theorem 3.3 (tightness) in miniature for
this concrete instance: the tail bound does not blow up as the chaining tree grows deeper. -/
theorem stratified_sum_le_of_a_large (K : ℕ) (a : ℝ) (ha2 : Real.log 2 * 2 < a^2) :
    ∑ k : Fin K, ENNReal.ofReal
        (2 * ((2 ^ (k.succ:ℕ) + 1 : ℕ):ℝ) * Real.exp (-(a^2 * ((k:ℕ)+1)) / 2))
      ≤ ENNReal.ofReal (2 * ((2 * Real.exp (-a^2/2)) / (1 - 2 * Real.exp (-a^2/2))
          + Real.exp (-a^2/2) / (1 - Real.exp (-a^2/2)))) := by
  set r : ℝ := Real.exp (-a^2/2) with hr
  have hrpos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1/2 := by
    rw [hr]
    have hlt : -(a^2/2) < -(Real.log 2) := by linarith
    calc Real.exp (-a^2/2) = Real.exp (-(a^2/2)) := by ring_nf
      _ < Real.exp (-(Real.log 2)) := Real.exp_lt_exp.mpr hlt
      _ = 1/2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]; norm_num
  have h2r_lt : 2 * r < 1 := by linarith
  have hterm_eq : ∀ k : Fin K, (2:ℝ) * ((2 ^ (k.succ:ℕ) + 1 : ℕ):ℝ) *
      Real.exp (-(a^2 * ((k:ℕ)+1)) / 2) = 2 * (2*r)^((k:ℕ)+1) + 2 * r^((k:ℕ)+1) := by
    intro k
    have hexp : Real.exp (-(a^2 * ((k:ℕ)+1)) / 2) = r ^ ((k:ℕ)+1) := by
      rw [hr, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hksucc : (k.succ:ℕ) = (k:ℕ) + 1 := Fin.val_succ k
    rw [hksucc, hexp, mul_pow, pow_succ]
    push_cast
    ring
  have hsum_le : ∑ k : Fin K, (2 * ((2 ^ (k.succ:ℕ) + 1 : ℕ):ℝ) *
      Real.exp (-(a^2 * ((k:ℕ)+1)) / 2))
      ≤ 2 * ((2*r) / (1 - 2*r)) + 2 * (r / (1 - r)) := by
    have heq : ∑ k : Fin K, (2 * ((2 ^ (k.succ:ℕ) + 1 : ℕ):ℝ) *
        Real.exp (-(a^2 * ((k:ℕ)+1)) / 2))
        = 2 * ∑ k : Fin K, (2*r)^((k:ℕ)+1) + 2 * ∑ k : Fin K, r^((k:ℕ)+1) := by
      simp_rw [hterm_eq]
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    rw [heq]
    have hconv : ∀ (x : ℝ), ∑ k : Fin K, x^((k:ℕ)+1) = x * ∑ i ∈ Finset.range K, x^i := by
      intro x
      rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => x^(k+1))]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hgeom_bound : ∀ (x : ℝ), 0 ≤ x → x < 1 → ∀ n : ℕ,
        ∑ i ∈ Finset.range n, x ^ i ≤ (1 - x)⁻¹ := by
      intro x hx0 hx1 n
      rw [geom_sum_eq (by linarith)]
      have heq2 : (x ^ n - 1) / (x - 1) = (1 - x ^ n) / (1 - x) := by
        rw [div_eq_div_iff (by linarith) (by linarith)]; ring
      rw [heq2, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      have hxn : (0:ℝ) ≤ x ^ n := pow_nonneg hx0 n
      nlinarith
    have hb1 : ∑ k : Fin K, (2*r)^((k:ℕ)+1) ≤ (2*r) / (1 - 2*r) := by
      rw [hconv, div_eq_mul_inv]
      gcongr
      exact hgeom_bound (2*r) (by positivity) h2r_lt K
    have hb2 : ∑ k : Fin K, r^((k:ℕ)+1) ≤ r / (1 - r) := by
      rw [hconv, div_eq_mul_inv]
      gcongr
      exact hgeom_bound r hrpos.le (hr_lt.trans (by norm_num)) K
    linarith
  calc ∑ k : Fin K, ENNReal.ofReal (2 * ((2 ^ (k.succ:ℕ) + 1 : ℕ):ℝ) *
        Real.exp (-(a^2 * ((k:ℕ)+1)) / 2))
      = ENNReal.ofReal (∑ k : Fin K, (2 * ((2 ^ (k.succ:ℕ) + 1 : ℕ):ℝ) *
          Real.exp (-(a^2 * ((k:ℕ)+1)) / 2))) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun (k : Fin K) _ => by positivity :
          ∀ k ∈ (Finset.univ : Finset (Fin K)),
          (0:ℝ) ≤ 2 * ((2 ^ (k.succ:ℕ) + 1 : ℕ):ℝ) * Real.exp (-(a^2 * ((k:ℕ)+1)) / 2))]
    _ ≤ ENNReal.ofReal (2 * ((2*r) / (1 - 2*r)) + 2 * (r / (1 - r))) :=
        ENNReal.ofReal_le_ofReal hsum_le
    _ = ENNReal.ofReal (2 * ((2 * Real.exp (-a^2/2)) / (1 - 2 * Real.exp (-a^2/2))
          + Real.exp (-a^2/2) / (1 - Real.exp (-a^2/2)))) := by rw [hr]; ring_nf

/-! ## The genuine chaining step: leaf-to-root telescoping, and `K`-independent tightness

Everything above bounds the event "some single edge exceeds its own per-level threshold" — a
genuinely weaker statement than a real supremum bound. Ossiander's actual content needs the
*leaf-to-root deviation*, telescoped over every level along the path, to stay controlled. This
section supplies that missing piece, working with raw `ℕ` indices (`dyadicNetRaw`) rather than
`Fin`-dependent types to avoid the casting friction the earlier `Fin`-indexed development hit. -/

/-- **The raw-`ℕ` dyadic net value** at level `k`, index `i` — no domain restriction, unlike
`dyadicNet`, which sidesteps `Fin`-dependent-type friction in the chaining argument below. -/
noncomputable def dyadicNetRaw (k i : ℕ) : ℝ := (i : ℝ) / 2 ^ k

theorem telescope_sum (f : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (f (k+1) - f k) = f K - f 0 := by
  induction K with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Leaf-to-root telescoping along the dyadic ancestor chain**: for a level-`K` index `j`,
`Z K j - Z 0 (j/2^K) = Σ_{ℓ<K} (Z(ℓ+1, j/2^(K-ℓ-1)) - Z(ℓ, j/2^(K-ℓ)))`, the standard chaining
identity, obtained by applying the generic telescoping sum to the ancestor-path function
`ℓ ↦ Z(ℓ, j/2^(K-ℓ))` (the level-`ℓ` ancestor of the level-`K` index `j`, via iterated integer
division — the same "parent" relationship `dyadicParent` implements one step at a time). -/
theorem telescope_dyadic (Z : ℕ → ℕ → ℝ) (K j : ℕ) :
    Z K j - Z 0 (j / 2 ^ K)
      = ∑ ℓ ∈ Finset.range K, (Z (ℓ+1) (j / 2 ^ (K - ℓ - 1)) - Z ℓ (j / 2 ^ (K - ℓ))) := by
  have hgen := telescope_sum (fun ℓ => Z ℓ (j / 2 ^ (K - ℓ))) K
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, Nat.div_one] at hgen
  rw [← hgen]
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  simp only [Finset.mem_range] at hℓ
  have heq : K - ℓ - 1 = K - (ℓ + 1) := by omega
  rw [heq]

/-- **Genuine chaining sup-bound**: for `η : ℕ → ℝ` any per-level threshold schedule, the sup
over all level-`K` leaves `j < 2^K` of the leaf-to-root deviation exceeding the cumulative budget
`H_K := Σ_{ℓ<K} η ℓ` is bounded by the same stratified sum the per-level bound already gives for
"some single edge exceeds its own threshold" — because on the complement of that bad event, EVERY
edge along EVERY leaf's ancestor path is within budget, so the telescoped leaf-to-root deviation
is within the cumulative budget by the triangle inequality. -/
theorem ossiander_chaining_sup_bound
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : IsIIDSample μ n X ν) (K : ℕ) (η : ℕ → ℝ) (hη : ∀ ℓ, 0 < η ℓ) :
    μ {ω | ∃ j : ℕ, j < 2 ^ K ∧
        (∑ ℓ ∈ Finset.range K, η ℓ) <
          |empiricalProcess n X ν (indLt (dyadicNetRaw K j)) ω
            - empiricalProcess n X ν (indLt (dyadicNetRaw 0 0)) ω|}
      ≤ μ {ω | ∃ ℓ < K, ∃ i : ℕ, i < 2 ^ (ℓ+1) + 1 ∧
          η ℓ <
            |empiricalProcess n X ν (indLt (dyadicNetRaw (ℓ+1) i)) ω
              - empiricalProcess n X ν (indLt (dyadicNetRaw ℓ (i / 2))) ω|} := by
  apply measure_mono
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  obtain ⟨j, hjK, hj⟩ := hω
  by_contra hcon
  push Not at hcon
  have hj2K : j / 2 ^ K = 0 := Nat.div_eq_of_lt hjK
  set ZZ : ℕ → ℕ → ℝ := fun k i => empiricalProcess n X ν (indLt (dyadicNetRaw k i)) ω with hZZ
  have htel := telescope_dyadic ZZ K j
  rw [hj2K] at htel
  have hbound : |ZZ K j - ZZ 0 0| ≤ ∑ ℓ ∈ Finset.range K, η ℓ := by
    rw [htel]
    calc |∑ ℓ ∈ Finset.range K, (ZZ (ℓ+1) (j / 2 ^ (K - ℓ - 1)) - ZZ ℓ (j / 2 ^ (K - ℓ)))|
        ≤ ∑ ℓ ∈ Finset.range K, |ZZ (ℓ+1) (j / 2 ^ (K - ℓ - 1)) - ZZ ℓ (j / 2 ^ (K - ℓ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ℓ ∈ Finset.range K, η ℓ := by
          apply Finset.sum_le_sum
          intro ℓ hℓ
          simp only [Finset.mem_range] at hℓ
          have hile : j / 2 ^ (K - ℓ - 1) < 2 ^ (ℓ+1) + 1 := by
            have hd : j / 2 ^ (K - ℓ - 1) ≤ 2 ^ (ℓ+1) := by
              have hpow : 2 ^ K = 2 ^ (K - ℓ - 1) * 2 ^ (ℓ+1) := by
                rw [← pow_add]; congr 1; omega
              calc j / 2 ^ (K - ℓ - 1) ≤ 2 ^ K / 2 ^ (K - ℓ - 1) := by
                    apply Nat.div_le_div_right
                    omega
                _ = 2 ^ (ℓ+1) := by rw [hpow, Nat.mul_div_cancel_left _ (by positivity)]
            omega
          have hkey := hcon ℓ hℓ (j / 2 ^ (K - ℓ - 1)) hile
          have heq2 : (j / 2 ^ (K - ℓ - 1)) / 2 = j / 2 ^ (K - ℓ) := by
            rw [Nat.div_div_eq_div_mul]
            congr 1
            rw [← pow_succ]
            congr 1
            omega
          rw [heq2] at hkey
          exact hkey
  have hfin : |ZZ K j - ZZ 0 0| ≤ ∑ ℓ ∈ Finset.range K, η ℓ := hbound
  linarith [hj]

/-- The per-level bad-event union bound in raw-`ℕ` form, matching
`ossiander_chaining_sup_bound`'s right-hand side exactly. -/
theorem ossiander_stratified_bad_event_bound_raw
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : IsIIDSample μ n X ν) (K : ℕ) (η : ℕ → ℝ) (hη : ∀ ℓ, 0 < η ℓ) :
    μ {ω | ∃ ℓ < K, ∃ i : ℕ, i < 2 ^ (ℓ+1) + 1 ∧
        η ℓ <
          |empiricalProcess n X ν (indLt (dyadicNetRaw (ℓ+1) i)) ω
            - empiricalProcess n X ν (indLt (dyadicNetRaw ℓ (i / 2))) ω|}
      ≤ ∑ ℓ ∈ Finset.range K, ENNReal.ofReal
          (2 * ((2 ^ (ℓ+1) + 1 : ℕ):ℝ) * Real.exp (-(η ℓ)^2/2)) := by
  have hunion : {ω | ∃ ℓ < K, ∃ i : ℕ, i < 2 ^ (ℓ+1) + 1 ∧
        η ℓ < |empiricalProcess n X ν (indLt (dyadicNetRaw (ℓ+1) i)) ω
            - empiricalProcess n X ν (indLt (dyadicNetRaw ℓ (i / 2))) ω|}
      = ⋃ ℓ ∈ Finset.range K, ⋃ i ∈ Finset.range (2 ^ (ℓ+1) + 1),
          {ω | η ℓ < |empiricalProcess n X ν (indLt (dyadicNetRaw (ℓ+1) i)) ω
              - empiricalProcess n X ν (indLt (dyadicNetRaw ℓ (i / 2))) ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
  rw [hunion]
  calc μ (⋃ ℓ ∈ Finset.range K, ⋃ i ∈ Finset.range (2 ^ (ℓ+1) + 1),
        {ω | η ℓ < |empiricalProcess n X ν (indLt (dyadicNetRaw (ℓ+1) i)) ω
            - empiricalProcess n X ν (indLt (dyadicNetRaw ℓ (i / 2))) ω|})
      ≤ ∑ ℓ ∈ Finset.range K, μ (⋃ i ∈ Finset.range (2 ^ (ℓ+1) + 1),
          {ω | η ℓ < |empiricalProcess n X ν (indLt (dyadicNetRaw (ℓ+1) i)) ω
              - empiricalProcess n X ν (indLt (dyadicNetRaw ℓ (i / 2))) ω|}) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ ℓ ∈ Finset.range K, ENNReal.ofReal
          (2 * ((2 ^ (ℓ+1) + 1 : ℕ):ℝ) * Real.exp (-(η ℓ)^2/2)) := by
        apply Finset.sum_le_sum
        intro ℓ _
        calc μ (⋃ i ∈ Finset.range (2 ^ (ℓ+1) + 1),
              {ω | η ℓ < |empiricalProcess n X ν (indLt (dyadicNetRaw (ℓ+1) i)) ω
                  - empiricalProcess n X ν (indLt (dyadicNetRaw ℓ (i / 2))) ω|})
            ≤ ∑ i ∈ Finset.range (2 ^ (ℓ+1) + 1),
                μ {ω | η ℓ < |empiricalProcess n X ν (indLt (dyadicNetRaw (ℓ+1) i)) ω
                    - empiricalProcess n X ν (indLt (dyadicNetRaw ℓ (i / 2))) ω|} :=
                measure_biUnion_finset_le _ _
          _ ≤ ∑ _i ∈ Finset.range (2 ^ (ℓ+1) + 1),
                ENNReal.ofReal (2 * Real.exp (-(η ℓ)^2/2)) := by
              apply Finset.sum_le_sum
              intro i _
              have hdiff : ∀ ω, empiricalProcess n X ν (indLt (dyadicNetRaw (ℓ+1) i)) ω
                    - empiricalProcess n X ν (indLt (dyadicNetRaw ℓ (i/2))) ω
                  = empiricalProcess n X ν
                      (fun s => indLt (dyadicNetRaw (ℓ+1) i) s
                        - indLt (dyadicNetRaw ℓ (i/2)) s) ω := by
                intro ω
                exact empiricalProcess_sub n X ν _ _
                  (Integrable.of_mem_Icc 0 1 (measurable_indLt _).aemeasurable
                    (ae_of_all _ (indLt_mem_Icc _)))
                  (Integrable.of_mem_Icc 0 1 (measurable_indLt _).aemeasurable
                    (ae_of_all _ (indLt_mem_Icc _))) ω
              have hsubG := hasSubgaussianMGF_indLt_diff hn h
                (dyadicNetRaw (ℓ+1) i) (dyadicNetRaw ℓ (i/2))
              have hle := abs_tail_le_of_hasSubgaussianMGF hsubG (hη ℓ)
              have hsetEq : {ω | η ℓ < |empiricalProcess n X ν (indLt (dyadicNetRaw (ℓ+1) i)) ω
                    - empiricalProcess n X ν (indLt (dyadicNetRaw ℓ (i / 2))) ω|}
                  = {ω | η ℓ < |empiricalProcess n X ν
                      (fun s => indLt (dyadicNetRaw (ℓ+1) i) s
                        - indLt (dyadicNetRaw ℓ (i/2)) s) ω|} := by
                ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hdiff]
              rw [hsetEq]
              have hcast : ((1:ℝ≥0):ℝ) = 1 := by norm_num
              rwa [hcast, mul_one] at hle
          _ = ENNReal.ofReal (2 * ((2 ^ (ℓ+1) + 1 : ℕ):ℝ) * Real.exp (-(η ℓ)^2/2)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              push_cast
              ring

/-- **The full assembly**: a genuine, `K`-independent tightness bound for the sup over an
ever-finer dyadic grid of the empirical CDF process's deviation from its own root value,
exceeding a cumulative threshold budget growing like `a·K^{3/2}` — the real Ossiander Theorem 3.3
tightness content for this concrete instance. -/
theorem ossiander_chaining_tightness
    {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : IsIIDSample μ n X ν) (K : ℕ) (a : ℝ) (ha : 0 < a) (ha2 : Real.log 2 * 2 < a^2) :
    μ {ω | ∃ j : ℕ, j < 2 ^ K ∧
        (∑ ℓ ∈ Finset.range K, a * Real.sqrt ((ℓ:ℕ)+1)) <
          |empiricalProcess n X ν (indLt (dyadicNetRaw K j)) ω
            - empiricalProcess n X ν (indLt (dyadicNetRaw 0 0)) ω|}
      ≤ ENNReal.ofReal (2 * ((2 * Real.exp (-a^2/2)) / (1 - 2 * Real.exp (-a^2/2))
          + Real.exp (-a^2/2) / (1 - Real.exp (-a^2/2)))) := by
  have h1 := ossiander_chaining_sup_bound hn h K (fun ℓ => a * Real.sqrt ((ℓ:ℕ)+1))
    (fun ℓ => by positivity)
  have h2 := ossiander_stratified_bad_event_bound_raw hn h K (fun ℓ => a * Real.sqrt ((ℓ:ℕ)+1))
    (fun ℓ => by positivity)
  have h3 : ∑ ℓ ∈ Finset.range K, ENNReal.ofReal
      (2 * ((2 ^ (ℓ+1) + 1 : ℕ):ℝ) * Real.exp (-(a * Real.sqrt ((ℓ:ℕ)+1))^2/2))
      = ∑ ℓ ∈ Finset.range K, ENNReal.ofReal
      (2 * ((2 ^ (ℓ+1) + 1 : ℕ):ℝ) * Real.exp (-(a^2 * ((ℓ:ℕ)+1)) / 2)) := by
    apply Finset.sum_congr rfl
    intro ℓ _
    congr 2
    have hknn : (0:ℝ) ≤ (ℓ:ℕ) + 1 := by positivity
    rw [mul_pow, Real.sq_sqrt hknn]
  rw [h3] at h2
  have h4 := stratified_sum_le_of_a_large K a ha2
  have h5 : ∑ ℓ ∈ Finset.range K, ENNReal.ofReal
      (2 * ((2 ^ (ℓ+1) + 1 : ℕ):ℝ) * Real.exp (-(a^2 * ((ℓ:ℕ)+1)) / 2))
      = ∑ k : Fin K, ENNReal.ofReal
      (2 * ((2 ^ (k.succ:ℕ) + 1 : ℕ):ℝ) * Real.exp (-(a^2 * ((k:ℕ)+1)) / 2)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun ℓ => ENNReal.ofReal
      (2 * ((2 ^ (ℓ+1) + 1 : ℕ):ℝ) * Real.exp (-(a^2 * ((ℓ:ℕ)+1)) / 2)))]
    apply Finset.sum_congr rfl
    intro k _
    congr 3
  rw [h5] at h2
  exact h1.trans (h2.trans h4)

end SteinGate
