/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The full pushforward law: restricting the Poisson process to `A`, across every `n` and `S`

`PoissonPointProcessRestrictCount.lean` (Part Y) closed the *count* half of the
configuration-level pushforward law for `restrictConfig A`, and `PoissonPointProcessRestrictValue.lean`
(Part Z) closed the *value* half for a single fixed pattern `S : Finset (Fin n)`. Both left
open the final reassembly: summing Part Z's per-`(n, S)` statement over every `n` and
surviving-index set `S` to get one genuine equality of measures on the whole configuration
space `PointConfig d`. This file closes that reassembly.

**The main theorem**, `map_restrictConfig_poissonProcessMeasure`: for measurable `A`,
```
Measure.map (restrictConfig A) (poissonProcessMeasure μ d)
  = poissonProcessMeasureOn (μ * p) (cvmPCond d A)
```
where `p := (cvmP d A).toNNReal` and `cvmPCond d A := p⁻¹ • (cvmP d).restrict A` is the genuine
conditional (`Uniform(A)`) probability measure. `poissonProcessMeasureOn` (new) generalizes
`poissonProcessMeasure` to an arbitrary base measure `ν` in place of the hardcoded `cvmP d` — the
same "`N ~ Poisson(μ)`, then `N` iid `ν`-distributed points" construction, just parametrized.
This is the honest, fully general statement of van Lieshout (2010) Example 16.2's thinning
theorem at the level of genuine point-process measures (not scalar count identities):
restricting a rate-`μ` Poisson process of `Uniform([0,1]^d)` points to a sub-region `A` gives
a rate-`μ·P(A)` Poisson process of `Uniform(A)` points.

**How it is proved.** Three structural pieces, on top of Part Z's per-pattern result:

1. `map_restrictConfig_sigmaMk_eq_finsum`: for a *fixed* `n`, restricting `n` iid `cvmP d` draws
   and pushing forward under `restrictConfig A ∘ Sigma.mk n` gives an explicit **finite** sum
   over `k = 0, …, n` of Part Z's per-pattern measures, weighted by the binomial count
   `n.choose k` — reusing Part Z's `map_reindex_restrict_pi_pattern` termwise and Y1-style
   pattern-partition bookkeeping (`pattern_partition`/`pattern_disjoint`/`pattern_measurable`,
   restated here since Part X's own pattern helpers are private to that file), then regrouping
   the `2^n`-term sum over *all* subsets `S : Finset (Fin n)` by cardinality
   (`sum_subsets_eq_sum_card`, a clean standalone combinatorial fact: summing a
   cardinality-only-dependent function over every subset of `Fin n` is the same as summing
   `n.choose k` copies of its value at each `k`).
2. Three general, index-free facts about `Measure.sum` — `sum_smul_const` (a common measure
   scaled by a varying weight sums to `(tsum of the weights) • that measure`), `sum_sum_comm`
   (swapping the order of a `Measure.sum` of `Measure.sum`s, via `ENNReal.tsum_comm`'s
   unconditional Fubini for nonnegative series), and `sum_eq_finset_sum_of_support` (a
   `Measure.sum` supported on finitely many nonzero terms equals the ordinary `Finset.sum`) —
   used together to push `poissonProcessMeasure`'s own outer sum over `n` through (1)'s finite
   `k`-sum, swap the (now double) sum so `k` is outermost, and collapse the resulting
   per-`k` sum over `n` into a single `tsum`-weighted scalar times a single measure.
3. The resulting per-`k` scalar tsum — `Σ'ₙ Po(μ){n}·C(n,k)·(cvmP d Aᶜ)^{n-k}` — is identified
   with `Po(μp){k}` by reinserting the missing `p^k` factor via `pi_const_smul` (a genuine
   fact: `Measure.pi` of `k` copies of a coordinatewise-scaled measure is `c^k` times
   `Measure.pi` of the unscaled copies) applied to the identity `(cvmP d).restrict A = p •
   cvmPCond d A` (`cvmP_restrict_eq_smul_cond`, holding unconditionally including at `p = 0` via
   `ℝ≥0`'s junk-value convention for `0⁻¹`), then bridging the resulting ENNReal tsum to Part
   V's real-valued `poisson_thinning_hasSum` exactly as Part Y's own count-level proof did.

No case split on `p = 0` or `p = 1` is needed anywhere: every fact above (`cvmP_restrict_eq_smul_cond`,
`pi_const_smul`, the `ENNReal` bookkeeping) is proved uniformly for all `p ∈ [0, 1]`, using
`ℝ≥0`'s `0⁻¹ = 0` convention and `ENNReal`'s `⊤ * 0 = 0`/`0 * ⊤ = 0` conventions to make the
degenerate cases fall out automatically rather than requiring separate handling.

Verified sorry-free: `#print axioms` on `map_restrictConfig_poissonProcessMeasure` reports only
`[propext, Classical.choice, Quot.sound]`. Builds clean (no new failures beyond the
pre-existing, unrelated `lean/SteinGate/Entropy.lean`).

**What this file does NOT do.** General Polish-space point-process theory (arbitrary point
processes, void probabilities, Campbell measures) remains out of scope, as it has been
throughout this project — the construction here is specific to the bounded region `[0,1]^d`
this whole codebase already works over via `cvmP d`. This closes Parts V–Z's thread on the
CSR/Poisson-thinning bridge in full.
-/
import Mathlib
import SteinGate.CvM.PoissonPointProcessRestrictValue
import SteinGate.CvM.PoissonThinning

namespace SteinGate

open MeasureTheory Function ProbabilityTheory
open scoped Classical NNReal ENNReal Nat

/-! ## Regrouping a sum over all subsets of `Fin n` by cardinality -/

/-- **Summing a cardinality-only-dependent function over every subset of `Fin n`** equals
summing `n.choose k` copies of its value at each `k = 0, …, n` — the combinatorial fact
powering the "regroup the `2^n`-term pattern sum by `|S|`" step below. Proved by partitioning
`Finset (Fin n)`'s own `univ` (all `2^n` subsets) into the `n + 1` cardinality classes
(`Finset.univ.powersetCard k`), via `Finset.sum_biUnion`. -/
theorem sum_subsets_eq_sum_card {n : ℕ} {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ S : Finset (Fin n), g S.card = ∑ k ∈ Finset.range (n + 1), (n.choose k) • g k := by
  have hpart : (Finset.univ : Finset (Finset (Fin n)))
      = (Finset.range (n + 1)).biUnion (fun k => Finset.univ.powersetCard k) := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      true_iff]
    have hSle : S.card ≤ n := by
      have := Finset.card_le_card (Finset.subset_univ S)
      simpa using this
    exact ⟨S.card, by omega, Finset.subset_univ S, rfl⟩
  rw [hpart, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_congr rfl (g := fun S => g k) (fun S hS =>
      by rw [(Finset.mem_powersetCard.mp hS).2]), Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  · intro k _ k' _ hkk'
    simp only [Finset.disjoint_left]
    intro S hSk hSk'
    apply hkk'
    rw [← (Finset.mem_powersetCard.mp hSk).2, ← (Finset.mem_powersetCard.mp hSk').2]

/-! ## The patterns partition the whole space (restated from Part Y/X, whose own helpers are
private to those files) -/

theorem pattern_partition {d n : ℕ} (A : Set (Fin d → ℝ)) :
    (Set.univ : Set (Fin n → Fin d → ℝ)) =
      ⋃ S : Finset (Fin n), {x : Fin n → Fin d → ℝ | ∀ i, x i ∈ A ↔ i ∈ S} := by
  ext x
  simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
  exact ⟨Finset.univ.filter (fun i => x i ∈ A), fun i => by simp⟩

theorem pattern_disjoint {d n : ℕ} (A : Set (Fin d → ℝ)) :
    Pairwise (Disjoint on fun S : Finset (Fin n) =>
      {x : Fin n → Fin d → ℝ | ∀ i, x i ∈ A ↔ i ∈ S}) := by
  intro S S' hSS'
  simp only [Set.disjoint_left, Set.mem_ofPred_eq]
  intro x hxS hxS'
  apply hSS'
  ext i
  rw [← hxS i, ← hxS' i]

theorem pattern_measurable {d n : ℕ} {A : Set (Fin d → ℝ)} (hA : MeasurableSet A)
    (S : Finset (Fin n)) :
    MeasurableSet {x : Fin n → Fin d → ℝ | ∀ i, x i ∈ A ↔ i ∈ S} := by
  have hset_eq : {x : Fin n → Fin d → ℝ | ∀ i, x i ∈ A ↔ i ∈ S}
      = Set.univ.pi (fun i => if i ∈ S then A else Aᶜ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h i
      by_cases hiS : i ∈ S <;> simp [hiS, (h i)]
    · intro h i
      have hi := h i
      by_cases hiS : i ∈ S <;> simp [hiS] at hi ⊢ <;> tauto
  rw [hset_eq]
  exact MeasurableSet.univ_pi (fun i => by by_cases hiS : i ∈ S <;> simp [hiS, hA, hA.compl])

/-- `Measure.pi (fun _ ↦ cvmP d)` decomposes as the sum of its restrictions to each pattern-`S`
event, over *every* `S : Finset (Fin n)` (not just a fixed cardinality) — `Measure.restrict_iUnion`
applied to the pattern partition. -/
theorem pi_cvmP_eq_sum_pattern {d n : ℕ} {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    Measure.pi (fun _ : Fin n => cvmP d)
      = Measure.sum (fun S : Finset (Fin n) =>
          (Measure.pi (fun _ : Fin n => cvmP d)).restrict
            {x : Fin n → Fin d → ℝ | ∀ i, x i ∈ A ↔ i ∈ S}) := by
  conv_lhs => rw [← Measure.restrict_univ (μ := Measure.pi (fun _ : Fin n => cvmP d))]
  rw [pattern_partition A]
  exact Measure.restrict_iUnion (pattern_disjoint A) (pattern_measurable hA)

/-- On the pattern-`S` event, `restrictConfig A`'s own per-pattern recipe (Part X) coincides
with `Sigma.mk S.card ∘ reindexOn S rfl` — the fixed-`S` reindexing map Part Z's
`map_reindex_restrict_pi_pattern` is stated about. Proved by unfolding `restrictConfig`
transparently (its internal helpers `patternIndices`/`pointPattern` are `private` to Part X's
file — inaccessible by name here, but still definitionally transparent to `show`/`rfl`). -/
theorem restrictConfig_eqOn_pattern {d n : ℕ} (A : Set (Fin d → ℝ)) (S : Finset (Fin n)) :
    ∀ x ∈ {x : Fin n → Fin d → ℝ | ∀ i, x i ∈ A ↔ i ∈ S},
      restrictConfig A ⟨n, x⟩ = Sigma.mk S.card (reindexOn S rfl x) := by
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  have hpat : Finset.univ.filter (fun i => x i ∈ A) = S := by
    ext i; simp [hx i]
  show (⟨(Finset.univ.filter (fun i => decide (x i ∈ A) = true)).card,
      fun j => x ((Finset.univ.filter (fun i => decide (x i ∈ A) = true)).orderEmbOfFin rfl j)⟩ :
      PointConfig d)
    = Sigma.mk S.card (reindexOn S rfl x)
  have hpat' : Finset.univ.filter (fun i => decide (x i ∈ A) = true) = S := by
    rw [← hpat]; congr 1; funext i; simp
  rw [hpat']
  rfl

theorem measurable_reindexOn (d : ℕ) {n k : ℕ} (S : Finset (Fin n)) (hScard : S.card = k) :
    Measurable (reindexOn (d := d) S hScard) :=
  Measurable.of_eval (fun j => measurable_pi_apply _)

/-! ## The fixed-`n` pushforward law, as a finite sum over all patterns -/

/-- **For a fixed `n`**, restricting `n` iid `cvmP d` draws and pushing forward under
`restrictConfig A ∘ Sigma.mk n` gives the sum, over *every* `S : Finset (Fin n)`, of Part Z's
per-pattern measure. Reuses `map_reindex_restrict_pi_pattern` termwise (matching
`restrictConfig`'s action on each pattern via `restrictConfig_eqOn_pattern`). -/
theorem map_restrictConfig_sigmaMk_eq_sum {d n : ℕ} {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    Measure.map (restrictConfig A ∘ Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) n)
        (Measure.pi (fun _ : Fin n => cvmP d))
      = Measure.sum (fun S : Finset (Fin n) =>
          (cvmP d Aᶜ) ^ (n - S.card) • Measure.map (Sigma.mk S.card)
            (Measure.pi (fun _ : Fin S.card => (cvmP d).restrict A))) := by
  have hmeasf : Measurable
      (restrictConfig A ∘ Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) n) :=
    (measurable_restrictConfig hA).comp (measurable_sigmaMk n)
  rw [pi_cvmP_eq_sum_pattern hA, Measure.map_sum hmeasf.aemeasurable]
  congr 1
  funext S
  have heq : (restrictConfig A ∘ Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) n)
      =ᵐ[(Measure.pi (fun _ : Fin n => cvmP d)).restrict
          {x : Fin n → Fin d → ℝ | ∀ i, x i ∈ A ↔ i ∈ S}]
      (Sigma.mk S.card ∘ reindexOn S rfl) := by
    exact (ae_restrict_iff' (pattern_measurable hA S)).mpr
      (Filter.Eventually.of_forall (fun x hx => restrictConfig_eqOn_pattern A S x hx))
  rw [Measure.map_congr heq,
    ← Measure.map_map (measurable_sigmaMk S.card) (measurable_reindexOn d S rfl),
    map_reindex_restrict_pi_pattern S rfl hA, Measure.map_smul _ (measurable_sigmaMk S.card).aemeasurable]

/-- **Regrouping the `2^n`-term pattern sum by cardinality**: `map_restrictConfig_sigmaMk_eq_sum`
restated as an explicit *finite* sum over `k = 0, …, n`, weighted by the binomial count
`n.choose k` (`sum_subsets_eq_sum_card`, since Part Z's per-pattern measure only depends on
`S` through `S.card`). -/
theorem map_restrictConfig_sigmaMk_eq_finsum {d n : ℕ} {A : Set (Fin d → ℝ)}
    (hA : MeasurableSet A) :
    Measure.map (restrictConfig A ∘ Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) n)
        (Measure.pi (fun _ : Fin n => cvmP d))
      = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ≥0∞) •
          ((cvmP d Aᶜ) ^ (n - k) • Measure.map (Sigma.mk k)
            (Measure.pi (fun _ : Fin k => (cvmP d).restrict A))) := by
  rw [map_restrictConfig_sigmaMk_eq_sum hA, Measure.sum_fintype,
    sum_subsets_eq_sum_card (fun k => (cvmP d Aᶜ) ^ (n - k) • Measure.map (Sigma.mk k)
      (Measure.pi (fun _ : Fin k => (cvmP d).restrict A)))]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.cast_smul_eq_nsmul]

/-! ## The conditional (`Uniform(A)`) measure -/

/-- **The genuine `Uniform(A)` probability measure**, obtained from `cvmP d` by restricting to
`A` and renormalizing. Well-defined even when `(cvmP d) A = 0` — `ℝ≥0`'s `0⁻¹ = 0` convention
makes `cvmPCond d A` the zero measure in that degenerate case, matching (rather than requiring
a separate case split from) everything downstream. -/
noncomputable def cvmPCond (d : ℕ) (A : Set (Fin d → ℝ)) : Measure (Fin d → ℝ) :=
  ((cvmP d A).toNNReal)⁻¹ • (cvmP d).restrict A

/-- **The un-renormalization identity**, holding unconditionally (including at `p = 0`, via
`Measure.restrict_eq_zero` and the `0⁻¹ = 0` convention — no case split needed at the call
site). -/
theorem cvmP_restrict_eq_smul_cond (d : ℕ) (A : Set (Fin d → ℝ)) :
    (cvmP d).restrict A = ((cvmP d A).toNNReal : ℝ≥0) • cvmPCond d A := by
  unfold cvmPCond
  rw [smul_smul]
  by_cases hp : (cvmP d A).toNNReal = 0
  · rw [hp]
    simp only [zero_mul, zero_smul]
    have hne : cvmP d A ≠ ⊤ := (measure_lt_top _ _).ne
    rw [ENNReal.toNNReal_eq_zero_iff, or_iff_left hne] at hp
    exact Measure.restrict_eq_zero.mpr hp
  · rw [mul_inv_cancel₀ hp, one_smul]

instance instSigmaFiniteCvmPCond (d : ℕ) (A : Set (Fin d → ℝ)) : SigmaFinite (cvmPCond d A) := by
  unfold cvmPCond
  infer_instance

/-! ## General facts about `Measure.pi` and `Measure.sum` -/

/-- **`Measure.pi` of `k` copies of a coordinatewise-scaled measure is `c^k` times
`Measure.pi` of the unscaled copies.** The general fact behind re-inserting the missing `p^k`
factor when identifying the raw `(cvmP d).restrict A`-indexed product with the genuinely
normalized `Uniform(A)`-indexed one. -/
theorem pi_const_smul {X : Type*} [MeasurableSpace X] (c : ℝ≥0) (ν : Measure X)
    [SigmaFinite ν] (k : ℕ) :
    Measure.pi (fun _ : Fin k => c • ν) = (c : ℝ≥0∞) ^ k • Measure.pi (fun _ : Fin k => ν) := by
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp_rw [Measure.coe_nnreal_smul_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **A common measure scaled by a varying weight sums to `(tsum of the weights) •` that
measure.** -/
theorem sum_smul_const {ι : Type*} [Countable ι] {X : Type*} [MeasurableSpace X]
    (c : ι → ℝ≥0∞) (ρ : Measure X) :
    Measure.sum (fun i => c i • ρ) = (∑' i, c i) • ρ := by
  apply Measure.ext
  intro s _
  rw [Measure.sum_apply _ (by assumption), Measure.smul_apply, smul_eq_mul]
  simp_rw [Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.tsum_mul_right]

/-- **Swapping the order of a `Measure.sum` of `Measure.sum`s** — `ENNReal.tsum_comm`'s
unconditional Fubini for nonnegative series, lifted from scalars to measures via
`Measure.sum_apply`. -/
theorem sum_sum_comm {ι κ : Type*} [Countable ι] [Countable κ] {X : Type*} [MeasurableSpace X]
    (h : ι → κ → Measure X) :
    Measure.sum (fun i => Measure.sum (fun k => h i k))
      = Measure.sum (fun k => Measure.sum (fun i => h i k)) := by
  apply Measure.ext
  intro s _
  rw [Measure.sum_apply _ (by assumption), Measure.sum_apply _ (by assumption)]
  simp_rw [Measure.sum_apply _ (by assumption)]
  exact ENNReal.tsum_comm

/-- **A `Measure.sum` supported on finitely many nonzero terms equals the ordinary
`Finset.sum`.** -/
theorem sum_eq_finset_sum_of_support {X : Type*} [MeasurableSpace X] (m : ℕ → Measure X)
    (F : Finset ℕ) (hF : ∀ i ∉ F, m i = 0) :
    Measure.sum m = ∑ i ∈ F, m i := by
  apply Measure.ext
  intro s _
  rw [Measure.sum_apply _ (by assumption), Measure.finsetSum_apply]
  apply tsum_eq_sum
  intro i hi
  rw [hF i hi]
  simp

/-! ## The genuine Poisson process on an arbitrary base measure -/

/-- **`poissonProcessMeasure`, generalized to an arbitrary base measure `ν`** in place of the
hardcoded `cvmP d`: `N ~ Poisson(μ)`, then `N` iid `ν`-distributed points. -/
noncomputable def poissonProcessMeasureOn {d : ℕ} (μ : ℝ≥0) (ν : Measure (Fin d → ℝ))
    [SigmaFinite ν] : Measure (PointConfig d) :=
  Measure.sum (fun n => Po(μ) {n} •
    Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) n) (Measure.pi (fun _ : Fin n => ν)))

theorem poissonProcessMeasure_eq_on (μ : ℝ≥0) (d : ℕ) :
    poissonProcessMeasure μ d = poissonProcessMeasureOn μ (cvmP d) := by
  unfold poissonProcessMeasure poissonProcessMeasureOn
  congr 1
  funext n
  rw [poissonMeasure_singleton]

/-! ## The full pushforward law -/

/-- **The full configuration-level pushforward law**: restricting a rate-`μ` Poisson process of
iid `Uniform([0,1]^d)` points to a sub-region `A` gives a genuine rate-`μ·P(A)` Poisson process
of iid `Uniform(A)` points — van Lieshout (2010) Example 16.2's thinning theorem, at the level
of actual point-process measures rather than scalar count identities. Assembled from Part Z's
per-pattern law, `map_restrictConfig_sigmaMk_eq_finsum`'s per-`n` finite sum, the three general
`Measure.sum` facts above (reorganizing the double sum over `n` and `k` so `k` is outermost),
and the `pi_const_smul`/`cvmP_restrict_eq_smul_cond`/`poisson_thinning_hasSum` chain identifying
each resulting per-`k` scalar as `Po(μ·p) {k}`. -/
theorem map_restrictConfig_poissonProcessMeasure (μ : ℝ≥0) {d : ℕ} {A : Set (Fin d → ℝ)}
    (hA : MeasurableSet A) :
    Measure.map (restrictConfig A) (poissonProcessMeasure μ d)
      = poissonProcessMeasureOn (μ * (cvmP d A).toNNReal) (cvmPCond d A) := by
  set p : ℝ≥0 := (cvmP d A).toNNReal with hp_def
  have hpA_ne_top : (cvmP d) A ≠ ⊤ := (measure_lt_top _ _).ne
  have hpA : (cvmP d) A = (p : ℝ≥0∞) := (ENNReal.coe_toNNReal hpA_ne_top).symm
  have hp_le : (p : ℝ) ≤ 1 := by
    have h1 : (cvmP d) A ≤ 1 := prob_le_one
    rw [hpA] at h1
    exact_mod_cast h1
  have hpAc : (cvmP d) Aᶜ = ENNReal.ofReal (1 - (p : ℝ)) := by
    rw [measure_compl hA (measure_ne_top _ _), measure_univ, hpA,
      ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
  have hmeasf : Measurable (restrictConfig A) := measurable_restrictConfig hA
  unfold poissonProcessMeasure
  simp_rw [← poissonMeasure_singleton]
  rw [Measure.map_sum hmeasf.aemeasurable]
  have hstep1 : ∀ n : ℕ, Measure.map (restrictConfig A)
      (Po(μ) {n} • Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) n)
        (Measure.pi (fun _ : Fin n => cvmP d)))
      = ∑ k ∈ Finset.range (n + 1), (Po(μ) {n} * (n.choose k : ℝ≥0∞) * (cvmP d Aᶜ) ^ (n - k)) •
          Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) k)
            (Measure.pi (fun _ : Fin k => (cvmP d).restrict A)) := by
    intro n
    rw [Measure.map_smul _ hmeasf.aemeasurable, Measure.map_map hmeasf (measurable_sigmaMk n),
      map_restrictConfig_sigmaMk_eq_finsum hA, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_smul, smul_smul]
  rw [show (fun n : ℕ => Measure.map (restrictConfig A)
      (Po(μ) {n} • Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) n)
        (Measure.pi (fun _ : Fin n => cvmP d))))
      = (fun n : ℕ => ∑ k ∈ Finset.range (n + 1),
          (Po(μ) {n} * (n.choose k : ℝ≥0∞) * (cvmP d Aᶜ) ^ (n - k)) •
            Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) k)
              (Measure.pi (fun _ : Fin k => (cvmP d).restrict A)))
      from funext hstep1]
  have hstep2 : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1),
      (Po(μ) {n} * (n.choose k : ℝ≥0∞) * (cvmP d Aᶜ) ^ (n - k)) •
        Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) k)
          (Measure.pi (fun _ : Fin k => (cvmP d).restrict A)))
      = Measure.sum (fun k => (Po(μ) {n} * (n.choose k : ℝ≥0∞) * (cvmP d Aᶜ) ^ (n - k)) •
          Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) k)
            (Measure.pi (fun _ : Fin k => (cvmP d).restrict A))) := by
    intro n
    symm
    apply sum_eq_finset_sum_of_support
    intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt hk]
    simp
  rw [show (fun n : ℕ => ∑ k ∈ Finset.range (n + 1),
        (Po(μ) {n} * (n.choose k : ℝ≥0∞) * (cvmP d Aᶜ) ^ (n - k)) •
          Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) k)
            (Measure.pi (fun _ : Fin k => (cvmP d).restrict A)))
      = (fun n : ℕ => Measure.sum (fun k =>
          (Po(μ) {n} * (n.choose k : ℝ≥0∞) * (cvmP d Aᶜ) ^ (n - k)) •
            Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) k)
              (Measure.pi (fun _ : Fin k => (cvmP d).restrict A))))
      from funext hstep2]
  rw [sum_sum_comm]
  have hstep3 : ∀ k : ℕ, Measure.sum (fun n =>
      (Po(μ) {n} * (n.choose k : ℝ≥0∞) * (cvmP d Aᶜ) ^ (n - k)) •
        Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) k)
          (Measure.pi (fun _ : Fin k => (cvmP d).restrict A)))
      = (∑' n : ℕ, Po(μ) {n} * (n.choose k : ℝ≥0∞) * (cvmP d Aᶜ) ^ (n - k)) •
          Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) k)
            (Measure.pi (fun _ : Fin k => (cvmP d).restrict A)) :=
    fun k => sum_smul_const _ _
  rw [show (fun k : ℕ => Measure.sum (fun n =>
        (Po(μ) {n} * (n.choose k : ℝ≥0∞) * (cvmP d Aᶜ) ^ (n - k)) •
          Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) k)
            (Measure.pi (fun _ : Fin k => (cvmP d).restrict A))))
      = (fun k : ℕ => (∑' n : ℕ, Po(μ) {n} * (n.choose k : ℝ≥0∞) * (cvmP d Aᶜ) ^ (n - k)) •
          Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) k)
            (Measure.pi (fun _ : Fin k => (cvmP d).restrict A)))
      from funext hstep3]
  have hfinal : ∀ k : ℕ,
      (∑' n : ℕ, Po(μ) {n} * (n.choose k : ℝ≥0∞) * (cvmP d Aᶜ) ^ (n - k)) •
          Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) k)
            (Measure.pi (fun _ : Fin k => (cvmP d).restrict A))
      = Po(μ * p) {k} • Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) k)
          (Measure.pi (fun _ : Fin k => cvmPCond d A)) := by
    intro k
    rw [cvmP_restrict_eq_smul_cond d A, pi_const_smul, Measure.map_smul _ (measurable_sigmaMk k).aemeasurable, smul_smul]
    congr 1
    rw [← ENNReal.tsum_mul_right, ← hp_def]
    have hEq : ∀ n : ℕ, Po(μ) {n} * (n.choose k : ℝ≥0∞) * (cvmP d Aᶜ) ^ (n - k) *
        (p : ℝ≥0∞) ^ k
        = ENNReal.ofReal (Po(μ).real {n} * (n.choose k : ℝ) * (1 - (p : ℝ)) ^ (n - k) *
            (p : ℝ) ^ k) := by
      intro n
      have hPo : Po(μ) {n} = ENNReal.ofReal (Po(μ).real {n}) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      have hchoose : (n.choose k : ℝ≥0∞) = ENNReal.ofReal (n.choose k : ℝ) := by
        rw [ENNReal.ofReal_natCast]
      have hppow : (p : ℝ≥0∞) ^ k = ENNReal.ofReal ((p : ℝ) ^ k) := by
        rw [← ENNReal.ofReal_coe_nnreal (p := p), ENNReal.ofReal_pow (by positivity)]
      have hqpow : (cvmP d Aᶜ) ^ (n - k) = ENNReal.ofReal ((1 - (p : ℝ)) ^ (n - k)) := by
        rw [hpAc, ENNReal.ofReal_pow (show (0:ℝ) ≤ 1 - (p:ℝ) by linarith)]
      rw [hPo, hchoose, hqpow, hppow, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    simp_rw [hEq]
    simp_rw [show ∀ n : ℕ, Po(μ).real {n} * (n.choose k : ℝ) * (1 - (p : ℝ)) ^ (n - k) *
        (p : ℝ) ^ k
        = Po(μ).real {n} * (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)
        from fun n => by ring]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        (poisson_thinning_hasSum μ p hp_le k).summable,
      poisson_thinning μ p hp_le k]
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [show (fun k : ℕ =>
        (∑' n : ℕ, Po(μ) {n} * (n.choose k : ℝ≥0∞) * (cvmP d Aᶜ) ^ (n - k)) •
          Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) k)
            (Measure.pi (fun _ : Fin k => (cvmP d).restrict A)))
      = (fun k : ℕ => Po(μ * p) {k} •
          Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) k)
            (Measure.pi (fun _ : Fin k => cvmPCond d A)))
      from funext hfinal]
  rfl

end SteinGate
