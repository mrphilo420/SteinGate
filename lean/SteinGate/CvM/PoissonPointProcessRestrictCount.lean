/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The count pushforward law: reconnecting `PoissonThinning.lean` to the genuine measure

`PoissonPointProcessRestrict.lean` (Part X) built `restrictConfig A` and proved it
measurable, closing the structural half of "restrict the process to a sub-region `A`," but
left the actual *pushforward law* open: that restricting `poissonProcessMeasure μ d` really
does reproduce `PoissonThinning.lean`'s (Part V) scalar thinning identities as genuine facts
about this measure, not just an analogy.

**What this file closes: the count half.** `map_sigmaFst_restrictConfig_poissonProcessMeasure`
shows `Measure.map (Sigma.fst ∘ restrictConfig A) (poissonProcessMeasure μ d) = Po(μ·p)`
(`p := (cvmP d).real A`) — a literal equality of measures on `ℕ`, not a scalar pmf identity
*about* one. The route is genuinely new content, not a restatement of Part V:
`measure_filter_card_eq` computes, for `n` iid `cvmP d` draws, the exact measure of "`k` of
the `n` land in `A`" via a disjoint decomposition over which `k`-element subset of `Fin n`
is the surviving one (`Finset.powersetCard`), each piece a genuine `Measure.pi_pi` product
computation — giving the binomial probability `C(n,k)·p^k·(1-p)^{n-k}` as an actual measure
of an actual set, which Part V's `poisson_thinning_hasSum` then sums over `n` (already
proved, reused as a black box here) to recover `Po(μp)`.

**What this file does NOT do: the value half.** The *full* configuration-level pushforward
law — `Measure.map (restrictConfig A) (poissonProcessMeasure μ d) = poissonProcessMeasureOn
(μ·p) (cvmP d conditioned on A)` (the retained *values*, not just their count, are again iid
`Uniform(A)`) — is genuinely further work, sketched here rather than attempted:

1. Generalize `poissonProcessMeasure μ d` to `poissonProcessMeasureOn μ ν` for an arbitrary
   probability measure `ν` (currently hardcoded to `cvmP d`), so the "restricted" target
   measure (parametrized by the *conditional* law of `cvmP d` given `A`) is expressible at
   all.
2. The key structural fact `measure_filter_card_eq` already proves the SET-level piece of
   the needed decomposition: for each surviving-subset `S` with `|S| = k`, the event
   `{x | ∀ i, x i ∈ A ↔ i ∈ S}` has product-measure `p^k·(1-p)^{n-k}` via `Measure.pi_pi` on
   the product set `Set.univ.pi (fun i ↦ if i ∈ S then A else Aᶜ)`. What remains: pushing
   *that* measure forward under `restrictConfig A` (not just under `Sigma.fst`) requires
   identifying `Measure.pi (fun i : S ↦ (cvmP d).restrict A)` (via the coordinate
   projection `Fin n ↾ S ≃ Fin k`, `S.orderIsoOfFin`) as *itself* an iid-`Uniform(A)` sample
   of size `k`, then reassembling across all `n, S` — a genuine further construction, not a
   restatement of what is proved here.
-/
import Mathlib
import SteinGate.CvM.PoissonPointProcessRestrict
import SteinGate.CvM.PoissonThinning

namespace SteinGate

open MeasureTheory ProbabilityTheory
open scoped Classical NNReal Nat ENNReal

/-! ## The binomial measure computation -/

/-- **The measure, under `n` iid `cvmP d` draws, of "exactly `k` land in `A`".** Proved by
splitting into the disjoint union, over `k`-element subsets `S ⊆ Fin n`
(`Finset.powersetCard`), of the events "the surviving indices are exactly `S`" — each such
event is a genuine product set (`Set.univ.pi (fun i ↦ if i ∈ S then A else Aᶜ)`), so
`Measure.pi_pi` gives its measure directly as `(cvmP d A)^k · (cvmP d Aᶜ)^{n-k}`; summing the
(constant) per-piece measure over the `C(n,k)`-many subsets (`Finset.card_powersetCard`)
gives the binomial total. -/
theorem measure_filter_card_eq {d n k : ℕ} {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    (Measure.pi (fun _ : Fin n => cvmP d))
        {x : Fin n → Fin d → ℝ | (Finset.univ.filter (fun i => x i ∈ A)).card = k}
      = (n.choose k : ℝ≥0∞) * (cvmP d) A ^ k * (cvmP d) Aᶜ ^ (n - k) := by
  have hsplit : {x : Fin n → Fin d → ℝ | (Finset.univ.filter (fun i => x i ∈ A)).card = k}
      = ⋃ S ∈ Finset.univ.powersetCard k, {x : Fin n → Fin d → ℝ | ∀ i, x i ∈ A ↔ i ∈ S} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      refine ⟨Finset.univ.filter (fun i => x i ∈ A), ?_, ?_⟩
      · exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hx⟩
      · intro i; simp
    · rintro ⟨S, hS, hSx⟩
      have hSeq : Finset.univ.filter (fun i => x i ∈ A) = S := by
        ext i; simp [hSx i]
      rw [hSeq]
      exact (Finset.mem_powersetCard.mp hS).2
  have hset_eq : ∀ S : Finset (Fin n),
      {x : Fin n → Fin d → ℝ | ∀ i, x i ∈ A ↔ i ∈ S}
        = Set.univ.pi (fun i => if i ∈ S then A else Aᶜ) := by
    intro S
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h i
      by_cases hiS : i ∈ S <;> simp [hiS, (h i)]
    · intro h i
      have hi := h i
      by_cases hiS : i ∈ S <;> simp [hiS] at hi ⊢ <;> tauto
  have hmeas_piece : ∀ S : Finset (Fin n),
      (Measure.pi (fun _ : Fin n => cvmP d)) {x : Fin n → Fin d → ℝ | ∀ i, x i ∈ A ↔ i ∈ S}
        = ∏ i : Fin n, (cvmP d) (if i ∈ S then A else Aᶜ) := by
    intro S
    rw [hset_eq S, Measure.pi_pi]
  have hprod_eq : ∀ S ∈ Finset.univ.powersetCard k,
      ∏ i : Fin n, (cvmP d) (if i ∈ S then A else Aᶜ) = (cvmP d) A ^ k * (cvmP d) Aᶜ ^ (n - k) := by
    intro S hS
    obtain ⟨-, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hstep : ∀ i : Fin n,
        (cvmP d) (if i ∈ S then A else Aᶜ) = if i ∈ S then (cvmP d) A else (cvmP d) Aᶜ :=
      fun i => apply_ite (cvmP d) _ _ _
    simp_rw [hstep]
    rw [Finset.prod_ite]
    have hfilter1 : Finset.univ.filter (fun i => i ∈ S) = S := by ext i; simp
    have hfilter2 : Finset.univ.filter (fun i => ¬ i ∈ S) = Finset.univ \ S := by ext i; simp
    rw [hfilter1, hfilter2, Finset.prod_const, Finset.prod_const, hScard]
    congr 2
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hScard]
  have hdisjoint :
      Set.PairwiseDisjoint (↑((Finset.univ : Finset (Fin n)).powersetCard k))
      (fun S : Finset (Fin n) => {x : Fin n → Fin d → ℝ | ∀ i, x i ∈ A ↔ i ∈ S}) := by
    intro S _ S' _ hSS'
    simp only [Function.onFun, Set.disjoint_left, Set.mem_ofPred_eq]
    intro x hxS hxS'
    apply hSS'
    ext i
    rw [← hxS i, ← hxS' i]
  have hpiece_meas : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      MeasurableSet {x : Fin n → Fin d → ℝ | ∀ i, x i ∈ A ↔ i ∈ S} := by
    intro S _
    rw [hset_eq S]
    exact MeasurableSet.univ_pi
      (fun i => by by_cases hiS : i ∈ S <;> simp [hiS, hA, hA.compl])
  rw [hsplit, measure_biUnion_finset hdisjoint hpiece_meas]
  simp_rw [hmeas_piece]
  rw [Finset.sum_congr rfl hprod_eq, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-! ## The count-level pushforward law -/

/-- **The count of the restricted configuration, pushed forward, is exactly `Poisson(μ·p)`**
(`p := (cvmP d A).toNNReal`) — a literal equality of measures on `ℕ`, reconnecting
`PoissonThinning.lean`'s (Part V) scalar `poisson_thinning_hasSum` identity to the genuine
`poissonProcessMeasure`/`restrictConfig` construction (Parts W–X). -/
theorem map_sigmaFst_restrictConfig_poissonProcessMeasure (μ : ℝ≥0) {d : ℕ}
    {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    Measure.map (Sigma.fst ∘ restrictConfig A) (poissonProcessMeasure μ d)
      = Po(μ * ((cvmP d) A).toNNReal) := by
  set p : ℝ≥0 := ((cvmP d) A).toNNReal with hp_def
  have hpA_ne_top : (cvmP d) A ≠ ⊤ := (measure_lt_top _ _).ne
  have hpA : (cvmP d) A = (p : ℝ≥0∞) := (ENNReal.coe_toNNReal hpA_ne_top).symm
  have hp_le : (p : ℝ) ≤ 1 := by
    have h1 : (cvmP d) A ≤ 1 := prob_le_one
    rw [hpA] at h1
    exact_mod_cast h1
  have hpAc : (cvmP d) Aᶜ = ENNReal.ofReal (1 - (p : ℝ)) := by
    rw [measure_compl hA (measure_ne_top _ _), measure_univ, hpA,
      ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
  apply Measure.ext_of_singleton
  intro k
  have hmeasf : Measurable (Sigma.fst ∘ restrictConfig A : PointConfig d → ℕ) :=
    measurable_sigmaFst.comp (measurable_restrictConfig hA)
  rw [Measure.map_apply hmeasf (measurableSet_singleton k)]
  unfold poissonProcessMeasure
  rw [Measure.sum_apply _ (hmeasf (measurableSet_singleton k))]
  have hterm : ∀ n : ℕ,
      ((ENNReal.ofReal (Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / n !)) •
          (Measure.map (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) n)
            (Measure.pi (fun _ : Fin n => cvmP d))))
          ((Sigma.fst ∘ restrictConfig A) ⁻¹' ({k} : Set ℕ))
        = ENNReal.ofReal (Po(μ).real {n} * (n.choose k : ℝ) * (p : ℝ) ^ k *
            (1 - (p : ℝ)) ^ (n - k)) := by
    intro n
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_sigmaMk n) ((measurableSet_singleton k).preimage hmeasf)]
    have hset : (Sigma.mk (β := fun n => Fin n → (Fin d → ℝ)) n) ⁻¹'
        ((Sigma.fst ∘ restrictConfig A) ⁻¹' ({k} : Set ℕ))
        = {x : Fin n → Fin d → ℝ | (Finset.univ.filter (fun i => x i ∈ A)).card = k} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Function.comp_apply]
      rw [sigmaFst_restrictConfig]
    rw [hset, measure_filter_card_eq hA, hpA, hpAc, poissonMeasure_real_singleton]
    have hchoose : (n.choose k : ℝ≥0∞) = ENNReal.ofReal (n.choose k : ℝ) := by
      rw [ENNReal.ofReal_natCast]
    have hppow : (p : ℝ≥0∞) ^ k = ENNReal.ofReal ((p : ℝ) ^ k) := by
      rw [← ENNReal.ofReal_coe_nnreal (p := p), ENNReal.ofReal_pow (by positivity)]
    have hqpow : (ENNReal.ofReal (1 - (p : ℝ))) ^ (n - k) = ENNReal.ofReal ((1 - (p : ℝ)) ^ (n - k)) :=
      (ENNReal.ofReal_pow (show (0:ℝ) ≤ 1 - (p:ℝ) by linarith) (n - k)).symm
    rw [hchoose, hppow, hqpow, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (poisson_thinning_hasSum μ p hp_le k).summable,
    poisson_thinning μ p hp_le k]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

end SteinGate
