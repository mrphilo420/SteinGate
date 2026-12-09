/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-MASSART-M2D: the bit filtration and the forward martingale process

**Source.** J.-Y. Le Boudec, *An Elementary Proof of the Dvoretzky–Kiefer–Wolfowitz–Massart
Inequality*, arXiv:2607.04387 (2026), §2.2–2.3; H. W. J. Reeve, *A short proof of the
Dvoretzky–Kiefer–Wolfowitz–Massart inequality*, arXiv:2403.16651 (2024). The theorem is
Massart (1990).

**What this file does.** It packages the atom ratio of `MassartAtom.lean` into the joint
indicator filtration. The bit map `massartBits n ε k U = (j, i) ↦ (u_j < U_i)` generates the
level-`k` atom partition; `massartFiltration n ε K` is the increasing family of sigma-algebras
it generates, held constant after level `K`. The process is

`massartM n ε λ K k U = ∏ i, (1 + λ/(1-u_{min k K}))^{1{u_{min k K} < U_i}}`,

with the constant floored at zero so the process is pointwise nonnegative on all of `ℝ^n`
(the floor is inactive on `[0,1]^n`, which carries the whole measure).

**Roadmap.**
- ✔ `massartBits` — the joint bit map
- ✔ `massartBitSpace_pi_eq_top` — the bit space is finite, so its product Borel structure is `⊤`
- ✔ `comap_massartBits_mono` — the filtration is increasing
- ✔ `massartFiltration` — the Filtration structure at `m₀ = MeasurableSpace.pi`
- ✔ `massartM` — the multiplicative process, nonneg and bounded
- ✔ `massartM_stronglyMeasurable`, `massartM_integrable` — adapted and integrable
- ⏳ the a.e. support of the product uniform measure on `[0,1]^n`
- ⏳ `∫_s M_{k+1} = ∫_s M_k` on `𝒢_k`-measurable sets
- ⏳ `Martingale` and Doob's maximal inequality
-/
import SteinGate.MassartMartingale.MassartAtom

namespace SteinGate
open MeasureTheory ProbabilityTheory



noncomputable def massartBits (n : ℕ) (ε : ℝ) (k : ℕ) (U : Fin n → ℝ) :
    Fin (k + 1) → Fin n → Bool :=
  fun j i => massartU n ε j < U i

lemma massartBitSpace_pi_eq_top (n k : ℕ) :
    (MeasurableSpace.pi : MeasurableSpace (Fin (k + 1) → Fin n → Bool)) = ⊤ := by
  rw [eq_top_iff]
  intro s _
  exact Set.Finite.measurableSet (Set.toFinite s)

lemma massartBits_succ (n : ℕ) (ε : ℝ) (k : ℕ) (U : Fin n → ℝ) :
    massartBits n ε k U =
      fun j => massartBits n ε (k + 1) U (Fin.castLE (Nat.le_succ (k+1)) j) := by
  funext j i
  simp [massartBits, massartU]

lemma massartBitVector_measurable (n : ℕ) (ε : ℝ) (k : ℕ)
    (ι : Fin (k + 1) → Fin n → Bool) :
    MeasurableSet[MeasurableSpace.pi] {U : Fin n → ℝ | massartBits n ε k U = ι} := by
  have h : {U : Fin n → ℝ | massartBits n ε k U = ι} =
      ⋂ j : Fin (k+1), ⋂ i : Fin n,
        {U : Fin n → ℝ | massartBits n ε k U j i = ι j i} := by
    ext U
    simp [Set.mem_iInter, funext_iff]
  rw [h]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_
  by_cases hι : ι j i = true
  · have hset : {U : Fin n → ℝ | massartBits n ε k U j i = ι j i} =
        {U : Fin n → ℝ | massartU n ε j < U i} := by
      ext U
      simp [massartBits, hι]
    rw [hset]
    exact measurableSet_lt measurable_const (measurable_pi_apply i)
  · have hset : {U : Fin n → ℝ | massartBits n ε k U j i = ι j i} =
        {U : Fin n → ℝ | U i ≤ massartU n ε j} := by
      ext U
      simp [massartBits, hι]
    rw [hset]
    exact measurableSet_le (measurable_pi_apply i) measurable_const

lemma comap_massartBits_le (n : ℕ) (ε : ℝ) (k : ℕ) :
    MeasurableSpace.comap (massartBits n ε k) ⊤ ≤ MeasurableSpace.pi := by
  classical
  intro s hs
  obtain ⟨t, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  have h : (massartBits n ε k) ⁻¹' t =
      ⋃ ι ∈ Finset.univ.filter (fun ι : Fin (k+1) → Fin n → Bool => ι ∈ t),
        (massartBits n ε k) ⁻¹' {ι} := by
    ext U
    simp [Set.mem_preimage, Set.mem_iUnion, eq_comm]
  rw [h]
  exact Finset.measurableSet_biUnion _ fun ι _ => massartBitVector_measurable n ε k ι

lemma comap_massartBits_succ_le (n : ℕ) (ε : ℝ) (k : ℕ) :
    MeasurableSpace.comap (massartBits n ε k) ⊤ ≤
      MeasurableSpace.comap (massartBits n ε (k + 1)) ⊤ := by
  have h : massartBits n ε k =
      (fun ι : Fin (k + 2) → Fin n → Bool =>
        fun j : Fin (k + 1) => ι (Fin.castLE (Nat.le_succ (k+1)) j)) ∘ massartBits n ε (k + 1) := by
    funext U j i
    simp [massartBits, massartU]
  rw [h, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono le_top

lemma comap_massartBits_mono {n : ℕ} {ε : ℝ} {k k' : ℕ} (h : k ≤ k') :
    MeasurableSpace.comap (massartBits n ε k) ⊤ ≤
      MeasurableSpace.comap (massartBits n ε k') ⊤ := by
  induction h with
  | refl => exact le_rfl
  | @step b _ ih => exact le_trans ih (comap_massartBits_succ_le n ε b)

noncomputable def massartFiltration (n : ℕ) (ε : ℝ) (K : ℕ) :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (Fin n → ℝ)) where
  seq k := MeasurableSpace.comap (massartBits n ε (min k K)) ⊤
  mono' _ _ hij := comap_massartBits_mono (min_le_min hij le_rfl)
  le' k := comap_massartBits_le n ε (min k K)

noncomputable def massartM (n : ℕ) (ε lam : ℝ) (K k : ℕ) (U : Fin n → ℝ) : ℝ :=
  ∏ i, (max (1 + lam / (1 - massartU n ε (min k K))) 0) ^
    (if massartU n ε (min k K) < U i then 1 else 0)

lemma massartM_nonneg (n : ℕ) (ε lam : ℝ) (K k : ℕ) (U : Fin n → ℝ) :
    0 ≤ massartM n ε lam K k U := by
  unfold massartM
  exact Finset.prod_nonneg fun i _ => pow_nonneg (le_max_right _ _) _

lemma massartM_le (n : ℕ) (ε lam : ℝ) (K k : ℕ) (U : Fin n → ℝ) :
    massartM n ε lam K k U ≤ (max (1 + lam / (1 - massartU n ε (min k K))) 1) ^ n := by
  unfold massartM
  calc ∏ i, (max (1 + lam / (1 - massartU n ε (min k K))) 0) ^
        (if massartU n ε (min k K) < U i then 1 else 0)
      ≤ ∏ _i : Fin n, (max (1 + lam / (1 - massartU n ε (min k K))) 1) := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact pow_nonneg (le_max_right _ _) _
        · intro i _
          by_cases h : massartU n ε (min k K) < U i
          · rw [if_pos h, pow_one]
            exact max_le (le_max_left _ _)
              (le_trans zero_le_one (le_max_right _ _))
          · rw [if_neg h, pow_zero]
            exact le_max_right _ _
    _ = (max (1 + lam / (1 - massartU n ε (min k K))) 1) ^ n := by
        simp [Finset.prod_const]

lemma massartBitSet_measurable (n : ℕ) (ε : ℝ) (j : ℕ) (i : Fin n) :
    MeasurableSet[MeasurableSpace.comap (massartBits n ε j) ⊤]
      {U : Fin n → ℝ | massartU n ε j < U i} := by
  have hset : {U : Fin n → ℝ | massartU n ε j < U i} =
      (massartBits n ε j) ⁻¹' {ι : Fin (j + 1) → Fin n → Bool |
        ι ⟨j, Nat.lt_succ_self j⟩ i = true} := by
    ext U
    simp only [Set.mem_setOf_eq, Set.mem_preimage, massartBits, massartU]
    exact decide_eq_true_iff.symm
  rw [hset]
  exact MeasurableSpace.measurableSet_comap.2 ⟨_, trivial, rfl⟩

lemma massartM_measurable (n : ℕ) (ε lam : ℝ) (K k : ℕ) :
    Measurable[MeasurableSpace.comap (massartBits n ε (min k K)) ⊤] (massartM n ε lam K k) := by
  unfold massartM
  apply Finset.measurable_prod
  intro i _
  have hp : MeasurableSet[MeasurableSpace.comap (massartBits n ε (min k K)) ⊤]
      {U : Fin n → ℝ | massartU n ε (min k K) < U i} := massartBitSet_measurable n ε (min k K) i
  have h1 : Measurable[MeasurableSpace.comap (massartBits n ε (min k K)) ⊤]
      (fun U : Fin n → ℝ => if massartU n ε (min k K) < U i then (1:ℕ) else 0) :=
    Measurable.ite hp measurable_const measurable_const
  have h2 : Measurable (fun m : ℕ => (max (1 + lam / (1 - massartU n ε (min k K))) 0) ^ m) :=
    measurable_of_countable _
  exact h2.comp h1

lemma massartM_stronglyMeasurable (n : ℕ) (ε lam : ℝ) (K k : ℕ) :
    StronglyMeasurable[MeasurableSpace.comap (massartBits n ε (min k K)) ⊤] (massartM n ε lam K k) :=
  (massartM_measurable n ε lam K k).stronglyMeasurable

lemma massartM_integrable (n : ℕ) (ε lam : ℝ) (K k : ℕ) :
    Integrable (massartM n ε lam K k)
      (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)) := by
  refine Integrable.of_bound
    ((massartM_measurable n ε lam K k).mono (comap_massartBits_le n ε (min k K)) le_rfl).aestronglyMeasurable
    ((max (1 + lam / (1 - massartU n ε (min k K))) 1) ^ n) ?_
  filter_upwards with U
  rw [Real.norm_of_nonneg (massartM_nonneg n ε lam K k U)]
  exact massartM_le n ε lam K k U

end SteinGate
