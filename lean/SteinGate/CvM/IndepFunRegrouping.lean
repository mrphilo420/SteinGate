/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Regrouping two independent, internally-independent pairs

`BivariateIndependenceCvMNull.lean`'s 2026-07-18 note flagged a genuine gap: reconciling that
file's `IndepFun`-between-whole-processes hypothesis with the standard "iid pairs, each
internally independent" model needs a **regrouping lemma** — two independent pairs, each
itself internally independent, recombine into independence of their "diagonal" components.
Concretely: if `(A,B) ⟂ (C,D)` (as pairs) and `A ⟂ B`, `C ⟂ D` (within each pair), then
`(A,C) ⟂ (B,D)` — the cross-recombination this project's bivariate independence work needs
(applied per sample-pair `a, k`), scoped down to exactly the 4-variable case actually needed
rather than the general `n`-ary family version (which mathlib does not have ready-made,
confirmed by search).

**Why this isn't free.** `A ⟂ C` and `B ⟂ D` individually *do* follow immediately from
`(A,B) ⟂ (C,D)` via `IndepFun.comp` with the coordinate projections — but the *joint* fact
`(A,C) ⟂ (B,D)` is not a formal consequence of separable compositions the way
`IndepFun.integral_comp_mul_comp` needs, since `(A,C)` mixes one coordinate from each original
pair. The genuine content is a **π-system argument**: rectangles `B₁ ×ˢ B₂` generate the
product Borel σ-algebra (`generateFrom_prod`) and form a π-system (`isPiSystem_prod`), so
`IndepSets.indep'` reduces showing `(A,C) ⟂ (B,D)` to checking the *rectangle* case — and on
rectangles, the desired factorization is a direct four-line computation combining `(A,B) ⟂
(C,D)` (applied at a rectangle) with `A ⟂ B`, `C ⟂ D` (the within-pair nulls) and the derived
marginal facts `A ⟂ C`, `B ⟂ D`.

## Main result

* `indepFun_prodMk_prodMk_of_indepFun_prodMk` — the regrouping lemma itself, stated for
  real-valued `A, B, C, D : Ω → ℝ` (the case this project's bivariate independence work
  needs; the same argument would generalize to any two standard Borel spaces).
-/
import Mathlib

namespace SteinGate

open MeasureTheory ProbabilityTheory MeasurableSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Regrouping two independent, internally-independent pairs.** *If `(A,B)` is independent
of `(C,D)` as pairs, and each pair is itself internally independent (`A ⟂ B`, `C ⟂ D`), then
the "diagonal" recombination is independent: `(A,C) ⟂ (B,D)`.* The population-level fact
`BivariateIndependenceCvMNull.lean` needs to reconcile its whole-process independence
hypothesis with the standard "iid pairs, internally independent" null model. -/
theorem indepFun_prodMk_prodMk_of_indepFun_prodMk
    [IsProbabilityMeasure μ]
    {A B C D : Ω → ℝ} (hAmeas : Measurable A) (hBmeas : Measurable B)
    (hCmeas : Measurable C) (hDmeas : Measurable D)
    (hpairs : (fun ω => (A ω, B ω)) ⟂ᵢ[μ] (fun ω => (C ω, D ω)))
    (hAB : IndepFun A B μ) (hCD : IndepFun C D μ) :
    (fun ω => (A ω, C ω)) ⟂ᵢ[μ] (fun ω => (B ω, D ω)) := by
  have hAC : IndepFun A C μ := hpairs.comp measurable_fst measurable_fst
  have hBD : IndepFun B D μ := hpairs.comp measurable_snd measurable_snd
  set p : Set (Set (ℝ × ℝ)) :=
      Set.image2 (· ×ˢ ·) {s : Set ℝ | MeasurableSet s} {t : Set ℝ | MeasurableSet t} with hp_def
  have hp_pi : IsPiSystem p := isPiSystem_prod
  have hp_gen : generateFrom p = (Prod.instMeasurableSpace : MeasurableSpace (ℝ × ℝ)) :=
    generateFrom_prod
  set p1 : Set (Set Ω) := (fun t => (fun ω => (A ω, C ω)) ⁻¹' t) '' p with hp1_def
  set p2 : Set (Set Ω) := (fun t => (fun ω => (B ω, D ω)) ⁻¹' t) '' p with hp2_def
  have hAC_meas : Measurable (fun ω => (A ω, C ω)) := hAmeas.prodMk hCmeas
  have hBD_meas : Measurable (fun ω => (B ω, D ω)) := hBmeas.prodMk hDmeas
  have hp1_gen : generateFrom p1
      = MeasurableSpace.comap (fun ω => (A ω, C ω)) Prod.instMeasurableSpace := by
    rw [hp1_def, ← hp_gen, MeasurableSpace.comap_generateFrom]
  have hp2_gen : generateFrom p2
      = MeasurableSpace.comap (fun ω => (B ω, D ω)) Prod.instMeasurableSpace := by
    rw [hp2_def, ← hp_gen, MeasurableSpace.comap_generateFrom]
  have hp_meas : ∀ t ∈ p, MeasurableSet t := by
    rintro t ⟨B1, hB1, B2, hB2, rfl⟩
    simp only [Set.mem_ofPred_eq] at hB1 hB2
    exact hB1.prod hB2
  have hp1_pi : IsPiSystem p1 := by
    rintro s1 ⟨t1, ht1, rfl⟩ s2 ⟨t2, ht2, rfl⟩ hne
    obtain ⟨ω, hω1, hω2⟩ := hne
    refine ⟨t1 ∩ t2, hp_pi t1 ht1 t2 ht2 ⟨(A ω, C ω), hω1, hω2⟩, ?_⟩
    ext ω'; simp [Set.mem_preimage]
  have hp2_pi : IsPiSystem p2 := by
    rintro s1 ⟨t1, ht1, rfl⟩ s2 ⟨t2, ht2, rfl⟩ hne
    obtain ⟨ω, hω1, hω2⟩ := hne
    refine ⟨t1 ∩ t2, hp_pi t1 ht1 t2 ht2 ⟨(B ω, D ω), hω1, hω2⟩, ?_⟩
    ext ω'; simp [Set.mem_preimage]
  rw [IndepFun_iff_Indep, ← hp1_gen, ← hp2_gen]
  refine IndepSets.indep' ?_ ?_ hp1_pi hp2_pi ?_
  · rintro s ⟨t, ht, rfl⟩
    exact hAC_meas (hp_meas t ht)
  · rintro s ⟨t, ht, rfl⟩
    exact hBD_meas (hp_meas t ht)
  · rintro s1 s2 ⟨t1, ht1, rfl⟩ ⟨t2, ht2, rfl⟩
    obtain ⟨B1, hB1, B2, hB2, rfl⟩ := ht1
    obtain ⟨C1, hC1, C2, hC2, rfl⟩ := ht2
    simp only [Set.mem_ofPred_eq] at hB1 hB2 hC1 hC2
    simp only [Filter.eventually_pure, Kernel.const_apply, ae_dirac_eq]
    have hset_eq : (fun ω => (A ω, C ω)) ⁻¹' (B1 ×ˢ B2) ∩ (fun ω => (B ω, D ω)) ⁻¹' (C1 ×ˢ C2)
        = (fun ω => (A ω, B ω)) ⁻¹' (B1 ×ˢ C1) ∩ (fun ω => (C ω, D ω)) ⁻¹' (B2 ×ˢ C2) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
      tauto
    rw [hset_eq]
    rw [hpairs.measure_inter_preimage_eq_mul (B1 ×ˢ C1) (B2 ×ˢ C2)
      (hB1.prod hC1) (hB2.prod hC2)]
    have hs1_eq : (fun ω => (A ω, B ω)) ⁻¹' (B1 ×ˢ C1) = A ⁻¹' B1 ∩ B ⁻¹' C1 := by
      ext ω; simp [Set.mem_prod]
    have hs2_eq : (fun ω => (C ω, D ω)) ⁻¹' (B2 ×ˢ C2) = C ⁻¹' B2 ∩ D ⁻¹' C2 := by
      ext ω; simp [Set.mem_prod]
    rw [hs1_eq, hs2_eq, hAB.measure_inter_preimage_eq_mul B1 C1 hB1 hC1,
      hCD.measure_inter_preimage_eq_mul B2 C2 hB2 hC2]
    have ht1_eq : (fun ω => (A ω, C ω)) ⁻¹' (B1 ×ˢ B2) = A ⁻¹' B1 ∩ C ⁻¹' B2 := by
      ext ω; simp [Set.mem_prod]
    have ht2_eq : (fun ω => (B ω, D ω)) ⁻¹' (C1 ×ˢ C2) = B ⁻¹' C1 ∩ D ⁻¹' C2 := by
      ext ω; simp [Set.mem_prod]
    rw [ht1_eq, ht2_eq, hAC.measure_inter_preimage_eq_mul B1 B2 hB1 hB2,
      hBD.measure_inter_preimage_eq_mul C1 C2 hC1 hC2]
    ring

end SteinGate
