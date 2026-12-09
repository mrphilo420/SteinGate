/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The zero set of a nonzero real multivariate polynomial has Lebesgue measure zero

Plan-id: SB-SAC-B2 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** A general, self-contained piece of real-analysis infrastructure,
with no dependence on anything CvM- or bootstrap-specific: for a nonzero
`p : MvPolynomial (Fin n) ℝ`, the set `{x : Fin n → ℝ | eval x p = 0}` is
Lebesgue-null. This is the classical fact that a nonzero polynomial cannot
vanish on a positive-measure set — the standard route to non-degeneracy
arguments ("this statistic isn't accidentally constant on a fat set") wherever
a statistic can be expressed, or bounded below by, a genuine polynomial.

**Motivation.** This file exists to support the toroidal shift bootstrap's
`hAtomless` obstruction (`ToroidalShiftBootstrap.lean`): discharging
atomlessness of `omegaBarSqD`'s pushforward law needs exactly this kind of
"nonzero polynomial ⟹ null zero set" fact, at least for the pieces of
`omegaBarSqD`'s computing formula that are genuinely polynomial (no `max`) —
see `pairFactorAvg_diag`/`crossFactorAvg` in `GeneralDCvMOmegaBarComputingFormula.lean`.
This file does not itself connect to `omegaBarSqD`; that translation (from the
`if`/`max`-based real definition to an actual `MvPolynomial`/`Polynomial`
term) is separate, not-yet-started work.

**Proof route.** Induction on the number of variables `n`, via
`MvPolynomial.finSuccEquiv : MvPolynomial (Fin (n+1)) R ≃+* Polynomial (MvPolynomial (Fin n) R)`
(split off variable `0` as the "outer" `Polynomial` variable, with
coefficients in the remaining `n` variables). For `p ≠ 0`, its image
`q := finSuccEquiv ℝ n p` is a nonzero `Polynomial (MvPolynomial (Fin n) ℝ)`,
so `q.leadingCoeff ≠ 0`; by the induction hypothesis, the "bad" set of
coefficient-assignments `y : Fin n → ℝ` where `eval y q.leadingCoeff = 0` is
null. For `y` outside that null set, the "sliced" polynomial
`q.map (eval y) : Polynomial ℝ` is nonzero (its leading coefficient doesn't
vanish), hence has finitely many roots
(`Polynomial.finite_setOfPred_isRoot`), hence a null root set. Fubini
(`measurePreserving_piFinSuccAbove` to split the product measure matching
`finSuccEquiv`'s variable split, `Measure.measure_prod_null_of_ae_null` to
assemble "a.e.-null slices ⟹ null set") then gives the full result: the
"bad" `y`-set contributes nothing (it's already null), and for every other
`y` the slice is null too, so the whole zero set is null.

Mathlib has the *ingredients* (`Polynomial.finite_setOfPred_isRoot`,
`Measure.measure_prod_null_of_ae_null`) but not this assembled statement —
confirmed by search: no existing `MeasureTheory`/`MvPolynomial` intersection,
and `Mathlib.Algebra.MvPolynomial.SchwartzZippel` is the finite-field
probability bound, not a Lebesgue-measure statement, though its proof uses
the same "split one variable via `finSuccEquiv`, induct" technique.

**Genuinely generic in the base measure.** The proof never uses anything
Lebesgue-specific about `volume` — only that it is a probability measure with
no atoms (`NullSingletonClass`, used solely for `Set.Finite.measure_zero` on
a root set) plus the generic `Measure.pi`/Fubini machinery (which is already
stated for arbitrary `SigmaFinite` factor measures). So the theorem is proved
once, generically, for any atomless probability measure `μ : Measure ℝ`
(`mvPolynomial_ae_ne_zero_of_ne_zero_measure`); the `volume`-specific
statement used elsewhere in this codebase is the `μ = volume` specialization.
This lets `uniformOnUnitInterval` (`SteinGate.OrderStatistics.OrderStatistics`,
already `NullSingletonClass`/`IsProbabilityMeasure`) instantiate it directly,
with no measure-comparison ("`uniformOnUnitInterval ≤ volume`") bridging
needed wherever the ambient measure is `uniformOnUnitInterval`-based rather
than raw Lebesgue. -/
import Mathlib

open MeasureTheory MvPolynomial

namespace SteinGate

/-- **The zero set of a nonzero real multivariate polynomial is null**, under
the product of any atomless probability measure `μ` on `ℝ`. For
`p : MvPolynomial (Fin n) ℝ` with `p ≠ 0`, the set of points where `p`
evaluates to `0` has `(Measure.pi fun _ => μ)`-measure zero. Proved by
induction on `n` via `MvPolynomial.finSuccEquiv` and Fubini; see the file
docstring for the full proof sketch. -/
theorem mvPolynomial_ae_ne_zero_of_ne_zero_measure (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ), p ≠ 0 →
      (Measure.pi fun _ : Fin n => μ)
        {x : Fin n → ℝ | MvPolynomial.eval x p = 0} = 0
  | 0, p, hp => by
    rw [p.eq_C_of_isEmpty] at hp ⊢
    have hc : p.coeff 0 ≠ 0 := fun h => hp (by rw [h]; simp)
    have hset : {x : Fin 0 → ℝ | eval x (C (p.coeff 0)) = 0} = ∅ := by
      ext x; simp [hc]
    rw [hset]
    simp
  | (n+1), p, hp => by
    set q := finSuccEquiv ℝ n p with hqdef
    have hq : q ≠ 0 := by
      intro h
      apply hp
      apply (finSuccEquiv ℝ n).injective
      rw [← hqdef, h]
      simp
    have hlead : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    have hIH := mvPolynomial_ae_ne_zero_of_ne_zero_measure μ n q.leadingCoeff hlead
    -- The "bad" set of coefficient-assignments where the leading coefficient
    -- (hence, potentially, the whole sliced polynomial) vanishes is null.
    have hbad_subset : {y : Fin n → ℝ | q.map (eval y) = 0}
        ⊆ {y : Fin n → ℝ | eval y q.leadingCoeff = 0} := by
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy
      have hc : (q.map (eval y)).coeff q.natDegree = 0 := by rw [hy]; simp
      rw [Polynomial.coeff_map] at hc
      rw [Set.mem_ofPred_eq, Polynomial.leadingCoeff]
      exact hc
    have hbad_null : (Measure.pi fun _ : Fin n => μ)
        {y : Fin n → ℝ | q.map (eval y) = 0} = 0 :=
      measure_mono_null hbad_subset hIH
    -- Split off variable `0` (matching `finSuccEquiv`'s convention).
    set e : (Fin (n+1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0 with hedef
    have he_mp : MeasurePreserving e (Measure.pi fun _ : Fin (n+1) => μ)
        (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0
    have hset_eq : {x : Fin (n+1) → ℝ | eval x p = 0}
        = e ⁻¹' {p2 : ℝ × (Fin n → ℝ) | Polynomial.eval p2.1 (q.map (eval p2.2)) = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [show x = Fin.cons (x 0) (Fin.tail x) from (Fin.cons_self_tail x).symm,
        eval_eq_eval_mv_eval']
      congr! 2
    rw [hset_eq]
    set S' : Set (ℝ × (Fin n → ℝ)) :=
      {p2 : ℝ × (Fin n → ℝ) | Polynomial.eval p2.1 (q.map (eval p2.2)) = 0} with hS'def
    -- `Polynomial.eval y (q.map (eval rest))` as a finite sum over `q`'s fixed
    -- support, needed to establish joint measurability in `(y, rest)`.
    have heval_eq : ∀ (y : ℝ) (rest : Fin n → ℝ), Polynomial.eval y (q.map (eval rest))
        = ∑ i ∈ q.support, eval rest (q.coeff i) * y ^ i := by
      intro y rest
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum]
      rfl
    have heval_eq1 : ∀ p2 : ℝ × (Fin n → ℝ), Polynomial.eval p2.1 (q.map (eval p2.2))
        = ∑ i ∈ q.support, eval p2.2 (q.coeff i) * p2.1 ^ i := fun p2 => heval_eq p2.1 p2.2
    have hpoly_meas : Measurable (fun p2 : ℝ × (Fin n → ℝ) =>
        Polynomial.eval p2.1 (q.map (eval p2.2))) := by
      simp_rw [heval_eq1]
      exact Finset.measurable_sum _ (fun i _ =>
        ((MvPolynomial.continuous_eval (q.coeff i)).measurable.comp measurable_snd).mul
          ((continuous_pow i).measurable.comp measurable_fst))
    have hS'_meas : MeasurableSet S' := hpoly_meas (measurableSet_singleton (0:ℝ))
    rw [← Measure.map_apply he_mp.measurable hS'_meas, he_mp.map_eq]
    -- Reorder the product to slice by `rest` (fixing the coefficient
    -- assignment) rather than by `y`, via `Prod.swap` conjugation.
    have hswap : μ.prod (Measure.pi fun _ : Fin n => μ) S'
        = ((Measure.pi fun _ : Fin n => μ).prod μ) (Prod.swap '' S') := by
      have h1 : MeasurePreserving (Prod.swap : ℝ × (Fin n → ℝ) → (Fin n → ℝ) × ℝ)
          (μ.prod (Measure.pi fun _:Fin n=>μ)) ((Measure.pi fun _:Fin n=>μ).prod μ) :=
        Measure.measurePreserving_swap
      have hswap_eq : Prod.swap '' S' = Prod.swap ⁻¹' S' := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩; simpa using hx
        · intro hy; exact ⟨Prod.swap y, hy, by simp⟩
      have hSwapMeas : MeasurableSet (Prod.swap '' S') := by
        rw [hswap_eq]; exact hS'_meas.preimage measurable_swap
      have hpre : (Prod.swap : ℝ × (Fin n → ℝ) → (Fin n → ℝ) × ℝ) ⁻¹'
          (Prod.swap '' S') = S' := Set.preimage_image_eq S' Prod.swap_injective
      symm
      calc ((Measure.pi fun _:Fin n=>μ).prod μ) (Prod.swap '' S')
          = Measure.map Prod.swap (μ.prod (Measure.pi fun _:Fin n=>μ)) (Prod.swap '' S') := by
              rw [h1.map_eq]
        _ = (μ.prod (Measure.pi fun _:Fin n=>μ)) (Prod.swap ⁻¹' (Prod.swap '' S')) :=
              Measure.map_apply h1.measurable hSwapMeas
        _ = (μ.prod (Measure.pi fun _:Fin n=>μ)) S' := by rw [hpre]
    rw [hswap]
    have hS'swap_eq : Prod.swap '' S' =
        {p2 : (Fin n → ℝ) × ℝ | Polynomial.eval p2.2 (q.map (eval p2.1)) = 0} := by
      ext p2
      simp only [Set.mem_image, hS'def, Set.mem_ofPred_eq, Prod.exists]
      constructor
      · rintro ⟨a, b, hab, heq⟩
        rw [← heq]
        exact hab
      · intro h
        exact ⟨p2.2, p2.1, h, by simp⟩
    rw [hS'swap_eq]
    have heval_eq2 : ∀ p2 : (Fin n → ℝ) × ℝ, Polynomial.eval p2.2 (q.map (eval p2.1))
        = ∑ i ∈ q.support, eval p2.1 (q.coeff i) * p2.2 ^ i := fun p2 => heval_eq p2.2 p2.1
    have hpoly_meas2 : Measurable (fun p2 : (Fin n → ℝ) × ℝ =>
        Polynomial.eval p2.2 (q.map (eval p2.1))) := by
      simp_rw [heval_eq2]
      exact Finset.measurable_sum _ (fun i _ =>
        ((MvPolynomial.continuous_eval (q.coeff i)).measurable.comp measurable_fst).mul
          ((continuous_pow i).measurable.comp measurable_snd))
    apply Measure.measure_prod_null_of_ae_null (hpoly_meas2 (measurableSet_singleton (0:ℝ)))
    have hbad_ae : ∀ᵐ rest ∂(Measure.pi fun _ : Fin n => μ), q.map (eval rest) ≠ 0 := by
      rw [ae_iff]
      simpa using hbad_null
    filter_upwards [hbad_ae] with rest hrest
    have hfin : {y : ℝ | (q.map (eval rest)).IsRoot y}.Finite :=
      Polynomial.finite_setOfPred_isRoot hrest
    have hset_eq2 : (Prod.mk rest ⁻¹'
        (fun p2 : (Fin n → ℝ) × ℝ => Polynomial.eval p2.2 (q.map (eval p2.1))) ⁻¹' {(0:ℝ)})
        = {y : ℝ | (q.map (eval rest)).IsRoot y} := by
      ext y; simp [Polynomial.IsRoot]
    show μ (Prod.mk rest ⁻¹'
        (fun p2 : (Fin n → ℝ) × ℝ => Polynomial.eval p2.2 (q.map (eval p2.1))) ⁻¹' {(0:ℝ)}) = 0
    rw [hset_eq2]
    exact hfin.measure_zero μ

/-- **The `volume`-specific case**, kept as the name existing consumers use.
`volume : Measure ℝ` is a probability measure only after restriction — but the
codebase's existing usage sites (`ToroidalShiftBootstrap.lean`,
`CrossFactorAvgPolynomial.lean`) apply this to `Measure.pi fun _ => volume` on
all of `ℝ`, so this really is the `μ = volume` case of the SFinite/atomless
statement `mvPolynomial_ae_ne_zero_of_ne_zero_measure` generalizes from —
`volume` is `SigmaFinite` (not `IsProbabilityMeasure`), so this corollary
re-derives the `n = 0` and Fubini steps directly rather than specializing the
`IsProbabilityMeasure`-only general theorem. -/
theorem mvPolynomial_ae_ne_zero_of_ne_zero :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ), p ≠ 0 →
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
        {x : Fin n → ℝ | MvPolynomial.eval x p = 0} = 0
  | 0, p, hp => by
    rw [p.eq_C_of_isEmpty] at hp ⊢
    have hc : p.coeff 0 ≠ 0 := fun h => hp (by rw [h]; simp)
    have hset : {x : Fin 0 → ℝ | eval x (C (p.coeff 0)) = 0} = ∅ := by
      ext x; simp [hc]
    rw [hset]
    simp
  | (n+1), p, hp => by
    set q := finSuccEquiv ℝ n p with hqdef
    have hq : q ≠ 0 := by
      intro h
      apply hp
      apply (finSuccEquiv ℝ n).injective
      rw [← hqdef, h]
      simp
    have hlead : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
    have hIH := mvPolynomial_ae_ne_zero_of_ne_zero n q.leadingCoeff hlead
    have hbad_subset : {y : Fin n → ℝ | q.map (eval y) = 0}
        ⊆ {y : Fin n → ℝ | eval y q.leadingCoeff = 0} := by
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy
      have hc : (q.map (eval y)).coeff q.natDegree = 0 := by rw [hy]; simp
      rw [Polynomial.coeff_map] at hc
      rw [Set.mem_ofPred_eq, Polynomial.leadingCoeff]
      exact hc
    have hbad_null : (Measure.pi fun _ : Fin n => (volume : Measure ℝ))
        {y : Fin n → ℝ | q.map (eval y) = 0} = 0 :=
      measure_mono_null hbad_subset hIH
    set e : (Fin (n+1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0 with hedef
    have he_mp : MeasurePreserving e (Measure.pi fun _ : Fin (n+1) => (volume : Measure ℝ))
        ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin n => (volume : Measure ℝ))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ)) 0
    have hset_eq : {x : Fin (n+1) → ℝ | eval x p = 0}
        = e ⁻¹' {p2 : ℝ × (Fin n → ℝ) | Polynomial.eval p2.1 (q.map (eval p2.2)) = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [show x = Fin.cons (x 0) (Fin.tail x) from (Fin.cons_self_tail x).symm,
        eval_eq_eval_mv_eval']
      congr! 2
    rw [hset_eq]
    set S' : Set (ℝ × (Fin n → ℝ)) :=
      {p2 : ℝ × (Fin n → ℝ) | Polynomial.eval p2.1 (q.map (eval p2.2)) = 0} with hS'def
    have heval_eq : ∀ (y : ℝ) (rest : Fin n → ℝ), Polynomial.eval y (q.map (eval rest))
        = ∑ i ∈ q.support, eval rest (q.coeff i) * y ^ i := by
      intro y rest
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum]
      rfl
    have heval_eq1 : ∀ p2 : ℝ × (Fin n → ℝ), Polynomial.eval p2.1 (q.map (eval p2.2))
        = ∑ i ∈ q.support, eval p2.2 (q.coeff i) * p2.1 ^ i := fun p2 => heval_eq p2.1 p2.2
    have hpoly_meas : Measurable (fun p2 : ℝ × (Fin n → ℝ) =>
        Polynomial.eval p2.1 (q.map (eval p2.2))) := by
      simp_rw [heval_eq1]
      exact Finset.measurable_sum _ (fun i _ =>
        ((MvPolynomial.continuous_eval (q.coeff i)).measurable.comp measurable_snd).mul
          ((continuous_pow i).measurable.comp measurable_fst))
    have hS'_meas : MeasurableSet S' := hpoly_meas (measurableSet_singleton (0:ℝ))
    rw [← Measure.map_apply he_mp.measurable hS'_meas, he_mp.map_eq]
    have hswap : (volume : Measure ℝ).prod (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) S'
        = ((Measure.pi fun _ : Fin n => (volume : Measure ℝ)).prod (volume : Measure ℝ))
            (Prod.swap '' S') := by
      have h1 : MeasurePreserving (Prod.swap : ℝ × (Fin n → ℝ) → (Fin n → ℝ) × ℝ)
          ((volume:Measure ℝ).prod (Measure.pi fun _:Fin n=>(volume:Measure ℝ)))
          ((Measure.pi fun _:Fin n=>(volume:Measure ℝ)).prod (volume:Measure ℝ)) :=
        Measure.measurePreserving_swap
      have hswap_eq : Prod.swap '' S' = Prod.swap ⁻¹' S' := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩; simpa using hx
        · intro hy; exact ⟨Prod.swap y, hy, by simp⟩
      have hSwapMeas : MeasurableSet (Prod.swap '' S') := by
        rw [hswap_eq]; exact hS'_meas.preimage measurable_swap
      have hpre : (Prod.swap : ℝ × (Fin n → ℝ) → (Fin n → ℝ) × ℝ) ⁻¹'
          (Prod.swap '' S') = S' := Set.preimage_image_eq S' Prod.swap_injective
      symm
      calc ((Measure.pi fun _:Fin n=>(volume:Measure ℝ)).prod (volume:Measure ℝ)) (Prod.swap '' S')
          = Measure.map Prod.swap ((volume:Measure ℝ).prod
              (Measure.pi fun _:Fin n=>(volume:Measure ℝ))) (Prod.swap '' S') := by rw [h1.map_eq]
        _ = ((volume:Measure ℝ).prod (Measure.pi fun _:Fin n=>(volume:Measure ℝ)))
              (Prod.swap ⁻¹' (Prod.swap '' S')) := Measure.map_apply h1.measurable hSwapMeas
        _ = ((volume:Measure ℝ).prod (Measure.pi fun _:Fin n=>(volume:Measure ℝ))) S' := by
              rw [hpre]
    rw [hswap]
    have hS'swap_eq : Prod.swap '' S' =
        {p2 : (Fin n → ℝ) × ℝ | Polynomial.eval p2.2 (q.map (eval p2.1)) = 0} := by
      ext p2
      simp only [Set.mem_image, hS'def, Set.mem_ofPred_eq, Prod.exists]
      constructor
      · rintro ⟨a, b, hab, heq⟩
        rw [← heq]
        exact hab
      · intro h
        exact ⟨p2.2, p2.1, h, by simp⟩
    rw [hS'swap_eq]
    have heval_eq2 : ∀ p2 : (Fin n → ℝ) × ℝ, Polynomial.eval p2.2 (q.map (eval p2.1))
        = ∑ i ∈ q.support, eval p2.1 (q.coeff i) * p2.2 ^ i := fun p2 => heval_eq p2.2 p2.1
    have hpoly_meas2 : Measurable (fun p2 : (Fin n → ℝ) × ℝ =>
        Polynomial.eval p2.2 (q.map (eval p2.1))) := by
      simp_rw [heval_eq2]
      exact Finset.measurable_sum _ (fun i _ =>
        ((MvPolynomial.continuous_eval (q.coeff i)).measurable.comp measurable_fst).mul
          ((continuous_pow i).measurable.comp measurable_snd))
    apply Measure.measure_prod_null_of_ae_null (hpoly_meas2 (measurableSet_singleton (0:ℝ)))
    have hbad_ae : ∀ᵐ rest ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)),
        q.map (eval rest) ≠ 0 := by
      rw [ae_iff]
      simpa using hbad_null
    filter_upwards [hbad_ae] with rest hrest
    have hfin : {y : ℝ | (q.map (eval rest)).IsRoot y}.Finite :=
      Polynomial.finite_setOfPred_isRoot hrest
    have hset_eq2 : (Prod.mk rest ⁻¹'
        (fun p2 : (Fin n → ℝ) × ℝ => Polynomial.eval p2.2 (q.map (eval p2.1))) ⁻¹' {(0:ℝ)})
        = {y : ℝ | (q.map (eval rest)).IsRoot y} := by
      ext y; simp [Polynomial.IsRoot]
    show volume (Prod.mk rest ⁻¹'
        (fun p2 : (Fin n → ℝ) × ℝ => Polynomial.eval p2.2 (q.map (eval p2.1))) ⁻¹' {(0:ℝ)}) = 0
    rw [hset_eq2]
    exact hfin.measure_zero volume

/-- **Fintype-indexed version.** Same statement as
`mvPolynomial_ae_ne_zero_of_ne_zero_measure`, but for a polynomial indexed by
an arbitrary finite type `σ` rather than literally `Fin n`. Transported from
the `Fin (Fintype.card σ)` case via `Fintype.equivFin` and the measure-
preserving reindexing equivalence `MeasurableEquiv.piCongrLeft`. -/
theorem mvPolynomial_ae_ne_zero_of_ne_zero_measure_fintype
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (σ : Type*) [Fintype σ] [DecidableEq σ] (p : MvPolynomial σ ℝ) (hp : p ≠ 0) :
    (Measure.pi fun _ : σ => μ) {x : σ → ℝ | MvPolynomial.eval x p = 0} = 0 := by
  set finEquiv : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm with hfEquivDef
  set e : (Fin (Fintype.card σ) → ℝ) ≃ᵐ (σ → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : σ => ℝ) finEquiv with hedef
  have he_mp : MeasurePreserving e (Measure.pi fun _ : Fin (Fintype.card σ) => μ)
      (Measure.pi fun _ : σ => μ) := measurePreserving_piCongrLeft (fun _ : σ => μ) finEquiv
  set q : MvPolynomial (Fin (Fintype.card σ)) ℝ := MvPolynomial.rename finEquiv.symm p with hqdef
  have hq_ne : q ≠ 0 := by
    intro h
    apply hp
    apply MvPolynomial.rename_injective finEquiv.symm finEquiv.symm.injective
    rw [hqdef] at h
    simpa using h
  have hqnull := mvPolynomial_ae_ne_zero_of_ne_zero_measure μ (Fintype.card σ) q hq_ne
  have he_apply : ∀ (y : Fin (Fintype.card σ) → ℝ) (b : σ), e y b = y (finEquiv.symm b) := by
    intro y b
    simp [hedef, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  -- `e ⁻¹' S = T`: pulling the target zero-set back through `e` gives exactly
  -- the source zero-set of the renamed polynomial `q`.
  have hset_eq : e ⁻¹' {x : σ → ℝ | MvPolynomial.eval x p = 0}
      = {y : Fin (Fintype.card σ) → ℝ | MvPolynomial.eval y q = 0} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [hqdef, eval_rename, show e y = y ∘ finEquiv.symm from funext (he_apply y)]
  have hS_meas : MeasurableSet {x : σ → ℝ | MvPolynomial.eval x p = 0} :=
    (MvPolynomial.continuous_eval p).measurable (measurableSet_singleton (0:ℝ))
  rw [← he_mp.map_eq, Measure.map_apply he_mp.measurable hS_meas, hset_eq]
  exact hqnull

end SteinGate
