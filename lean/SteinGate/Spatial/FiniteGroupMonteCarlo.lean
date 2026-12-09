/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Generic finite-group Monte Carlo recentering

Plan-id: SB-SAC-HYBRID-4 (hybrid block-spatial randomization plan, Phase IV)

**Purpose.** Generalize `ToroidalShiftBootstrap.lean`'s `allStats`/`rhoC`/
`allStats_rand_exch_swap` architecture from the continuous toroidal-shift
group to an arbitrary finite group `H` acting measurably on a data type `Z`.
Unlike the continuous case, the telescoping identity `groupAllStats_rho` is
**pointwise** — no unit-cube boundary conditions, no a.e. conversion — because
a finite group has no analogue of the wraparound/boundary issue that forces
`ToroidalShiftBootstrap.lean`'s `allStatsFromData_rhoC` to carry `hX`/`hS`
hypotheses and its `_ae` variant.

**Phase 0.5 math re-derivation (the `ρ_c` recentering identity).** Write
`h_c := hs c`. Define `z' := act h_c z` and
`hs' := c.insertNth h_c⁻¹ (fun j => hs (c.succAbove j) * h_c⁻¹)`. Then:
* position `0` of `(z', hs')`: `stat z' = stat(act h_c z)` = position `c.succ`
  of `(z, hs)`.
* position `c.succ` of `(z', hs')`: `stat(act (hs' c) z') = stat(act h_c⁻¹ (act h_c z))
  = stat(act (h_c⁻¹ h_c) z) = stat(act 1 z) = stat z` = position `0` of `(z,hs)`.
* position `j.succ` of `(z', hs')`, `j ≠ c` (write `j = c.succAbove j''`):
  `stat(act (hs j * h_c⁻¹) z') = stat(act ((hs j * h_c⁻¹) * h_c) z)
  = stat(act (hs j * (h_c⁻¹ * h_c)) z) = stat(act (hs j) z)` = position `j.succ`
  of `(z,hs)`, unchanged.
So `groupAllStats act stat z' hs' = groupAllStats act stat z hs ∘ Equiv.swap 0 c.succ`,
using only the two action axioms `act 1 z = z` and `act g (act h z) = act (g*h) z`
— both hand-verified above before any tactic was written.

## Roadmap
* `groupAllStats` — the statistic vector, via `Fin.cons`
* `rhoGroup` — the finite-group analogue of `rhoC`
* `groupAllStats_rho` — the pointwise telescoping identity
* `finiteHaar` — the uniform (finite Haar) probability measure on a `Fintype` group
* `finiteHaar_map_equiv`, `finiteHaar_leftMul_preserving`, `finiteHaar_rightMul_preserving`,
  `finiteHaar_inv_preserving` — bijection invariance of the counting-based Haar measure,
  reduced to `Measure.count_injective_image` (no commutativity lemma anywhere,
  matching the plan's verification checklist item for a noncommutative group)
* `rhoGroup_measurePreserving` — `ρ_c` preserves the joint `muZ × (finiteHaar H)^{⊗(m+1)}` law
* `groupAllStats_exch_swap` — the swap-exchangeability theorem feeding
  `tuplePValue_size_control_of_swap_invariant`
-/
import Mathlib
import SteinGate.Spatial.ExchangeableTupleTieRobust

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SteinGate

/-! ### The statistic vector and the recenter map -/

variable {H Z : Type*} [Group H]

/-- The finite-group Monte Carlo statistic vector: position `0` is the
observed statistic, position `Fin.succ b` is the statistic recomputed at
`act (hs b) z`. -/
noncomputable def groupAllStats (act : H → Z → Z) (stat : Z → ℝ) {B : ℕ}
    (z : Z) (hs : Fin B → H) : Fin (B + 1) → ℝ :=
  Fin.cons (stat z) (fun b => stat (act (hs b) z))

omit [Group H] in
@[simp] lemma groupAllStats_zero (act : H → Z → Z) (stat : Z → ℝ) {B : ℕ}
    (z : Z) (hs : Fin B → H) : groupAllStats act stat z hs 0 = stat z :=
  Fin.cons_zero _ _

omit [Group H] in
@[simp] lemma groupAllStats_succ (act : H → Z → Z) (stat : Z → ℝ) {B : ℕ}
    (z : Z) (hs : Fin B → H) (b : Fin B) :
    groupAllStats act stat z hs (Fin.succ b) = stat (act (hs b) z) :=
  Fin.cons_succ _ _ _

/-- The finite-group analogue of `rhoC`: recenter at replicate `c`, updating
the group-element vector so that every other coordinate's realized statistic
is unchanged. -/
noncomputable def rhoGroup (act : H → Z → Z) {m : ℕ} (c : Fin (m + 1)) :
    Z × (Fin (m + 1) → H) → Z × (Fin (m + 1) → H) :=
  fun p => (act (p.2 c) p.1,
    c.insertNth (p.2 c)⁻¹ (fun j => p.2 (c.succAbove j) * (p.2 c)⁻¹))

/-- **Pointwise telescoping identity.** `rhoGroup` realizes `swap 0 c.succ` on
`groupAllStats`, with no a.e./boundary conditions — the finite-group
counterpart of `allStatsFromData_rhoC`. -/
theorem groupAllStats_rho (act : H → Z → Z) (stat : Z → ℝ)
    (hact_one : ∀ z, act 1 z = z)
    (hact_comp : ∀ g h z, act g (act h z) = act (g * h) z)
    {m : ℕ} (c : Fin (m + 1)) (p : Z × (Fin (m + 1) → H)) :
    groupAllStats act stat (rhoGroup act c p).1 (rhoGroup act c p).2 =
      groupAllStats act stat p.1 p.2 ∘ Equiv.swap 0 c.succ := by
  obtain ⟨z, hs⟩ := p
  funext b
  simp only [Function.comp_apply]
  rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
  · rw [Equiv.swap_apply_left]
    show groupAllStats act stat (rhoGroup act c (z, hs)).1 (rhoGroup act c (z, hs)).2 0
      = groupAllStats act stat z hs c.succ
    rw [groupAllStats_zero, groupAllStats_succ]
    rfl
  · by_cases hbc : b' = c
    · rw [hbc, Equiv.swap_apply_right]
      show groupAllStats act stat (rhoGroup act c (z, hs)).1 (rhoGroup act c (z, hs)).2 c.succ
        = groupAllStats act stat z hs 0
      rw [groupAllStats_succ, groupAllStats_zero]
      have h2c : (rhoGroup act c (z, hs)).2 c = (hs c)⁻¹ := by
        unfold rhoGroup
        dsimp only
        exact Fin.insertNth_apply_same _ _ _
      rw [h2c]
      show stat (act (hs c)⁻¹ (act (hs c) z)) = stat z
      rw [hact_comp, inv_mul_cancel, hact_one]
    · have hne : c.succ ≠ b'.succ := fun h => hbc (Fin.succ_injective _ h.symm)
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b') hne.symm]
      obtain ⟨j'', hj''⟩ := Fin.exists_succAbove_eq hbc
      show groupAllStats act stat (rhoGroup act c (z, hs)).1 (rhoGroup act c (z, hs)).2 b'.succ
        = groupAllStats act stat z hs b'.succ
      rw [groupAllStats_succ, groupAllStats_succ]
      have h2b' : (rhoGroup act c (z, hs)).2 b' = hs b' * (hs c)⁻¹ := by
        unfold rhoGroup
        dsimp only
        rw [← hj'', Fin.insertNth_apply_succAbove, hj'']
      rw [h2b']
      show stat (act (hs b' * (hs c)⁻¹) (act (hs c) z)) = stat (act (hs b') z)
      rw [hact_comp]
      congr 2
      rw [mul_assoc, inv_mul_cancel, mul_one]

/-! ### The finite Haar (uniform) probability measure -/

variable [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]

variable (H) in
/-- The finite Haar (uniform) probability measure on a `Fintype` group `H`. -/
noncomputable def finiteHaar : Measure H :=
  (Fintype.card H : ℝ≥0∞)⁻¹ • (Measure.count : Measure H)

instance instIsProbabilityMeasureFiniteHaar [Nonempty H] :
    IsProbabilityMeasure (finiteHaar H) := by
  constructor
  unfold finiteHaar
  rw [Measure.smul_apply, smul_eq_mul]
  have hcount_univ : (Measure.count : Measure H) Set.univ = (Fintype.card H : ℝ≥0∞) := by
    rw [← Finset.coe_univ, Measure.count_apply_finset]
    rfl
  rw [hcount_univ]
  have hcard : (0 : ℝ≥0∞) < (Fintype.card H : ℝ≥0∞) := by
    exact_mod_cast Fintype.card_pos
  exact ENNReal.inv_mul_cancel hcard.ne' (ENNReal.natCast_ne_top _)

omit [Group H] in
/-- **Bijection invariance of the finite Haar measure.** No commutativity of
`H` is used — this is a pure counting fact. -/
theorem finiteHaar_map_equiv (e : H ≃ H) : Measure.map e (finiteHaar H) = finiteHaar H := by
  apply Measure.ext
  intro s _
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  show finiteHaar H (e ⁻¹' s) = finiteHaar H s
  unfold finiteHaar
  simp only [Measure.smul_apply, smul_eq_mul]
  have hpre : e ⁻¹' s = e.symm '' s := by
    rw [Equiv.image_eq_preimage_symm e.symm s, Equiv.symm_symm]
  rw [hpre, Measure.count_injective_image e.symm.injective s]

theorem finiteHaar_leftMul_preserving (g : H) :
    MeasurePreserving (fun x => g * x) (finiteHaar H) (finiteHaar H) :=
  ⟨Measurable.of_discrete, finiteHaar_map_equiv (Equiv.mulLeft g)⟩

theorem finiteHaar_rightMul_preserving (g : H) :
    MeasurePreserving (fun x => x * g) (finiteHaar H) (finiteHaar H) :=
  ⟨Measurable.of_discrete, finiteHaar_map_equiv (Equiv.mulRight g)⟩

theorem finiteHaar_inv_preserving :
    MeasurePreserving (fun x : H => x⁻¹) (finiteHaar H) (finiteHaar H) :=
  ⟨Measurable.of_discrete, finiteHaar_map_equiv (Equiv.inv H)⟩

instance instSigmaFiniteFiniteHaar [Nonempty H] : SigmaFinite (finiteHaar H) :=
  inferInstance

/-! ### `rhoGroup` is measure preserving -/

variable [MeasurableSpace Z]

/-- **`rhoGroup` preserves the joint law `muZ × (finiteHaar H)^{⊗(m+1)}`.**
Mirrors `rhoC_measurePreserving`'s architecture: split off coordinate `c` via
`measurePreserving_piFinSuccAbove`, shear `z` by the extracted coordinate
(`MeasurePreserving.skew_product` with `hActInv`), then shear the extracted
`H`-coordinate pair by itself (inversion, then a `measurePreserving_pi`
right-multiplication on the rest) — the finite-group counterpart of the
continuous case's `toroidalNeg`/`toroidalAdd` shear, but with no wraparound
subtlety since it is literally the group inverse and product structure. -/
theorem rhoGroup_measurePreserving [Nonempty H] {muZ : Measure Z} [IsProbabilityMeasure muZ]
    (act : H → Z → Z) (hact_meas : ∀ h : H, Measurable (act h))
    (hActInv : ∀ h : H, Measure.map (act h) muZ = muZ)
    {m : ℕ} (c : Fin (m + 1)) :
    MeasurePreserving (rhoGroup act c)
      (muZ.prod (Measure.pi fun _ : Fin (m + 1) => finiteHaar H))
      (muZ.prod (Measure.pi fun _ : Fin (m + 1) => finiteHaar H)) := by
  set μRest : Measure (Fin m → H) := Measure.pi fun _ : Fin m => finiteHaar H
  set e : (Fin (m + 1) → H) ≃ᵐ H × (Fin m → H) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => H) c with hedef
  have he_mp : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) => finiteHaar H)
      ((finiteHaar H).prod μRest) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => finiteHaar H) c
  -- `T1`: shear `z` by the extracted coordinate.
  have hT1 : MeasurePreserving
      (fun p : (H × (Fin m → H)) × Z => (p.1, act p.1.1 p.2))
      (((finiteHaar H).prod μRest).prod muZ) (((finiteHaar H).prod μRest).prod muZ) := by
    have hgm : Measurable (Function.uncurry (fun (β : H × (Fin m → H)) (z : Z) => act β.1 z)) :=
      measurable_from_prod_countable_right (fun β => hact_meas β.1)
    exact MeasurePreserving.skew_product (MeasurePreserving.id ((finiteHaar H).prod μRest)) hgm
      (ae_of_all _ (fun β => hActInv β.1))
  have hS1 : MeasurePreserving
      (fun p : Z × (H × (Fin m → H)) => (act p.2.1 p.1, p.2))
      (muZ.prod ((finiteHaar H).prod μRest)) (muZ.prod ((finiteHaar H).prod μRest)) := by
    have hswap1 : MeasurePreserving (Prod.swap : Z × (H × (Fin m → H)) → (H × (Fin m → H)) × Z)
        (muZ.prod ((finiteHaar H).prod μRest)) (((finiteHaar H).prod μRest).prod muZ) :=
      Measure.measurePreserving_swap
    have hswap2 : MeasurePreserving
        (Prod.swap : (H × (Fin m → H)) × Z → Z × (H × (Fin m → H)))
        (((finiteHaar H).prod μRest).prod muZ) (muZ.prod ((finiteHaar H).prod μRest)) :=
      Measure.measurePreserving_swap
    have := (hswap2.comp hT1).comp hswap1
    convert this using 1
    funext p
    simp [Prod.swap]
  -- `S2`: shear the extracted `H`-coordinate pair by itself.
  have hS2core : MeasurePreserving (fun p : H × (Fin m → H) =>
      (p.1⁻¹, fun j => p.2 j * p.1⁻¹))
      ((finiteHaar H).prod μRest) ((finiteHaar H).prod μRest) := by
    have hgm : Measurable (Function.uncurry (fun (u : H) (rest : Fin m → H) => fun j => rest j * u⁻¹)) :=
      Measurable.of_discrete
    have hg : ∀ᵐ u ∂(finiteHaar H), Measure.map (fun rest : Fin m → H => fun j => rest j * u⁻¹) μRest = μRest := by
      apply ae_of_all
      intro u
      show Measure.map (fun rest => fun j => rest j * u⁻¹) (Measure.pi fun _ : Fin m => finiteHaar H)
        = Measure.pi fun _ : Fin m => finiteHaar H
      exact (measurePreserving_pi (fun _ : Fin m => finiteHaar H) (fun _ : Fin m => finiteHaar H)
        (fun _ => finiteHaar_rightMul_preserving u⁻¹)).map_eq
    exact MeasurePreserving.skew_product finiteHaar_inv_preserving hgm hg
  have hS2 : MeasurePreserving (fun p : Z × (H × (Fin m → H)) =>
      (p.1, (p.2.1⁻¹, fun j => p.2.2 j * p.2.1⁻¹)))
      (muZ.prod ((finiteHaar H).prod μRest)) (muZ.prod ((finiteHaar H).prod μRest)) :=
    MeasurePreserving.prod (MeasurePreserving.id muZ) hS2core
  have hS : MeasurePreserving (fun p : Z × (H × (Fin m → H)) =>
      (act p.2.1 p.1, (p.2.1⁻¹, fun j => p.2.2 j * p.2.1⁻¹)))
      (muZ.prod ((finiteHaar H).prod μRest)) (muZ.prod ((finiteHaar H).prod μRest)) := by
    have h := hS2.comp hS1
    convert h using 1
    funext p
    simp [Function.comp_apply]
  have hrefl_e : MeasurePreserving (fun p : Z × (Fin (m + 1) → H) => (p.1, e p.2))
      (muZ.prod (Measure.pi fun _ : Fin (m + 1) => finiteHaar H))
      (muZ.prod ((finiteHaar H).prod μRest)) :=
    MeasurePreserving.prod (MeasurePreserving.id muZ) he_mp
  have hrefl_esymm : MeasurePreserving (fun p : Z × (H × (Fin m → H)) => (p.1, e.symm p.2))
      (muZ.prod ((finiteHaar H).prod μRest))
      (muZ.prod (Measure.pi fun _ : Fin (m + 1) => finiteHaar H)) :=
    MeasurePreserving.prod (MeasurePreserving.id muZ) (MeasurePreserving.symm e he_mp)
  have hfull := (hrefl_esymm.comp hS).comp hrefl_e
  convert hfull using 1
  funext p
  show rhoGroup act c p = _
  unfold rhoGroup
  simp only [Function.comp_apply]
  congr 1

/-! ### Swap exchangeability -/

/-- Deterministic bundled statistic vector, matching the plan's step from
`allStatsFromData`. -/
noncomputable def groupAllStatsFromData (act : H → Z → Z) (stat : Z → ℝ) {m : ℕ}
    (p : Z × (Fin (m + 1) → H)) : Fin (m + 2) → ℝ :=
  groupAllStats act stat p.1 p.2

omit [Group H] in
theorem measurable_groupAllStatsFromData (act : H → Z → Z) (stat : Z → ℝ)
    (hstat_meas : Measurable stat) (hact_meas : ∀ h : H, Measurable (act h)) {m : ℕ} :
    Measurable (groupAllStatsFromData act stat (m := m)) := by
  apply measurable_pi_lambda
  intro b
  rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
  · show Measurable (fun p : Z × (Fin (m + 1) → H) => stat p.1)
    exact hstat_meas.comp measurable_fst
  · show Measurable (fun p : Z × (Fin (m + 1) → H) => stat (act (p.2 b') p.1))
    exact measurable_from_prod_countable_left (fun g => hstat_meas.comp (hact_meas (g b')))

/-- **Swap exchangeability of `groupAllStats` under a Monte Carlo draw of
group elements.** If `(Z0, Hs)` jointly pushes `P` to `muZ × (finiteHaar H)^{⊗B}`,
and `muZ` is invariant under the action, then the statistic vector satisfies
the `hSwap` hypothesis of `tuplePValue_size_control_of_swap_invariant` at
every transposition `swap 0 i`. -/
theorem groupAllStats_exch_swap [Nonempty H]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (act : H → Z → Z) (stat : Z → ℝ)
    (hact_meas : ∀ h : H, Measurable (act h))
    (hact_one : ∀ z, act 1 z = z)
    (hact_comp : ∀ g h z, act g (act h z) = act (g * h) z)
    (hstat_meas : Measurable stat)
    {muZ : Measure Z} [IsProbabilityMeasure muZ] (hActInv : ∀ h : H, Measure.map (act h) muZ = muZ)
    {B : ℕ} (hBpos : 0 < B) (Z0 : Ω → Z) (Hs : Fin B → Ω → H)
    (hJoint : MeasurePreserving (fun ω => (Z0 ω, fun b => Hs b ω)) P
      (muZ.prod (Measure.pi fun _ : Fin B => finiteHaar H))) :
    ∀ i : Fin (B + 1),
      P.map (fun ω j => groupAllStats act stat (Z0 ω) (fun b => Hs b ω) j) =
      P.map (fun ω j => groupAllStats act stat (Z0 ω) (fun b => Hs b ω) (Equiv.swap 0 i j)) := by
  obtain ⟨m, rfl⟩ : ∃ m, B = m + 1 := ⟨B - 1, (Nat.succ_pred_eq_of_pos hBpos).symm⟩
  intro i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨c, rfl⟩
  · simp
  · set bundle : Ω → Z × (Fin (m + 1) → H) := fun ω => (Z0 ω, fun b => Hs b ω) with hbundledef
    have hT_eq : (fun ω j => groupAllStats act stat (Z0 ω) (fun b => Hs b ω) j) =
        groupAllStatsFromData act stat ∘ bundle := rfl
    have hRHS_eq : (fun ω j => groupAllStats act stat (Z0 ω) (fun b => Hs b ω)
        (Equiv.swap 0 c.succ j)) =
        (fun p => groupAllStatsFromData act stat p ∘ Equiv.swap 0 c.succ) ∘ bundle := rfl
    rw [hT_eq, hRHS_eq]
    have hmeas1 : Measurable (groupAllStatsFromData act stat (m := m)) :=
      measurable_groupAllStatsFromData act stat hstat_meas hact_meas
    have hmeas2 : Measurable (fun p : Z × (Fin (m + 1) → H) =>
        groupAllStatsFromData act stat p ∘ Equiv.swap 0 c.succ) :=
      Measurable.of_eval (fun _ => (measurable_pi_apply _).comp hmeas1)
    rw [← Measure.map_map hmeas1 hJoint.measurable, ← Measure.map_map hmeas2 hJoint.measurable,
      hJoint.map_eq]
    have hcongr : (muZ.prod (Measure.pi fun _ : Fin (m + 1) => finiteHaar H)).map
        (fun p : Z × (Fin (m + 1) → H) => groupAllStatsFromData act stat p ∘ Equiv.swap 0 c.succ)
        = (muZ.prod (Measure.pi fun _ : Fin (m + 1) => finiteHaar H)).map
            (groupAllStatsFromData act stat ∘ rhoGroup act c) := by
      congr 1
      funext p
      exact (groupAllStats_rho act stat hact_one hact_comp c p).symm
    rw [hcongr, ← Measure.map_map hmeas1 (rhoGroup_measurePreserving act hact_meas hActInv c).measurable,
      (rhoGroup_measurePreserving act hact_meas hActInv c).map_eq]

end SteinGate
