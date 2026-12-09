/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Toroidal shift region decomposition: atomlessness for n=1

Plan-id: SB-SAC-B4 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** Bridges the gap between the algebraic nonzeroness of the
`crossFactorAvg` difference polynomial (`CrossFactorAvgPolynomial.lean`) and
the measure-theoretic `hAtomless` hypothesis of the toroidal shift bootstrap
(`ToroidalShiftBootstrap.lean`, `allStats_rand_no_ties`). For `n = 1` data
point, `omegaBarSqD` simplifies to `1/2^d - 2·crossFactorAvg (X 0) + (1/3)^d`
(a genuine polynomial, no `max` kinks — `pairFactorAvg_diag` collapses the
pair term). The core difficulty is that `toroidalShift`'s componentwise
`Int.fract` wrapping is piecewise-linear: each coordinate either wraps past
the integer or doesn't, giving `2^d` regions, and on each region the
comparison `crossFactorAvg(shifted) vs crossFactorAvg(original)` is a
different polynomial in `2d` variables.

**Proof route.**
1. For each wrap pattern `w : Fin d → Bool`, define `shiftSubst w k` =
   `X(inl k) + X(inr k) - C(if w k then 1 else 0)` — the polynomial
   substitution that represents `toroidalShift` on region `w`.
2. `crossFactorAvgPolyShifted w` = `bind₁ (shiftSubst w) (crossFactorAvgPoly d)`:
   on region `w`, evaluations give `crossFactorAvg(toroidalShift x s)`.
   `crossFactorAvgPolyBase d` = `rename Sum.inl (crossFactorAvgPoly d)`:
   always evaluates to `crossFactorAvg(x)`.
3. `diffPoly w` = shifted - base. A single witness point `(x=0, s_k=1/2+
   (w k?1:0))` shows `diffPoly w ≠ 0` for ALL `w` simultaneously (the
   `1/2` value eliminates the `w`-dependence in the shiftSubst).
4. By `mvPolynomial_ae_ne_zero_of_ne_zero_measure` (with
   `uniformOnUnitInterval`, which is atomless and a probability measure),
   the zero set of `diffPoly w` is null under the product-uniform measure
   on `(Fin d ⊕ Fin d → ℝ)`.
5. The full equality event (restricted to the measure's support `[0,1)^d × [0,1)^d`,
   which is co-null) is contained in the union of the `2^d` region-wise zero sets.
   Since each is null and the union is finite, the equality event is null.
6. The `omegaBarSqD` reduction `omegaBarSqD [x] = 1/2^d - 2·crossFactorAvg(x)
   + (1/3)^d` (from `pairFactorAvg_diag`) gives:
   `omegaBarSqD(shifted) - omegaBarSqD(original) = -2·(crossFactorAvg(shifted)
   - crossFactorAvg(original))`, so the difference statistic's atom at 0
   is resolved.
7. Wiring into `allStats_rand_no_ties`'s `hAtomless` for `i=0, j=b.succ`:
   marginalize the full `(data, all B shifts)` measure to `(data, shift b)`,
   apply the above.

**What this file does NOT establish.** General `n` (off-diagonal `max` kinks
need polytope decomposition; still open). Two-shift comparisons (`T_{b1.succ}`
vs `T_{b2.succ}` with two different shifts) are now closed in the companion
file `ToroidalShiftTwoShiftRegionDecomposition.lean`, which combines with
this file's results to fully discharge `hAtomless` at `n = 1` for any `B`
(`allStats_rand_no_ties_n1`).

Roadmap:
- ✔ `shiftSubst`, `crossFactorAvgPolyShifted`, `crossFactorAvgPolyBase`, `diffPoly` — polynomial definitions
- ✔ `diffPoly_ne_zero` — the core algebraic fact (uniform across all 2^d patterns)
- ✔ `toroidalShift_eq_on_region` — geometry → algebra bridge
- ✔ `eval_crossFactorAvgPolyShifted` / `eval_crossFactorAvgPolyBase` / `eval_shiftSubst_pair` — evaluation identities
- ✔ `crossFactorAvg_diff_ae_null` — the core nullity result
- ✔ `crossFactorAvg_diff_ae_null_prod` — version on product measure (for wiring convenience)
- ✔ `omegaBarSqD_n1_simplify` — the n=1 formula
- ✔ `omegaBarSqD_n1_diff_null_prod` — the n=1 `omegaBarSqD`-difference nullity, on the product measure
- ✔ `hAtomless_zero_succ_n1` / `hAtomless_succ_zero_n1` — genuinely wired into `allStats_rand_no_ties`'s
  `hAtomless` shape (both directions) for the `(0, c.succ)` pair, any `B`
- ✔ `allStats_rand_no_ties_n1_B1` — fully discharges `allStats_rand_no_ties`'s conclusion for `n = 1, B = 1`
  (the only case where `hAtomless`'s pair set is *entirely* `(0, c.succ)`/`(c.succ, 0)`, so nothing is left open)
-/

import Mathlib
import SteinGate.CvM.GeneralDCvMOmegaBarComputingFormula
import SteinGate.Spatial.CrossFactorAvgPolynomial
import SteinGate.Spatial.MvPolynomialMeasureZero
import SteinGate.Spatial.ToroidalShiftBootstrap

open MeasureTheory MvPolynomial SteinGate

namespace SteinGate

/-! ### Polynomial definitions for the region decomposition

Variables of type `Fin d ⊕ Fin d`: `Sum.inl k` for the data coordinate `x_k`
and `Sum.inr k` for the shift coordinate `s_k`. -/

/-- The substitution polynomial for wrap pattern `w` at coordinate `k`:
`x_k + s_k - (1 if w k else 0)`. On region `w`, this equals `toroidalShift x s`
componentwise. -/
noncomputable def shiftSubst {d : ℕ} (w : Fin d → Bool) (k : Fin d) :
    MvPolynomial (Fin d ⊕ Fin d) ℝ :=
  X (Sum.inl k) + X (Sum.inr k) - C (if w k then (1:ℝ) else 0)

/-- The shifted `crossFactorAvg` polynomial on wrap pattern `w`: bind the
shift substitution into `crossFactorAvgPoly d`. Evaluated at `(x, s)` on
region `w`, this equals `crossFactorAvg(toroidalShift x s)`. -/
noncomputable def crossFactorAvgPolyShifted {d : ℕ} (w : Fin d → Bool) :
    MvPolynomial (Fin d ⊕ Fin d) ℝ :=
  MvPolynomial.bind₁ (shiftSubst w) (crossFactorAvgPoly d)

/-- The base (unshifted) `crossFactorAvg` polynomial, renamed to the sum type.
Always evaluates to `crossFactorAvg(x)`; the `Sum.inr` (shift) coordinates are
ignored. -/
noncomputable def crossFactorAvgPolyBase (d : ℕ) : MvPolynomial (Fin d ⊕ Fin d) ℝ :=
  MvPolynomial.rename Sum.inl (crossFactorAvgPoly d)

/-- The difference polynomial: `shifted(x,s) - base(x)`. Nonzero for `d > 0`
and ANY wrap pattern `w`. -/
noncomputable def diffPoly {d : ℕ} (w : Fin d → Bool) : MvPolynomial (Fin d ⊕ Fin d) ℝ :=
  crossFactorAvgPolyShifted w - crossFactorAvgPolyBase d

/-! ### The diffPoly is nonzero, uniformly across all 2^d wrap patterns -/

/-- At the witness point `(x=0, s_k = 1/2 + (if w k then 1 else 0))`, the
shiftSubst evaluates to `1/2` regardless of `w k`. The `w k` appears twice
(in `s_k` and in the `-C(…)` term) and they cancel. -/
theorem eval_shiftSubst_witness {d : ℕ} (w : Fin d → Bool) (k : Fin d) :
    eval (Sum.elim (fun _ : Fin d => (0:ℝ)) (fun k => 1/2 + (if w k then (1:ℝ) else 0)))
      (shiftSubst w k) = (1/2 : ℝ) := by
  unfold shiftSubst
  simp

/-- **The difference polynomial is nonzero for `d > 0`**, uniformly across all
`2^d` wrap patterns. Uses a single witness point: at `x = 0` (base =
`(1/4)^d`) and `s_k = 1/2 + (w k ? 1 : 0)` (shifted = `(3/8)^d`). -/
theorem diffPoly_ne_zero {d : ℕ} (hd : 0 < d) (w : Fin d → Bool) : diffPoly (d := d) w ≠ 0 := by
  set z : Fin d ⊕ Fin d → ℝ :=
    Sum.elim (fun _ => (0:ℝ)) (fun k => 1/2 + (if w k then (1:ℝ) else 0)) with hzdef
  intro h
  have heval : eval z (diffPoly w) = 0 := by rw [h]; simp
  unfold diffPoly at heval
  rw [eval_sub] at heval
  have h1 : eval z (crossFactorAvgPolyShifted w) = crossFactorAvg (fun _ : Fin d => (1/2:ℝ)) := by
    unfold crossFactorAvgPolyShifted
    calc
      (aeval z) ((bind₁ (shiftSubst w)) (crossFactorAvgPoly d))
          = (aeval (fun k => eval z (shiftSubst w k))) (crossFactorAvgPoly d) := by
        rw [aeval_bind₁]
        simp only [aeval_eq_eval]
      _ = eval (fun _ : Fin d => (1/2 : ℝ)) (crossFactorAvgPoly d) := by
        rw [show (fun k => eval z (shiftSubst w k)) = (fun _ : Fin d => (1/2:ℝ)) from
          funext (eval_shiftSubst_witness w)]
        rfl
      _ = crossFactorAvg (fun _ : Fin d => (1/2:ℝ)) := eval_crossFactorAvgPoly d _
  have h2 : eval z (crossFactorAvgPolyBase d) = crossFactorAvg (fun _ : Fin d => (0:ℝ)) := by
    unfold crossFactorAvgPolyBase
    rw [eval_rename]
    exact eval_crossFactorAvgPoly d _
  rw [h1, h2] at heval
  exact crossFactorAvg_not_const d hd (sub_eq_zero.mp heval)

/-! ### The geometric toroidal shift simplifies on each wrap region -/

/-- On the region where `x, t ∈ [0,1)^d` and the wrap pattern is `w`
(`w k = true` iff `x k + t k ≥ 1`), the toroidal shift simplifies to the
linear expression `x + t - (w ? 1 : 0)`. -/
theorem toroidalShift_eq_on_region {d : ℕ} (x t : Fin d → ℝ)
    (hx : ∀ k, x k ∈ Set.Ico (0:ℝ) 1) (ht : ∀ k, t k ∈ Set.Ico (0:ℝ) 1) (w : Fin d → Bool)
    (hw : ∀ k, (1 ≤ x k + t k) ↔ w k = true) :
    toroidalShift x t = fun k => x k + t k - (if w k then 1 else 0) := by
  funext k
  unfold toroidalShift
  rcases Bool.eq_false_or_eq_true (w k) with htrue | hfalse
  · -- w k = true: the coordinate wraps, so 1 ≤ x k + t k < 2
    have h1 : (1:ℝ) ≤ x k + t k := (hw k).mpr htrue
    simp only [htrue, ite_true]
    have h2 : x k + t k < 2 := by linarith [(hx k).2, (ht k).2]
    have hshift : Int.fract (x k + t k) = Int.fract ((x k + t k - 1) + (1:ℤ)) := by norm_num
    rw [hshift, Int.fract_add_intCast]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  · -- w k = false: no wrap, so x k + t k < 1
    have hlt : x k + t k < 1 := by
      by_contra hge
      push Not at hge
      have htrue2 : w k = true := (hw k).mp hge
      rw [hfalse] at htrue2
      exact absurd htrue2 (by decide)
    simp only [hfalse, Bool.false_eq_true, ite_false, sub_zero]
    exact Int.fract_eq_self.mpr ⟨by linarith [(hx k).1, (ht k).1], hlt⟩

/-! ### Evaluation identities -/

/-- The shifted polynomial evaluates via the `aeval_bind₁` identity. -/
theorem eval_crossFactorAvgPolyShifted {d : ℕ} (w : Fin d → Bool) (z : Fin d ⊕ Fin d → ℝ) :
    eval z (crossFactorAvgPolyShifted w) =
      eval (fun k => eval z (shiftSubst w k)) (crossFactorAvgPoly d) := by
  unfold crossFactorAvgPolyShifted
  show (aeval z) ((bind₁ (shiftSubst w)) (crossFactorAvgPoly d))
      = (aeval (fun k => eval z (shiftSubst w k))) (crossFactorAvgPoly d)
  rw [aeval_bind₁]
  simp only [aeval_eq_eval]

/-- The base polynomial ignores the `Sum.inr` coordinates. -/
theorem eval_crossFactorAvgPolyBase (d : ℕ) (z : Fin d ⊕ Fin d → ℝ) :
    eval z (crossFactorAvgPolyBase d) = crossFactorAvg (fun k => z (Sum.inl k)) := by
  unfold crossFactorAvgPolyBase
  rw [eval_rename]
  exact eval_crossFactorAvgPoly d _

/-- `shiftSubst w k` evaluated at the pair `(x, s)`. -/
theorem eval_shiftSubst_pair {d : ℕ} (w : Fin d → Bool) (x s : Fin d → ℝ) (k : Fin d) :
    eval (Sum.elim x s) (shiftSubst w k) = x k + s k - (if w k then (1:ℝ) else 0) := by
  unfold shiftSubst
  simp

/-! ### The key bridge lemma: on the interior of the unit cube, the equality
`crossFactorAvg(toroidalShift…) = crossFactorAvg(original)` is equivalent to
the vanishing of the corresponding `diffPoly w`.

Here `w` is the canonical wrap pattern determined by `(x, s)`:
`w k = true` iff `x k + s k ≥ 1`. -/

/-- Wrap pattern of a pair `(x, s)` in the unit cube interior. -/
noncomputable def wrapPattern {d : ℕ} (x s : Fin d → ℝ) : Fin d → Bool :=
  fun k => decide (1 ≤ x k + s k)

theorem wrapPattern_spec {d : ℕ} (x s : Fin d → ℝ) (k : Fin d) :
    (1 ≤ x k + s k) ↔ wrapPattern x s k = true := by
  simp [wrapPattern]

/-- On the unit cube interior (all coordinates in `[0,1)`), the equality
`crossFactorAvg(toroidalShift x s) = crossFactorAvg(x)` is exactly
`diffPoly (wrapPattern x s) (x,s) = 0`. -/
theorem crossFactorAvg_diff_eq_zero_iff_on_interior {d : ℕ} (x s : Fin d → ℝ)
    (hx : ∀ k, x k ∈ Set.Ico (0:ℝ) 1) (hs : ∀ k, s k ∈ Set.Ico (0:ℝ) 1) :
    (crossFactorAvg (toroidalShift x s) = crossFactorAvg x) ↔
    (eval (Sum.elim x s) (diffPoly (wrapPattern x s)) = 0) := by
  set z := Sum.elim x s with hzdef
  set w := wrapPattern x s with hwdef
  have hw_spec : ∀ k, (1 ≤ x k + s k) ↔ w k = true := wrapPattern_spec x s
  have h_toroidal : toroidalShift x s = fun k => x k + s k - (if w k then 1 else 0) :=
    toroidalShift_eq_on_region x s hx hs w hw_spec
  have h_eval_shifted : eval z (crossFactorAvgPolyShifted w) =
      crossFactorAvg (toroidalShift x s) := by
    rw [eval_crossFactorAvgPolyShifted, h_toroidal]
    rw [show (fun k => eval z (shiftSubst w k)) =
      (fun k => x k + s k - (if w k then 1 else 0)) from funext (eval_shiftSubst_pair w x s)]
    rw [eval_crossFactorAvgPoly d]
  have h_eval_base : eval z (crossFactorAvgPolyBase d) = crossFactorAvg x := by
    rw [eval_crossFactorAvgPolyBase d z]
    rfl
  unfold diffPoly
  rw [eval_sub, h_eval_shifted, h_eval_base]
  constructor
  · intro h; rw [h]; simp
  · intro h; linarith

/-! ### Measure-theoretic core: the difference is a.e. nonzero

We work on `Measure.pi fun _ : Fin d ⊕ Fin d => uniformOnUnitInterval`,
which is the product-uniform measure on the `(Fin d → ℝ) × (Fin d → ℝ)`
pair space (after the canonical `sumPiEquivProdPi` isomorphism). -/

/-- The `good` subset of the measure space: all coordinates lie in the
half-open interval `[0,1)`, not just `[0,1]`. The boundary `{0,1}` has
measure zero under `uniformOnUnitInterval`. -/
def goodSet (d : ℕ) : Set (Fin d ⊕ Fin d → ℝ) :=
  {z | (∀ k : Fin d, z (Sum.inl k) ∈ Set.Ico (0:ℝ) 1) ∧
       (∀ k : Fin d, z (Sum.inr k) ∈ Set.Ico (0:ℝ) 1)}

lemma goodSet_ae (d : ℕ) : ∀ᵐ z ∂(Measure.pi fun _ : Fin d ⊕ Fin d => uniformOnUnitInterval),
    z ∈ goodSet d := by
  have h1 : ∀ᵐ z ∂(Measure.pi fun _ : Fin d ⊕ Fin d => uniformOnUnitInterval),
      ∀ k : Fin d, z (Sum.inl k) ∈ Set.Ico (0:ℝ) 1 := by
    rw [ae_all_iff]
    intro k
    have h : ∀ᵐ x : ℝ ∂uniformOnUnitInterval, x ∈ Set.Ico (0:ℝ) 1 := by
      rw [uniformOnUnitInterval_eq_restrict_Ico]
      exact ae_restrict_mem measurableSet_Ico
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d ⊕ Fin d => uniformOnUnitInterval)
      (i := Sum.inl k)).eventually h
  have h2 : ∀ᵐ z ∂(Measure.pi fun _ : Fin d ⊕ Fin d => uniformOnUnitInterval),
      ∀ k : Fin d, z (Sum.inr k) ∈ Set.Ico (0:ℝ) 1 := by
    rw [ae_all_iff]
    intro k
    have h : ∀ᵐ x : ℝ ∂uniformOnUnitInterval, x ∈ Set.Ico (0:ℝ) 1 := by
      rw [uniformOnUnitInterval_eq_restrict_Ico]
      exact ae_restrict_mem measurableSet_Ico
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d ⊕ Fin d => uniformOnUnitInterval)
      (i := Sum.inr k)).eventually h
  filter_upwards [h1, h2] with z hz1 hz2
  exact ⟨hz1, hz2⟩

set_option maxHeartbeats 400000 in
/-- **Core nullity theorem.** For `d > 0`, under the product-uniform measure on
`(Fin d ⊕ Fin d → ℝ)` (i.e., on the pair `(data point, shift vector)`), the
set where `crossFactorAvg` of the toroidally-shifted point equals
`crossFactorAvg` of the original point has measure zero. -/
theorem crossFactorAvg_diff_ae_null (d : ℕ) (hd : 0 < d) :
    (Measure.pi fun _ : Fin d ⊕ Fin d => uniformOnUnitInterval)
      {z : Fin d ⊕ Fin d → ℝ |
        crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr k)))
        = crossFactorAvg (fun k => z (Sum.inl k))} = 0 := by
  let μ := Measure.pi fun _ : Fin d ⊕ Fin d => uniformOnUnitInterval
  set E : Set (Fin d ⊕ Fin d → ℝ) :=
    {z | crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr k)))
        = crossFactorAvg (fun k => z (Sum.inl k))} with hEdef
  set G : Set (Fin d ⊕ Fin d → ℝ) := goodSet d with hGdef
  have hG_ae : ∀ᵐ z ∂μ, z ∈ G := goodSet_ae d
  have hGc_null : μ (Gᶜ) = 0 := by
    rw [ae_iff] at hG_ae
    exact hG_ae
  -- For each wrap pattern w, the set where diffPoly w vanishes is null.
  have h_diffPoly_null (w : Fin d → Bool) : μ {z | eval z (diffPoly w) = 0} = 0 := by
    have hp_ne : diffPoly (d := d) w ≠ 0 := diffPoly_ne_zero hd w
    exact mvPolynomial_ae_ne_zero_of_ne_zero_measure_fintype uniformOnUnitInterval
      (Fin d ⊕ Fin d) (diffPoly w) hp_ne
  -- On G, the equality E is contained in the union of the diffPoly zero sets.
  have h_containment : E ∩ G ⊆ ⋃ (w : Fin d → Bool), {z : Fin d ⊕ Fin d → ℝ | eval z (diffPoly w) = 0} := by
    intro z hz
    rcases hz with ⟨hzE, hzG⟩
    -- Extract data and shift vectors from z
    set x := fun k : Fin d => z (Sum.inl k) with hxdef
    set s := fun k : Fin d => z (Sum.inr k) with hsdef
    have hz_split : z = Sum.elim x s := by
      ext i; rcases i with (k | k) <;> simp [hxdef, hsdef]
    -- From hzG, get that x and s are in [0,1)^d
    have hx_Ico : ∀ k, x k ∈ Set.Ico (0:ℝ) 1 := hzG.1
    have hs_Ico : ∀ k, s k ∈ Set.Ico (0:ℝ) 1 := hzG.2
    -- hzE says crossFactorAvg(toroidalShift x s) = crossFactorAvg x
    have h_eq : crossFactorAvg (toroidalShift x s) = crossFactorAvg x := hzE
    -- Apply the bridge lemma to get diffPoly = 0 at z
    have h_diff_zero : eval (Sum.elim x s) (diffPoly (wrapPattern x s)) = 0 :=
      ((crossFactorAvg_diff_eq_zero_iff_on_interior x s hx_Ico hs_Ico).mp h_eq)
    -- The wrap pattern w for this (x,s) is the witness
    refine Set.mem_iUnion.mpr ⟨wrapPattern x s, ?_⟩
    rw [Set.mem_ofPred_eq, hz_split]
    exact h_diff_zero
  -- Now: μ(E) = μ(E ∩ G) + μ(E ∩ Gᶜ) ≤ μ(E ∩ G) + μ(Gᶜ)
  -- and E ∩ G ⊆ ⋃_w S_w, so μ(E ∩ G) ≤ μ(⋃_w S_w) ≤ ∑_w μ(S_w) = 0.
  have h_union_null : μ (⋃ (w : Fin d → Bool), {z | eval z (diffPoly w) = 0}) = 0 :=
    measure_iUnion_null h_diffPoly_null
  have h_inter_null : μ (E ∩ G) = 0 :=
    measure_mono_null h_containment h_union_null
  have hG_meas : MeasurableSet G := by
    unfold G goodSet
    have h1 : MeasurableSet
        {z : Fin d ⊕ Fin d → ℝ | ∀ k : Fin d, z (Sum.inl k) ∈ Set.Ico (0:ℝ) 1} := by
      have hset : {z : Fin d ⊕ Fin d → ℝ | ∀ k : Fin d, z (Sum.inl k) ∈ Set.Ico (0:ℝ) 1}
          = ⋂ k : Fin d, (fun z : Fin d ⊕ Fin d → ℝ => z (Sum.inl k)) ⁻¹' Set.Ico (0:ℝ) 1 := by
        ext z; simp
      rw [hset]
      exact MeasurableSet.iInter (fun k => (measurable_pi_apply (Sum.inl k)) measurableSet_Ico)
    have h2 : MeasurableSet
        {z : Fin d ⊕ Fin d → ℝ | ∀ k : Fin d, z (Sum.inr k) ∈ Set.Ico (0:ℝ) 1} := by
      have hset : {z : Fin d ⊕ Fin d → ℝ | ∀ k : Fin d, z (Sum.inr k) ∈ Set.Ico (0:ℝ) 1}
          = ⋂ k : Fin d, (fun z : Fin d ⊕ Fin d → ℝ => z (Sum.inr k)) ⁻¹' Set.Ico (0:ℝ) 1 := by
        ext z; simp
      rw [hset]
      exact MeasurableSet.iInter (fun k => (measurable_pi_apply (Sum.inr k)) measurableSet_Ico)
    exact h1.inter h2
  have hE_le : μ E ≤ 0 := calc
    μ E = μ (E ∩ G) + μ (E \ G) := (measure_inter_add_sdiff E hG_meas).symm
    _ ≤ μ (E ∩ G) + μ (Gᶜ) := by
      gcongr
      rw [Set.sdiff_eq_compl_inter]
      exact Set.inter_subset_left
    _ = μ (E ∩ G) + 0 := by rw [hGc_null]
    _ = 0 := by rw [h_inter_null, add_zero]
  exact nonpos_iff_eq_zero.mp hE_le

/-! ### Version on the product measure (for convenience in wiring)

`(Measure.pi fun _ : Fin d => uniformOnUnitInterval).prod
 (Measure.pi fun _ : Fin d => uniformOnUnitInterval)` is isomorphic to
`Measure.pi fun _ : Fin d ⊕ Fin d => uniformOnUnitInterval` via
`MeasurableEquiv.sumPiEquivProdPi`. We produce the product-measure
version so callers don't need to reindex. -/

/-- `sumPiEquivProdPi` gives `(Fin d ⊕ Fin d → ℝ) ≃ᵐ (Fin d → ℝ) × (Fin d → ℝ)`.
It is measure-preserving for the product-uniform measures. -/
theorem crossFactorAvg_diff_ae_null_prod (d : ℕ) (hd : 0 < d) :
    ((Measure.pi fun _ : Fin d => uniformOnUnitInterval).prod
     (Measure.pi fun _ : Fin d => uniformOnUnitInterval))
      {p : (Fin d → ℝ) × (Fin d → ℝ) |
        crossFactorAvg (toroidalShift p.1 p.2) = crossFactorAvg p.1} = 0 := by
  let ν := (Measure.pi fun _ : Fin d => uniformOnUnitInterval).prod
    (Measure.pi fun _ : Fin d => uniformOnUnitInterval)
  let μ := Measure.pi fun _ : Fin d ⊕ Fin d => uniformOnUnitInterval
  set e : (Fin d ⊕ Fin d → ℝ) ≃ᵐ (Fin d → ℝ) × (Fin d → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => ℝ) with hedef
  have he_mp : MeasurePreserving e μ ν :=
    measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => uniformOnUnitInterval)
  have hset_eq : {p : (Fin d → ℝ) × (Fin d → ℝ) |
        crossFactorAvg (toroidalShift p.1 p.2) = crossFactorAvg p.1}
      = e '' {z : Fin d ⊕ Fin d → ℝ |
        crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr k)))
        = crossFactorAvg (fun k => z (Sum.inl k))} := by
    ext p
    constructor
    · intro hp
      refine ⟨Sum.elim p.1 p.2, ?_, ?_⟩
      · exact hp
      · rfl
    · rintro ⟨z, hz, rfl⟩
      have : e z = (fun k => z (Sum.inl k), fun k => z (Sum.inr k)) := by
        rw [hedef]; rfl
      rw [this]
      exact hz
  rw [hset_eq]
  have hcont_crossFactorAvg : Continuous (crossFactorAvg : (Fin d → ℝ) → ℝ) := by
    rw [show (crossFactorAvg : (Fin d → ℝ) → ℝ) = fun x => eval x (crossFactorAvgPoly d) from
      funext (fun x => (eval_crossFactorAvgPoly d x).symm)]
    exact (crossFactorAvgPoly d).continuous_eval
  have hmeas_shift : Measurable (fun z : Fin d ⊕ Fin d → ℝ =>
      toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr k))) := by
    apply measurable_pi_lambda
    intro k
    unfold toroidalShift
    fun_prop
  have h1 : Measurable (fun z : Fin d ⊕ Fin d → ℝ =>
      crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr k)))) :=
    hcont_crossFactorAvg.measurable.comp hmeas_shift
  have h2 : Measurable (fun z : Fin d ⊕ Fin d → ℝ => crossFactorAvg (fun k => z (Sum.inl k))) :=
    hcont_crossFactorAvg.measurable.comp
      (Measurable.of_eval (fun k => measurable_pi_apply (Sum.inl k)))
  have h_meas : MeasurableSet
      {z : Fin d ⊕ Fin d → ℝ |
        crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr k)))
        = crossFactorAvg (fun k => z (Sum.inl k))} := by
    have hset_eq2 : {z : Fin d ⊕ Fin d → ℝ |
        crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr k)))
        = crossFactorAvg (fun k => z (Sum.inl k))}
        = (fun z : Fin d ⊕ Fin d → ℝ =>
            crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr k)))
            - crossFactorAvg (fun k => z (Sum.inl k))) ⁻¹' {0} := by
      ext z; simp [sub_eq_zero]
    rw [hset_eq2]
    exact (h1.sub h2) (measurableSet_singleton 0)
  -- Use MeasurePreserving to transfer the nullity result
  have he_symm_mp : MeasurePreserving e.symm ν μ := he_mp.symm e
  have himg_eq : e '' {z : Fin d ⊕ Fin d → ℝ |
        crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr k)))
        = crossFactorAvg (fun k => z (Sum.inl k))}
      = e.symm ⁻¹' {z : Fin d ⊕ Fin d → ℝ |
        crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr k)))
        = crossFactorAvg (fun k => z (Sum.inl k))} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨e.symm y, hy, by simp⟩
  have h_image : ν (e '' {z : Fin d ⊕ Fin d → ℝ |
        crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr k)))
        = crossFactorAvg (fun k => z (Sum.inl k))})
      = μ {z : Fin d ⊕ Fin d → ℝ |
        crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr k)))
        = crossFactorAvg (fun k => z (Sum.inl k))} := by
    rw [himg_eq, ← Measure.map_apply he_symm_mp.measurable h_meas, he_symm_mp.map_eq]
  rw [h_image, crossFactorAvg_diff_ae_null d hd]

/-! ### Wiring into `omegaBarSqD` for n=1

For a single data point `a : Fin d → ℝ`, the statistic simplifies via
`pairFactorAvg_diag`: `omegaBarSqD [a] = 1/2^d - 2·crossFactorAvg(a) + (1/3)^d`.
So the difference between shifted and original is
`-2·(crossFactorAvg(shifted) - crossFactorAvg(original))`. -/

/-- The computing formula for `n = 1` data point in the unit cube. Combines
`omegaBarSqD_computing_formula` (which needs `InCube`) with `pairFactorAvg_diag`
(the diagonal pair-average is the constant `1/2^d`). -/
theorem omegaBarSqD_n1_simplify {d : ℕ} (a : Fin d → ℝ)
    (ha : ∀ k, a k ∈ Set.Icc (0:ℝ) 1) :
    omegaBarSqD (fun (_ : Fin 1) => a) =
      (1 / (2:ℝ)^d) - 2 * crossFactorAvg a + ((1:ℝ)/3)^d := by
  have hInCube : InCube (fun (_ : Fin 1) => a) := fun _ k => ha k
  rw [omegaBarSqD_computing_formula (fun (_ : Fin 1) => a) hInCube]
  simp [pairFactorAvg_diag]

/-- `toroidalShift` output is always `InCube` (the range of `Int.fract` is `[0,1)`). -/
lemma toroidalShift_InCube {d : ℕ} (x s : Fin d → ℝ) : InCube (fun (_ : Fin 1) => toroidalShift x s) := by
  unfold InCube
  intro i k
  -- i is the unique element of Fin 1
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  show toroidalShift x s k ∈ Set.Icc (0:ℝ) 1
  unfold toroidalShift
  exact ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩

/-- The `omegaBarSqD` difference between toroidally-shifted and original is
`-2·(crossFactorAvg(toroidalShift x s) - crossFactorAvg(x))`, **provided `x`
itself lies in the unit cube** (`toroidalShift x s` always does, automatically).
In particular, the difference vanishes exactly when the `crossFactorAvg`
values coincide. -/
theorem omegaBarSqD_n1_diff_formula {d : ℕ} (x s : Fin d → ℝ)
    (hx : ∀ k, x k ∈ Set.Icc (0:ℝ) 1) :
    omegaBarSqD (fun (_ : Fin 1) => toroidalShift x s) - omegaBarSqD (fun (_ : Fin 1) => x)
    = -2 * (crossFactorAvg (toroidalShift x s) - crossFactorAvg x) := by
  have h_obs : omegaBarSqD (fun (_ : Fin 1) => x) =
      (1 / (2:ℝ)^d) - 2 * crossFactorAvg x + ((1:ℝ)/3)^d :=
    omegaBarSqD_n1_simplify x hx
  have h_shifted : omegaBarSqD (fun (_ : Fin 1) => toroidalShift x s) =
      (1 / (2:ℝ)^d) - 2 * crossFactorAvg (toroidalShift x s) + ((1:ℝ)/3)^d := by
    have h_inCube : InCube (fun (_ : Fin 1) => toroidalShift x s) := toroidalShift_InCube x s
    rw [omegaBarSqD_computing_formula (fun (_ : Fin 1) => toroidalShift x s) h_inCube]
    simp [pairFactorAvg_diag]
  rw [h_obs, h_shifted]
  ring

/-- **For n=1, the pushforward of the product-uniform measure under
`omegaBarSqD(shifted) - omegaBarSqD(original)` has no atom at 0.**
This is the key step toward discharging `hAtomless` for the (0, b.succ) pair. -/
theorem omegaBarSqD_n1_diff_null_prod (d : ℕ) (hd : 0 < d) :
    ((Measure.pi fun _ : Fin d => uniformOnUnitInterval).prod
     (Measure.pi fun _ : Fin d => uniformOnUnitInterval))
      {p : (Fin d → ℝ) × (Fin d → ℝ) |
        omegaBarSqD (fun (_ : Fin 1) => toroidalShift p.1 p.2)
        = omegaBarSqD (fun (_ : Fin 1) => p.1)} = 0 := by
  let ν := (Measure.pi fun _ : Fin d => uniformOnUnitInterval).prod
    (Measure.pi fun _ : Fin d => uniformOnUnitInterval)
  -- `hdiff` only holds for `x` in the unit cube (`omegaBarSqD_n1_diff_formula` needs
  -- `InCube`), so we restrict to the a.e.-full set `G2` where `p.1 ∈ [0,1]^d`.
  have hdiff : ∀ (x s : Fin d → ℝ), (∀ k, x k ∈ Set.Icc (0:ℝ) 1) →
      (omegaBarSqD (fun (_ : Fin 1) => toroidalShift x s) = omegaBarSqD (fun (_ : Fin 1) => x) ↔
      crossFactorAvg (toroidalShift x s) = crossFactorAvg x) := by
    intro x s hx
    have h := omegaBarSqD_n1_diff_formula x s hx
    constructor
    · intro heq; rw [heq, sub_self] at h; linarith
    · intro heq; rw [heq] at h; simp at h; exact sub_eq_zero.mp h
  set F : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
      {p | omegaBarSqD (fun (_ : Fin 1) => toroidalShift p.1 p.2)
        = omegaBarSqD (fun (_ : Fin 1) => p.1)} with hFdef
  set C : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
      {p | crossFactorAvg (toroidalShift p.1 p.2) = crossFactorAvg p.1} with hCdef
  set G2 : Set ((Fin d → ℝ) × (Fin d → ℝ)) := {p | ∀ k, p.1 k ∈ Set.Icc (0:ℝ) 1} with hG2def
  -- `G2` is a.e.-full: `p.1` is drawn from `uniformOnUnitInterval`, a.e. in `[0,1)`.
  have h1 : ∀ᵐ x : Fin d → ℝ ∂(Measure.pi fun _ : Fin d => uniformOnUnitInterval),
      ∀ k, x k ∈ Set.Icc (0:ℝ) 1 := by
    rw [ae_all_iff]
    intro k
    have h : ∀ᵐ y : ℝ ∂uniformOnUnitInterval, y ∈ Set.Icc (0:ℝ) 1 := by
      rw [uniformOnUnitInterval_eq_restrict_Ico]
      filter_upwards [ae_restrict_mem measurableSet_Ico] with y hy
      exact ⟨hy.1, le_of_lt hy.2⟩
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => uniformOnUnitInterval)
      (i := k)).eventually h
  have hfst_mp : MeasurePreserving (Prod.fst : (Fin d → ℝ) × (Fin d → ℝ) → Fin d → ℝ) ν
      (Measure.pi fun _ : Fin d => uniformOnUnitInterval) := measurePreserving_fst
  have h_tendsto : Filter.Tendsto Prod.fst (ae ν)
      (ae (Measure.pi fun _ : Fin d => uniformOnUnitInterval)) := by
    have := Measure.tendsto_ae_map (μ := ν) hfst_mp.measurable.aemeasurable
    rwa [hfst_mp.map_eq] at this
  have hG2_ae : ∀ᵐ p ∂ν, p ∈ G2 := h_tendsto.eventually h1
  have hG2c_null : ν (G2ᶜ) = 0 := by
    rw [ae_iff] at hG2_ae
    exact hG2_ae
  have hC_null : ν C = 0 := crossFactorAvg_diff_ae_null_prod d hd
  have hF_subset : F ⊆ C ∪ G2ᶜ := by
    intro p hp
    by_cases hg : p ∈ G2
    · left; exact (hdiff p.1 p.2 hg).mp hp
    · right; exact hg
  have hF_le : ν F ≤ 0 := by
    calc ν F ≤ ν (C ∪ G2ᶜ) := measure_mono hF_subset
      _ ≤ ν C + ν (G2ᶜ) := measure_union_le C (G2ᶜ)
      _ = 0 := by rw [hC_null, hG2c_null, add_zero]
  exact nonpos_iff_eq_zero.mp hF_le

/-! ### Wiring into `allStats_rand_no_ties`'s `hAtomless`, for `n = 1`

`omegaBarSqD_n1_diff_null_prod` is a fact about the deterministic pair space
`(Fin d → ℝ) × (Fin d → ℝ)`; `hAtomless` (the free hypothesis of
`allStats_rand_no_ties`, `ToroidalShiftBootstrap.lean`) is stated on the
*joint* `(data, all B shifts)` product space. The bridge is a marginalization:
the difference `allStats p.1 p.2 0 - allStats p.1 p.2 c.succ`, for `n = 1`,
depends only on `p.1` (evaluated at its unique index) and `p.2 c` — not on the
other `B - 1` shift coordinates — so the pushforward law of this difference
under the full joint measure equals the pushforward under just
`(shiftMeasure d).prod (shiftMeasure d)`, via the two independent
`measurePreserving_eval` marginalizations (`Function.eval 0` on the singleton
data index, `Function.eval c` on the shift index). -/

/-- Measurability of the `(0, c.succ)` statistic-difference, for `n = 1`, as a
function of the joint `(data, all `B` shifts)` pair. Factored out so both
`hAtomless_zero_succ_n1` and its symmetric closure `hAtomless_succ_zero_n1`
can reuse it. -/
theorem measurable_allStats_diff_zero_succ_n1 {d B : ℕ} (c : Fin B) :
    Measurable (fun p : (Fin 1 → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
      allStats p.1 p.2 0 - allStats p.1 p.2 c.succ) := by
  have h0 : Measurable (fun p : (Fin 1 → Fin d → ℝ) × (Fin B → Fin d → ℝ) => allStats p.1 p.2 0) :=
    measurable_omegaBarSqD.comp measurable_fst
  have hsucc : Measurable (fun p : (Fin 1 → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
      allStats p.1 p.2 c.succ) := by
    have hshift_meas : Measurable (fun p : (Fin 1 → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
        toroidalShiftDataset p.1 (p.2 c)) := by
      apply measurable_pi_lambda; intro i
      apply measurable_pi_lambda; intro k
      have h1 : Measurable (fun p : (Fin 1 → Fin d → ℝ) × (Fin B → Fin d → ℝ) => p.1 i k) :=
        (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)
      have h2 : Measurable (fun p : (Fin 1 → Fin d → ℝ) × (Fin B → Fin d → ℝ) => p.2 c k) :=
        (measurable_pi_apply k).comp ((measurable_pi_apply c).comp measurable_snd)
      exact measurable_fract.comp (h1.add h2)
    exact measurable_omegaBarSqD.comp hshift_meas
  exact h0.sub hsucc

/-- **`hAtomless` is discharged for `n = 1`, at the `(0, c.succ)` pair.**
Marginalizes the joint `(data, all `B` shifts)` product measure down to
`(data point, shift `c`)` via `measurePreserving_eval` on each factor, then
applies `omegaBarSqD_n1_diff_null_prod`. -/
theorem hAtomless_zero_succ_n1 {d B : ℕ} (hd : 0 < d) (c : Fin B) :
    (((dataMeasure 1 d).prod (Measure.pi fun _ : Fin B => shiftMeasure d)).map
      (fun p : (Fin 1 → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
        allStats p.1 p.2 0 - allStats p.1 p.2 c.succ)) {(0:ℝ)} = 0 := by
  set f : (Fin 1 → Fin d → ℝ) → (Fin d → ℝ) := Function.eval (0 : Fin 1) with hfdef
  set g : (Fin B → Fin d → ℝ) → (Fin d → ℝ) := Function.eval c with hgdef
  have hf : MeasurePreserving f (dataMeasure 1 d) (shiftMeasure d) :=
    measurePreserving_eval (fun _ : Fin 1 => shiftMeasure d) 0
  have hg : MeasurePreserving g (Measure.pi fun _ : Fin B => shiftMeasure d) (shiftMeasure d) :=
    measurePreserving_eval (fun _ : Fin B => shiftMeasure d) c
  have hfg : MeasurePreserving (Prod.map f g)
      ((dataMeasure 1 d).prod (Measure.pi fun _ : Fin B => shiftMeasure d))
      ((shiftMeasure d).prod (shiftMeasure d)) := hf.prod hg
  set φ : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun q =>
      omegaBarSqD (fun _ : Fin 1 => q.1) - omegaBarSqD (fun _ : Fin 1 => toroidalShift q.1 q.2)
    with hφdef
  have hcomp : (fun p : (Fin 1 → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
      allStats p.1 p.2 0 - allStats p.1 p.2 c.succ) = φ ∘ (Prod.map f g) := by
    funext p
    have hp1 : p.1 = fun _ : Fin 1 => p.1 0 :=
      funext (fun i => congrArg p.1 (Subsingleton.elim i 0))
    have hshift : toroidalShiftDataset p.1 (p.2 c)
        = fun _ : Fin 1 => toroidalShift (p.1 0) (p.2 c) :=
      funext (fun i => by rw [show i = (0 : Fin 1) from Subsingleton.elim i 0]; rfl)
    show allStats p.1 p.2 0 - allStats p.1 p.2 c.succ = φ (f p.1, g p.2)
    rw [allStats_zero, allStats_succ]
    show stat p.1 - stat (toroidalShiftDataset p.1 (p.2 c)) = φ (f p.1, g p.2)
    show omegaBarSqD p.1 - omegaBarSqD (toroidalShiftDataset p.1 (p.2 c)) = φ (f p.1, g p.2)
    rw [hshift, hp1]
  rw [hcomp]
  have hφ_meas1 : Measurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) =>
      omegaBarSqD (fun _ : Fin 1 => q.1)) :=
    measurable_omegaBarSqD.comp (Measurable.of_eval (fun _ => measurable_fst))
  have hφ_meas2 : Measurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) =>
      omegaBarSqD (fun _ : Fin 1 => toroidalShift q.1 q.2)) := by
    have hshift_meas : Measurable (fun q : (Fin d → ℝ) × (Fin d → ℝ) => toroidalShift q.1 q.2) := by
      apply measurable_pi_lambda
      intro k
      unfold toroidalShift
      fun_prop
    exact measurable_omegaBarSqD.comp (Measurable.of_eval (fun _ => hshift_meas))
  have hφ_meas : Measurable φ := hφ_meas1.sub hφ_meas2
  rw [← Measure.map_map hφ_meas hfg.measurable, hfg.map_eq,
    Measure.map_apply hφ_meas (measurableSet_singleton (0:ℝ))]
  have hset_eq : φ ⁻¹' {(0:ℝ)}
      = {q : (Fin d → ℝ) × (Fin d → ℝ) |
          omegaBarSqD (fun (_ : Fin 1) => toroidalShift q.1 q.2)
          = omegaBarSqD (fun (_ : Fin 1) => q.1)} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hφdef, sub_eq_zero]
    exact eq_comm
  rw [hset_eq]
  exact omegaBarSqD_n1_diff_null_prod d hd

/-- **Symmetric closure: `hAtomless` at the `(c.succ, 0)` pair too.** The
reversed-order difference is just the negation of the `(0, c.succ)` one, and
negation fixes the zero-set (`{x | -x = 0} = {x | x = 0}`), so nullity
transfers immediately via `Measure.map_map`/`Measure.map_apply` on `Neg.neg`. -/
theorem hAtomless_succ_zero_n1 {d B : ℕ} (hd : 0 < d) (c : Fin B) :
    (((dataMeasure 1 d).prod (Measure.pi fun _ : Fin B => shiftMeasure d)).map
      (fun p : (Fin 1 → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
        allStats p.1 p.2 c.succ - allStats p.1 p.2 0)) {(0:ℝ)} = 0 := by
  have hmeas : Measurable (fun p : (Fin 1 → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
      allStats p.1 p.2 0 - allStats p.1 p.2 c.succ) := measurable_allStats_diff_zero_succ_n1 c
  have hcomp : (fun p : (Fin 1 → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
      allStats p.1 p.2 c.succ - allStats p.1 p.2 0)
      = Neg.neg ∘ (fun p : (Fin 1 → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
          allStats p.1 p.2 0 - allStats p.1 p.2 c.succ) := by
    funext p; show _ = -(_) ; ring
  rw [hcomp, ← Measure.map_map measurable_neg hmeas,
    Measure.map_apply measurable_neg (measurableSet_singleton (0:ℝ))]
  have hneg_pre : (Neg.neg : ℝ → ℝ) ⁻¹' {(0:ℝ)} = {(0:ℝ)} := by
    ext x; simp
  rw [hneg_pre]
  exact hAtomless_zero_succ_n1 hd c

/-- **Full, honest wiring: `allStats_rand_no_ties` fully discharged for `n = 1`,
`B = 1`.** With a single bootstrap replicate, `Fin (B+1) = Fin 2` has only the
two off-diagonal pairs `(0, 1)` and `(1, 0)` — exactly the two directions
covered by `hAtomless_zero_succ_n1`/`hAtomless_succ_zero_n1` — so `hAtomless`
is *completely* available here, with no gap. This is the concrete instance
where the `(0, b.succ)`-pair result actually closes the loop into
`allStats_rand_no_ties`'s conclusion, rather than remaining a standalone
nullity fact. (For `B > 1`, `hAtomless` also needs the `(b₁.succ, b₂.succ)`
pairs — comparisons between two *different* shifted replicates — which this
file does not establish; see the file docstring.) -/
theorem allStats_rand_no_ties_n1_B1 {d : ℕ} (hd : 0 < d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin 1 → Ω → Fin d → ℝ) (shifts : Fin 1 → Ω → Fin d → ℝ)
    (hJoint : MeasurePreserving (fun ω => (fun i k => X i ω k, fun b k => shifts b ω k)) P
      ((dataMeasure 1 d).prod (Measure.pi fun _ : Fin 1 => shiftMeasure d))) :
    ∀ᵐ ω ∂P, ∀ (i j : Fin 2), i ≠ j →
      allStats_rand X shifts i ω ≠ allStats_rand X shifts j ω := by
  refine allStats_rand_no_ties (by norm_num) X shifts hJoint (fun i j hij => ?_)
  fin_cases i <;> fin_cases j <;> simp_all
  · exact hAtomless_zero_succ_n1 hd 0
  · exact hAtomless_succ_zero_n1 hd 0

end SteinGate
