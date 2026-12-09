/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Toroidal shift region decomposition: atomlessness for n=1, two distinct shifts

Plan-id: SB-SAC-B5 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** Extends `ToroidalShiftRegionDecomposition.lean` (which handles
`T₀` vs one shifted replicate `T_{c.succ}`) to the remaining `hAtomless`
obligation at `n = 1`: comparing two *different* shifted replicates
`T_{c1.succ}` vs `T_{c2.succ}` of the same underlying data point, for
`c1 ≠ c2`. This closes `hAtomless` for `n = 1` and *any* `B` (not just
`B = 1`), since every off-diagonal pair `(i, j)` in `Fin (B+1)` is now either
a `(0, ·)`/`(·, 0)` pair (handled in the single-shift file) or a
`(c1.succ, c2.succ)` pair (handled here).

**Proof route (mirrors the single-shift file, one extra shift variable).**
1. Index the polynomial ring by `Fin d ⊕ Fin d ⊕ Fin d` — `Sum.inl k` for the
   shared data coordinate `x_k`, `Sum.inr (Sum.inl k)` for `s1_k`,
   `Sum.inr (Sum.inr k)` for `s2_k`.
2. For each pair of wrap patterns `(w1, w2) : (Fin d → Bool) × (Fin d → Bool)`,
   `shiftSubst1 w1 k` / `shiftSubst2 w2 k` are the region-`w1`/`w2` linear
   substitutions for `toroidalShift x s1` / `toroidalShift x s2`.
3. `diffPoly2 w1 w2 = crossFactorAvgPolyShifted1 w1 - crossFactorAvgPolyShifted2 w2`.
   A single witness point `(x = 0, s1_k = 1/2 + (w1 k?1:0), s2_k = (w2 k?1:0))`
   shows `diffPoly2 w1 w2 ≠ 0` for ALL `4^d` pairs `(w1, w2)` simultaneously:
   `shiftSubst1` evaluates to the constant `1/2` and `shiftSubst2` to the
   constant `0`, regardless of `w1`/`w2`, so `crossFactorAvg` of the two sides
   evaluate to `(3/8)^d` and `(1/4)^d` respectively — the same two values as
   the single-shift file's witness, just reused for a different pair of
   variable groups.
4. By `mvPolynomial_ae_ne_zero_of_ne_zero_measure_fintype`, the zero set of
   `diffPoly2 w1 w2` is null under the product-uniform measure on
   `(Fin d ⊕ Fin d ⊕ Fin d → ℝ)`, for each of the `4^d` pairs.
5. The equality event, restricted to the a.e.-full "good" set (all coordinates
   in `[0,1)`), is contained in the union of the `4^d` region-wise zero sets;
   a finite union of null sets is null.
6. Transport to the product measure `μ.prod (μ.prod μ)` (on `(x, (s1, s2))`)
   via the measure-preserving equivalence `e3` (two `sumPiEquivProdPi`
   applications composed).
7. Wire into `hAtomless` for `i = c1.succ, j = c2.succ` (`c1 ≠ c2`):
   marginalize the joint `(data, all B shifts)` measure to `(data point,
   shift c1, shift c2)` via `measurePreserving_eval` (data) and the new
   `measurePreserving_eval_pair` (two *distinct* shift indices), then apply
   the above.

Roadmap:
- `measurePreserving_eval_pair` — general fact: for `i ≠ j` in a finite index
  type, `(p ↦ (p i, p j))` pushes an independent product measure forward to
  the product of the two marginals. Not `omegaBarSqD`-specific.
- `shiftSubst1`, `shiftSubst2`, `crossFactorAvgPolyShifted1/2`, `diffPoly2` —
  polynomial definitions (three-variable-group analogue of the single-shift
  file's `shiftSubst`/`diffPoly`).
- `diffPoly2_ne_zero` — the core algebraic fact, uniform across all `4^d`
  wrap-pattern pairs.
- `crossFactorAvg_diff_two_shifts_eq_zero_iff_on_interior` — geometry ↔
  algebra bridge for the two-shift comparison.
- `crossFactorAvg_diff_two_shifts_ae_null` / `_prod` — the core nullity
  result and its product-measure transport.
- `omegaBarSqD_n1_two_shifts_diff_formula` / `_null_prod` — wired through the
  `n = 1` computing-formula reduction (`omegaBarSqD_n1_simplify`).
- `hAtomless_succ_succ_n1` — genuinely wired into `allStats_rand_no_ties`'s
  `hAtomless` shape, for the `(c1.succ, c2.succ)` pair, any `B` and `c1 ≠ c2`.
- `allStats_rand_no_ties_n1` — **fully discharges `hAtomless` for `n = 1` and
  any `B`**, combining this file's two-shift result with the single-shift
  file's `hAtomless_zero_succ_n1`/`hAtomless_succ_zero_n1`.

**What this file does NOT establish.** General `n` (the off-diagonal `max`
kinks in `omegaBarSqD`'s computing formula for `n ≥ 2` still need a polytope
decomposition; unrelated to the two-shift issue closed here, which is purely
about `n = 1` with multiple bootstrap replicates). -/
import Mathlib
import SteinGate.Spatial.CrossFactorAvgPolynomial
import SteinGate.Spatial.MvPolynomialMeasureZero
import SteinGate.Spatial.ToroidalShiftBootstrap
import SteinGate.Spatial.ToroidalShiftRegionDecomposition

open MeasureTheory MvPolynomial SteinGate

namespace SteinGate

/-! ### A general measure-theoretic fact: two distinct coordinates of an
independent product measure are jointly independent of their marginals.
Not specific to this file's statistic — a companion to `measurePreserving_eval`
(mathlib has the single-coordinate case; this is its two-coordinate analogue). -/

/-- **Two distinct coordinates of a product measure jointly realize the
product of their marginals.** For `i ≠ j` in a finite index type `ι`, the map
`p ↦ (p i, p j)` pushes `Measure.pi μ` forward to `(μ i).prod (μ j)`. -/
theorem measurePreserving_eval_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {i j : ι} (hij : i ≠ j) :
    MeasurePreserving (fun p : ∀ i, α i => (p i, p j)) (Measure.pi μ) ((μ i).prod (μ j)) := by
  have hmeas : Measurable (fun p : ∀ i, α i => (p i, p j)) :=
    Measurable.prod (measurable_pi_apply i) (measurable_pi_apply j)
  refine ⟨hmeas, ?_⟩
  symm
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.map_apply hmeas (hs.prod ht)]
  set s' : ∀ k, Set (α k) :=
    Function.update (Function.update (fun _ => (Set.univ : Set (α _))) i s) j t with hs'def
  have hsi : s' i = s := by
    rw [hs'def, Function.update_of_ne hij, Function.update_self]
  have hsj : s' j = t := by
    rw [hs'def, Function.update_self]
  have hset : (fun p : ∀ i, α i => (p i, p j)) ⁻¹' (s ×ˢ t) = Set.univ.pi s' := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
    constructor
    · rintro ⟨hpi, hpj⟩
      intro k
      by_cases hkj : k = j
      · subst hkj; rw [hsj]; exact hpj
      · by_cases hki : k = i
        · subst hki; rw [hsi]; exact hpi
        · have : s' k = Set.univ := by
            rw [hs'def, Function.update_of_ne hkj, Function.update_of_ne hki]
          rw [this]; trivial
    · intro h
      refine ⟨?_, ?_⟩
      · have := h i; rwa [hsi] at this
      · have := h j; rwa [hsj] at this
  rw [hset, Measure.pi_pi]
  have hrest : ∀ k ∈ (Finset.univ.erase j).erase i, μ k (s' k) = 1 := by
    intro k hk
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    obtain ⟨hki, hkj, -⟩ := hk
    have heq : s' k = Set.univ := by
      rw [hs'def, Function.update_of_ne hkj, Function.update_of_ne hki]
    rw [heq]
    exact measure_univ
  rw [← Finset.mul_prod_erase Finset.univ (fun k => μ k (s' k)) (Finset.mem_univ j)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase j) (fun k => μ k (s' k))
    (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
  rw [Finset.prod_eq_one hrest, hsi, hsj]
  ring

/-! ### Polynomial definitions for the two-shift region decomposition

Variables of type `Fin d ⊕ Fin d ⊕ Fin d`: `Sum.inl k` for `x_k`,
`Sum.inr (Sum.inl k)` for `s1_k`, `Sum.inr (Sum.inr k)` for `s2_k`. -/

/-- The substitution polynomial for `toroidalShift x s1` on wrap pattern `w1`. -/
noncomputable def shiftSubst1 {d : ℕ} (w1 : Fin d → Bool) (k : Fin d) :
    MvPolynomial (Fin d ⊕ Fin d ⊕ Fin d) ℝ :=
  X (Sum.inl k) + X (Sum.inr (Sum.inl k)) - C (if w1 k then (1:ℝ) else 0)

/-- The substitution polynomial for `toroidalShift x s2` on wrap pattern `w2`. -/
noncomputable def shiftSubst2 {d : ℕ} (w2 : Fin d → Bool) (k : Fin d) :
    MvPolynomial (Fin d ⊕ Fin d ⊕ Fin d) ℝ :=
  X (Sum.inl k) + X (Sum.inr (Sum.inr k)) - C (if w2 k then (1:ℝ) else 0)

/-- `crossFactorAvg(toroidalShift x s1)` on region `w1`. -/
noncomputable def crossFactorAvgPolyShifted1 {d : ℕ} (w1 : Fin d → Bool) :
    MvPolynomial (Fin d ⊕ Fin d ⊕ Fin d) ℝ :=
  MvPolynomial.bind₁ (shiftSubst1 w1) (crossFactorAvgPoly d)

/-- `crossFactorAvg(toroidalShift x s2)` on region `w2`. -/
noncomputable def crossFactorAvgPolyShifted2 {d : ℕ} (w2 : Fin d → Bool) :
    MvPolynomial (Fin d ⊕ Fin d ⊕ Fin d) ℝ :=
  MvPolynomial.bind₁ (shiftSubst2 w2) (crossFactorAvgPoly d)

/-- The difference polynomial for the two-shift comparison: nonzero for
`d > 0` and ANY pair of wrap patterns `(w1, w2)`. -/
noncomputable def diffPoly2 {d : ℕ} (w1 w2 : Fin d → Bool) :
    MvPolynomial (Fin d ⊕ Fin d ⊕ Fin d) ℝ :=
  crossFactorAvgPolyShifted1 w1 - crossFactorAvgPolyShifted2 w2

/-- At the witness point `(x = 0, s1_k = 1/2 + (w1 k?1:0), s2_k = (w2 k?1:0))`,
`shiftSubst1` evaluates to `1/2` and `shiftSubst2` to `0`, regardless of
`w1`/`w2`. -/
theorem eval_shiftSubst1_witness {d : ℕ} (w1 w2 : Fin d → Bool) (k : Fin d) :
    eval (Sum.elim (fun _ : Fin d => (0:ℝ))
      (Sum.elim (fun k => 1/2 + (if w1 k then (1:ℝ) else 0)) (fun k => if w2 k then (1:ℝ) else 0)))
      (shiftSubst1 w1 k) = (1/2 : ℝ) := by
  unfold shiftSubst1
  simp

theorem eval_shiftSubst2_witness {d : ℕ} (w1 w2 : Fin d → Bool) (k : Fin d) :
    eval (Sum.elim (fun _ : Fin d => (0:ℝ))
      (Sum.elim (fun k => 1/2 + (if w1 k then (1:ℝ) else 0)) (fun k => if w2 k then (1:ℝ) else 0)))
      (shiftSubst2 w2 k) = (0 : ℝ) := by
  unfold shiftSubst2
  simp

/-- **The two-shift difference polynomial is nonzero for `d > 0`**, uniformly
across all `4^d` wrap-pattern pairs. Same witness-point idea as the
single-shift file's `diffPoly_ne_zero`: `crossFactorAvg` at the constant
`1/2` point is `(3/8)^d`, at the constant `0` point is `(1/4)^d`, and these
differ for `d > 0`. -/
theorem diffPoly2_ne_zero {d : ℕ} (hd : 0 < d) (w1 w2 : Fin d → Bool) :
    diffPoly2 (d := d) w1 w2 ≠ 0 := by
  set z : Fin d ⊕ Fin d ⊕ Fin d → ℝ :=
    Sum.elim (fun _ => (0:ℝ))
      (Sum.elim (fun k => 1/2 + (if w1 k then (1:ℝ) else 0)) (fun k => if w2 k then (1:ℝ) else 0))
    with hzdef
  intro h
  have heval : eval z (diffPoly2 w1 w2) = 0 := by rw [h]; simp
  unfold diffPoly2 at heval
  rw [eval_sub] at heval
  have h1 : eval z (crossFactorAvgPolyShifted1 w1) = crossFactorAvg (fun _ : Fin d => (1/2:ℝ)) := by
    unfold crossFactorAvgPolyShifted1
    calc
      (aeval z) ((bind₁ (shiftSubst1 w1)) (crossFactorAvgPoly d))
          = (aeval (fun k => eval z (shiftSubst1 w1 k))) (crossFactorAvgPoly d) := by
        rw [aeval_bind₁]
        simp only [aeval_eq_eval]
      _ = eval (fun _ : Fin d => (1/2 : ℝ)) (crossFactorAvgPoly d) := by
        rw [show (fun k => eval z (shiftSubst1 w1 k)) = (fun _ : Fin d => (1/2:ℝ)) from
          funext (eval_shiftSubst1_witness w1 w2)]
        rfl
      _ = crossFactorAvg (fun _ : Fin d => (1/2:ℝ)) := eval_crossFactorAvgPoly d _
  have h2 : eval z (crossFactorAvgPolyShifted2 w2) = crossFactorAvg (fun _ : Fin d => (0:ℝ)) := by
    unfold crossFactorAvgPolyShifted2
    calc
      (aeval z) ((bind₁ (shiftSubst2 w2)) (crossFactorAvgPoly d))
          = (aeval (fun k => eval z (shiftSubst2 w2 k))) (crossFactorAvgPoly d) := by
        rw [aeval_bind₁]
        simp only [aeval_eq_eval]
      _ = eval (fun _ : Fin d => (0 : ℝ)) (crossFactorAvgPoly d) := by
        rw [show (fun k => eval z (shiftSubst2 w2 k)) = (fun _ : Fin d => (0:ℝ)) from
          funext (eval_shiftSubst2_witness w1 w2)]
        rfl
      _ = crossFactorAvg (fun _ : Fin d => (0:ℝ)) := eval_crossFactorAvgPoly d _
  rw [h1, h2] at heval
  exact crossFactorAvg_not_const d hd (sub_eq_zero.mp heval)

/-! ### Evaluation identities -/

theorem eval_crossFactorAvgPolyShifted1 {d : ℕ} (w1 : Fin d → Bool) (z : Fin d ⊕ Fin d ⊕ Fin d → ℝ) :
    eval z (crossFactorAvgPolyShifted1 w1) =
      eval (fun k => eval z (shiftSubst1 w1 k)) (crossFactorAvgPoly d) := by
  unfold crossFactorAvgPolyShifted1
  show (aeval z) ((bind₁ (shiftSubst1 w1)) (crossFactorAvgPoly d))
      = (aeval (fun k => eval z (shiftSubst1 w1 k))) (crossFactorAvgPoly d)
  rw [aeval_bind₁]
  simp only [aeval_eq_eval]

theorem eval_crossFactorAvgPolyShifted2 {d : ℕ} (w2 : Fin d → Bool) (z : Fin d ⊕ Fin d ⊕ Fin d → ℝ) :
    eval z (crossFactorAvgPolyShifted2 w2) =
      eval (fun k => eval z (shiftSubst2 w2 k)) (crossFactorAvgPoly d) := by
  unfold crossFactorAvgPolyShifted2
  show (aeval z) ((bind₁ (shiftSubst2 w2)) (crossFactorAvgPoly d))
      = (aeval (fun k => eval z (shiftSubst2 w2 k))) (crossFactorAvgPoly d)
  rw [aeval_bind₁]
  simp only [aeval_eq_eval]

theorem eval_shiftSubst1_triple {d : ℕ} (w1 : Fin d → Bool) (x s1 s2 : Fin d → ℝ) (k : Fin d) :
    eval (Sum.elim x (Sum.elim s1 s2)) (shiftSubst1 w1 k)
      = x k + s1 k - (if w1 k then (1:ℝ) else 0) := by
  unfold shiftSubst1
  simp

theorem eval_shiftSubst2_triple {d : ℕ} (w2 : Fin d → Bool) (x s1 s2 : Fin d → ℝ) (k : Fin d) :
    eval (Sum.elim x (Sum.elim s1 s2)) (shiftSubst2 w2 k)
      = x k + s2 k - (if w2 k then (1:ℝ) else 0) := by
  unfold shiftSubst2
  simp

/-! ### The key bridge lemma for the two-shift comparison -/

/-- On the unit cube interior, the equality
`crossFactorAvg(toroidalShift x s1) = crossFactorAvg(toroidalShift x s2)` is
exactly `diffPoly2 (wrapPattern x s1) (wrapPattern x s2)) (x,s1,s2) = 0`. -/
theorem crossFactorAvg_diff_two_shifts_eq_zero_iff_on_interior {d : ℕ} (x s1 s2 : Fin d → ℝ)
    (hx : ∀ k, x k ∈ Set.Ico (0:ℝ) 1) (hs1 : ∀ k, s1 k ∈ Set.Ico (0:ℝ) 1)
    (hs2 : ∀ k, s2 k ∈ Set.Ico (0:ℝ) 1) :
    (crossFactorAvg (toroidalShift x s1) = crossFactorAvg (toroidalShift x s2)) ↔
    (eval (Sum.elim x (Sum.elim s1 s2))
      (diffPoly2 (wrapPattern x s1) (wrapPattern x s2)) = 0) := by
  set z := Sum.elim x (Sum.elim s1 s2) with hzdef
  set w1 := wrapPattern x s1 with hw1def
  set w2 := wrapPattern x s2 with hw2def
  have hw1_spec : ∀ k, (1 ≤ x k + s1 k) ↔ w1 k = true := wrapPattern_spec x s1
  have hw2_spec : ∀ k, (1 ≤ x k + s2 k) ↔ w2 k = true := wrapPattern_spec x s2
  have h_toroidal1 : toroidalShift x s1 = fun k => x k + s1 k - (if w1 k then 1 else 0) :=
    toroidalShift_eq_on_region x s1 hx hs1 w1 hw1_spec
  have h_toroidal2 : toroidalShift x s2 = fun k => x k + s2 k - (if w2 k then 1 else 0) :=
    toroidalShift_eq_on_region x s2 hx hs2 w2 hw2_spec
  have h_eval1 : eval z (crossFactorAvgPolyShifted1 w1) = crossFactorAvg (toroidalShift x s1) := by
    rw [eval_crossFactorAvgPolyShifted1, h_toroidal1]
    rw [show (fun k => eval z (shiftSubst1 w1 k)) =
      (fun k => x k + s1 k - (if w1 k then 1 else 0)) from funext (eval_shiftSubst1_triple w1 x s1 s2)]
    rw [eval_crossFactorAvgPoly d]
  have h_eval2 : eval z (crossFactorAvgPolyShifted2 w2) = crossFactorAvg (toroidalShift x s2) := by
    rw [eval_crossFactorAvgPolyShifted2, h_toroidal2]
    rw [show (fun k => eval z (shiftSubst2 w2 k)) =
      (fun k => x k + s2 k - (if w2 k then 1 else 0)) from funext (eval_shiftSubst2_triple w2 x s1 s2)]
    rw [eval_crossFactorAvgPoly d]
  unfold diffPoly2
  rw [eval_sub, h_eval1, h_eval2]
  constructor
  · intro h; rw [h]; simp
  · intro h; linarith

/-! ### Measure-theoretic core: the two-shift difference is a.e. nonzero -/

/-- The `good` subset: all three coordinate groups (`x`, `s1`, `s2`) lie in
`[0,1)`, not just `[0,1]`. -/
def goodSet2 (d : ℕ) : Set (Fin d ⊕ Fin d ⊕ Fin d → ℝ) :=
  {z | (∀ k : Fin d, z (Sum.inl k) ∈ Set.Ico (0:ℝ) 1) ∧
       (∀ k : Fin d, z (Sum.inr (Sum.inl k)) ∈ Set.Ico (0:ℝ) 1) ∧
       (∀ k : Fin d, z (Sum.inr (Sum.inr k)) ∈ Set.Ico (0:ℝ) 1)}

lemma goodSet2_ae (d : ℕ) :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin d ⊕ Fin d ⊕ Fin d => uniformOnUnitInterval), z ∈ goodSet2 d := by
  have hIco : ∀ᵐ x : ℝ ∂uniformOnUnitInterval, x ∈ Set.Ico (0:ℝ) 1 := by
    rw [uniformOnUnitInterval_eq_restrict_Ico]
    exact ae_restrict_mem measurableSet_Ico
  have h1 : ∀ᵐ z ∂(Measure.pi fun _ : Fin d ⊕ Fin d ⊕ Fin d => uniformOnUnitInterval),
      ∀ k : Fin d, z (Sum.inl k) ∈ Set.Ico (0:ℝ) 1 := by
    rw [ae_all_iff]; intro k
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d ⊕ Fin d ⊕ Fin d => uniformOnUnitInterval)
      (i := Sum.inl k)).eventually hIco
  have h2 : ∀ᵐ z ∂(Measure.pi fun _ : Fin d ⊕ Fin d ⊕ Fin d => uniformOnUnitInterval),
      ∀ k : Fin d, z (Sum.inr (Sum.inl k)) ∈ Set.Ico (0:ℝ) 1 := by
    rw [ae_all_iff]; intro k
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d ⊕ Fin d ⊕ Fin d => uniformOnUnitInterval)
      (i := Sum.inr (Sum.inl k))).eventually hIco
  have h3 : ∀ᵐ z ∂(Measure.pi fun _ : Fin d ⊕ Fin d ⊕ Fin d => uniformOnUnitInterval),
      ∀ k : Fin d, z (Sum.inr (Sum.inr k)) ∈ Set.Ico (0:ℝ) 1 := by
    rw [ae_all_iff]; intro k
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d ⊕ Fin d ⊕ Fin d => uniformOnUnitInterval)
      (i := Sum.inr (Sum.inr k))).eventually hIco
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  exact ⟨hz1, hz2, hz3⟩

set_option maxHeartbeats 800000 in
/-- **Core nullity theorem, two shifts.** For `d > 0`, under the product-uniform
measure on `(Fin d ⊕ Fin d ⊕ Fin d → ℝ)` (the triple `(data point, shift 1,
shift 2)`), the set where `crossFactorAvg` of the two toroidally-shifted
points coincide has measure zero. -/
theorem crossFactorAvg_diff_two_shifts_ae_null (d : ℕ) (hd : 0 < d) :
    (Measure.pi fun _ : Fin d ⊕ Fin d ⊕ Fin d => uniformOnUnitInterval)
      {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
        crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inl k))))
        = crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inr k))))}
      = 0 := by
  let μ := Measure.pi fun _ : Fin d ⊕ Fin d ⊕ Fin d => uniformOnUnitInterval
  set E : Set (Fin d ⊕ Fin d ⊕ Fin d → ℝ) :=
    {z | crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inl k))))
        = crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inr k))))}
    with hEdef
  set G : Set (Fin d ⊕ Fin d ⊕ Fin d → ℝ) := goodSet2 d with hGdef
  have hG_ae : ∀ᵐ z ∂μ, z ∈ G := goodSet2_ae d
  have hGc_null : μ (Gᶜ) = 0 := by
    rw [ae_iff] at hG_ae
    exact hG_ae
  have h_diffPoly_null (w1 w2 : Fin d → Bool) :
      μ {z | eval z (diffPoly2 w1 w2) = 0} = 0 := by
    have hp_ne : diffPoly2 (d := d) w1 w2 ≠ 0 := diffPoly2_ne_zero hd w1 w2
    exact mvPolynomial_ae_ne_zero_of_ne_zero_measure_fintype uniformOnUnitInterval
      (Fin d ⊕ Fin d ⊕ Fin d) (diffPoly2 w1 w2) hp_ne
  have h_containment : E ∩ G ⊆
      ⋃ (w1 : Fin d → Bool), ⋃ (w2 : Fin d → Bool),
        {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ | eval z (diffPoly2 w1 w2) = 0} := by
    intro z hz
    rcases hz with ⟨hzE, hzG⟩
    set x := fun k : Fin d => z (Sum.inl k) with hxdef
    set s1 := fun k : Fin d => z (Sum.inr (Sum.inl k)) with hs1def
    set s2 := fun k : Fin d => z (Sum.inr (Sum.inr k)) with hs2def
    have hz_split : z = Sum.elim x (Sum.elim s1 s2) := by
      ext i; rcases i with (k | k | k) <;> simp [hxdef, hs1def, hs2def]
    have hx_Ico : ∀ k, x k ∈ Set.Ico (0:ℝ) 1 := hzG.1
    have hs1_Ico : ∀ k, s1 k ∈ Set.Ico (0:ℝ) 1 := hzG.2.1
    have hs2_Ico : ∀ k, s2 k ∈ Set.Ico (0:ℝ) 1 := hzG.2.2
    have h_eq : crossFactorAvg (toroidalShift x s1) = crossFactorAvg (toroidalShift x s2) := hzE
    have h_diff_zero : eval (Sum.elim x (Sum.elim s1 s2))
        (diffPoly2 (wrapPattern x s1) (wrapPattern x s2)) = 0 :=
      ((crossFactorAvg_diff_two_shifts_eq_zero_iff_on_interior x s1 s2
        hx_Ico hs1_Ico hs2_Ico).mp h_eq)
    refine Set.mem_iUnion.mpr ⟨wrapPattern x s1, ?_⟩
    refine Set.mem_iUnion.mpr ⟨wrapPattern x s2, ?_⟩
    rw [Set.mem_ofPred_eq, hz_split]
    exact h_diff_zero
  have h_union_null : μ (⋃ (w1 : Fin d → Bool), ⋃ (w2 : Fin d → Bool),
      {z | eval z (diffPoly2 w1 w2) = 0}) = 0 :=
    measure_iUnion_null (fun w1 => measure_iUnion_null (fun w2 => h_diffPoly_null w1 w2))
  have h_inter_null : μ (E ∩ G) = 0 :=
    measure_mono_null h_containment h_union_null
  have hG_meas : MeasurableSet G := by
    unfold G goodSet2
    have h1 : MeasurableSet
        {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ | ∀ k : Fin d, z (Sum.inl k) ∈ Set.Ico (0:ℝ) 1} := by
      have hset : {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ | ∀ k : Fin d, z (Sum.inl k) ∈ Set.Ico (0:ℝ) 1}
          = ⋂ k : Fin d, (fun z : Fin d ⊕ Fin d ⊕ Fin d → ℝ => z (Sum.inl k)) ⁻¹' Set.Ico (0:ℝ) 1 := by
        ext z; simp
      rw [hset]
      exact MeasurableSet.iInter (fun k => (measurable_pi_apply (Sum.inl k)) measurableSet_Ico)
    have h2 : MeasurableSet {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
        ∀ k : Fin d, z (Sum.inr (Sum.inl k)) ∈ Set.Ico (0:ℝ) 1} := by
      have hset : {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
          ∀ k : Fin d, z (Sum.inr (Sum.inl k)) ∈ Set.Ico (0:ℝ) 1}
          = ⋂ k : Fin d,
            (fun z : Fin d ⊕ Fin d ⊕ Fin d → ℝ => z (Sum.inr (Sum.inl k))) ⁻¹' Set.Ico (0:ℝ) 1 := by
        ext z; simp
      rw [hset]
      exact MeasurableSet.iInter
        (fun k => (measurable_pi_apply (Sum.inr (Sum.inl k))) measurableSet_Ico)
    have h3 : MeasurableSet {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
        ∀ k : Fin d, z (Sum.inr (Sum.inr k)) ∈ Set.Ico (0:ℝ) 1} := by
      have hset : {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
          ∀ k : Fin d, z (Sum.inr (Sum.inr k)) ∈ Set.Ico (0:ℝ) 1}
          = ⋂ k : Fin d,
            (fun z : Fin d ⊕ Fin d ⊕ Fin d → ℝ => z (Sum.inr (Sum.inr k))) ⁻¹' Set.Ico (0:ℝ) 1 := by
        ext z; simp
      rw [hset]
      exact MeasurableSet.iInter
        (fun k => (measurable_pi_apply (Sum.inr (Sum.inr k))) measurableSet_Ico)
    exact h1.inter (h2.inter h3)
  have hE_le : μ E ≤ 0 := calc
    μ E = μ (E ∩ G) + μ (E \ G) := (measure_inter_add_sdiff E hG_meas).symm
    _ ≤ μ (E ∩ G) + μ (Gᶜ) := by
      gcongr
      rw [Set.sdiff_eq_compl_inter]
      exact Set.inter_subset_left
    _ = μ (E ∩ G) + 0 := by rw [hGc_null]
    _ = 0 := by rw [h_inter_null, add_zero]
  exact nonpos_iff_eq_zero.mp hE_le

/-! ### Version on the product measure (for wiring convenience)

`(Measure.pi fun _ : Fin d => uniformOnUnitInterval).prod ((Measure.pi fun _ :
Fin d => uniformOnUnitInterval).prod (Measure.pi fun _ : Fin d =>
uniformOnUnitInterval))` (grouped as `(x, (s1, s2))`) is isomorphic to
`Measure.pi fun _ : Fin d ⊕ Fin d ⊕ Fin d => uniformOnUnitInterval` via `e3`,
two `sumPiEquivProdPi` applications composed. -/

/-- The measure-preserving equivalence `(Fin d ⊕ Fin d ⊕ Fin d → ℝ) ≃ᵐ
(Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ))`, grouping as `(x, (s1, s2))`. -/
noncomputable def e3 (d : ℕ) :
    (Fin d ⊕ Fin d ⊕ Fin d → ℝ) ≃ᵐ (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d ⊕ Fin d => ℝ)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Fin d → ℝ))
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => ℝ)))

theorem e3_measurePreserving (d : ℕ) :
    MeasurePreserving (e3 d) (Measure.pi fun _ : Fin d ⊕ Fin d ⊕ Fin d => uniformOnUnitInterval)
      ((Measure.pi fun _ : Fin d => uniformOnUnitInterval).prod
        ((Measure.pi fun _ : Fin d => uniformOnUnitInterval).prod
          (Measure.pi fun _ : Fin d => uniformOnUnitInterval))) := by
  unfold e3
  apply MeasurePreserving.trans
  · exact measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d ⊕ Fin d => uniformOnUnitInterval)
  · exact (MeasurePreserving.id (Measure.pi fun _ : Fin d => uniformOnUnitInterval)).prod
      (measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d => uniformOnUnitInterval))

theorem e3_apply (d : ℕ) (z : Fin d ⊕ Fin d ⊕ Fin d → ℝ) :
    e3 d z = (fun k => z (Sum.inl k), (fun k => z (Sum.inr (Sum.inl k)),
      fun k => z (Sum.inr (Sum.inr k)))) := by
  unfold e3
  rfl

/-- **Product-measure version.** For `d > 0`, the set where `crossFactorAvg`
of two different toroidal shifts of the *same* data point coincide has
measure zero under the triple product-uniform measure `(x, (s1, s2))`. -/
theorem crossFactorAvg_diff_two_shifts_ae_null_prod (d : ℕ) (hd : 0 < d) :
    ((Measure.pi fun _ : Fin d => uniformOnUnitInterval).prod
      ((Measure.pi fun _ : Fin d => uniformOnUnitInterval).prod
        (Measure.pi fun _ : Fin d => uniformOnUnitInterval)))
      {q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) |
        crossFactorAvg (toroidalShift q.1 q.2.1) = crossFactorAvg (toroidalShift q.1 q.2.2)} = 0 := by
  let ν := (Measure.pi fun _ : Fin d => uniformOnUnitInterval).prod
    ((Measure.pi fun _ : Fin d => uniformOnUnitInterval).prod
      (Measure.pi fun _ : Fin d => uniformOnUnitInterval))
  let μ := Measure.pi fun _ : Fin d ⊕ Fin d ⊕ Fin d => uniformOnUnitInterval
  have he_mp : MeasurePreserving (e3 d) μ ν := e3_measurePreserving d
  have hset_eq : {q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) |
        crossFactorAvg (toroidalShift q.1 q.2.1) = crossFactorAvg (toroidalShift q.1 q.2.2)}
      = (e3 d) '' {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
        crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inl k))))
        = crossFactorAvg (toroidalShift (fun k => z (Sum.inl k))
          (fun k => z (Sum.inr (Sum.inr k))))} := by
    ext q
    constructor
    · intro hq
      refine ⟨Sum.elim q.1 (Sum.elim q.2.1 q.2.2), ?_, ?_⟩
      · exact hq
      · rw [e3_apply, Prod.ext_iff, Prod.ext_iff]
        refine ⟨?_, ?_, ?_⟩ <;> funext k <;> simp
    · rintro ⟨z, hz, rfl⟩
      rw [e3_apply]
      exact hz
  rw [hset_eq]
  have hcont_crossFactorAvg : Continuous (crossFactorAvg : (Fin d → ℝ) → ℝ) := by
    rw [show (crossFactorAvg : (Fin d → ℝ) → ℝ) = fun x => eval x (crossFactorAvgPoly d) from
      funext (fun x => (eval_crossFactorAvgPoly d x).symm)]
    exact (crossFactorAvgPoly d).continuous_eval
  have hmeas_shift1 : Measurable (fun z : Fin d ⊕ Fin d ⊕ Fin d → ℝ =>
      toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inl k)))) := by
    apply measurable_pi_lambda; intro k; unfold toroidalShift; fun_prop
  have hmeas_shift2 : Measurable (fun z : Fin d ⊕ Fin d ⊕ Fin d → ℝ =>
      toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inr k)))) := by
    apply measurable_pi_lambda; intro k; unfold toroidalShift; fun_prop
  have h1 : Measurable (fun z : Fin d ⊕ Fin d ⊕ Fin d → ℝ =>
      crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inl k))))) :=
    hcont_crossFactorAvg.measurable.comp hmeas_shift1
  have h2 : Measurable (fun z : Fin d ⊕ Fin d ⊕ Fin d → ℝ =>
      crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inr k))))) :=
    hcont_crossFactorAvg.measurable.comp hmeas_shift2
  have h_meas : MeasurableSet
      {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
        crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inl k))))
        = crossFactorAvg (toroidalShift (fun k => z (Sum.inl k))
          (fun k => z (Sum.inr (Sum.inr k))))} := by
    have hset_eq2 : {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
        crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inl k))))
        = crossFactorAvg (toroidalShift (fun k => z (Sum.inl k))
          (fun k => z (Sum.inr (Sum.inr k))))}
        = (fun z : Fin d ⊕ Fin d ⊕ Fin d → ℝ =>
            crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inl k))))
            - crossFactorAvg (toroidalShift (fun k => z (Sum.inl k))
              (fun k => z (Sum.inr (Sum.inr k))))) ⁻¹' {0} := by
      ext z; simp [sub_eq_zero]
    rw [hset_eq2]
    exact (h1.sub h2) (measurableSet_singleton 0)
  have he_symm_mp : MeasurePreserving (e3 d).symm ν μ := he_mp.symm (e3 d)
  have himg_eq : (e3 d) '' {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
        crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inl k))))
        = crossFactorAvg (toroidalShift (fun k => z (Sum.inl k))
          (fun k => z (Sum.inr (Sum.inr k))))}
      = (e3 d).symm ⁻¹' {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
        crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inl k))))
        = crossFactorAvg (toroidalShift (fun k => z (Sum.inl k))
          (fun k => z (Sum.inr (Sum.inr k))))} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨(e3 d).symm y, hy, by simp⟩
  have h_image : ν ((e3 d) '' {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
        crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inl k))))
        = crossFactorAvg (toroidalShift (fun k => z (Sum.inl k))
          (fun k => z (Sum.inr (Sum.inr k))))})
      = μ {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
        crossFactorAvg (toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inl k))))
        = crossFactorAvg (toroidalShift (fun k => z (Sum.inl k))
          (fun k => z (Sum.inr (Sum.inr k))))} := by
    rw [himg_eq, ← Measure.map_apply he_symm_mp.measurable h_meas, he_symm_mp.map_eq]
  rw [h_image, crossFactorAvg_diff_two_shifts_ae_null d hd]

/-! ### Wiring into `omegaBarSqD` for n=1, two shifts

Unlike the single-shift comparison, **no `InCube` hypothesis on `x` is
needed here**: both `toroidalShift x s1` and `toroidalShift x s2` are
automatically `InCube` (`toroidalShift_InCube`), so the `omegaBarSqD_n1_simplify`
reduction applies unconditionally to both sides. -/

/-- The `omegaBarSqD` difference between two toroidally-shifted copies of the
same data point is `-2·(crossFactorAvg(shift1) - crossFactorAvg(shift2))`,
**unconditionally** in `x, s1, s2`. -/
theorem omegaBarSqD_n1_two_shifts_diff_formula {d : ℕ} (x s1 s2 : Fin d → ℝ) :
    omegaBarSqD (fun (_ : Fin 1) => toroidalShift x s1)
      - omegaBarSqD (fun (_ : Fin 1) => toroidalShift x s2)
    = -2 * (crossFactorAvg (toroidalShift x s1) - crossFactorAvg (toroidalShift x s2)) := by
  have h1 : omegaBarSqD (fun (_ : Fin 1) => toroidalShift x s1) =
      (1 / (2:ℝ)^d) - 2 * crossFactorAvg (toroidalShift x s1) + ((1:ℝ)/3)^d := by
    have h_inCube : InCube (fun (_ : Fin 1) => toroidalShift x s1) := toroidalShift_InCube x s1
    rw [omegaBarSqD_computing_formula (fun (_ : Fin 1) => toroidalShift x s1) h_inCube]
    simp [pairFactorAvg_diag]
  have h2 : omegaBarSqD (fun (_ : Fin 1) => toroidalShift x s2) =
      (1 / (2:ℝ)^d) - 2 * crossFactorAvg (toroidalShift x s2) + ((1:ℝ)/3)^d := by
    have h_inCube : InCube (fun (_ : Fin 1) => toroidalShift x s2) := toroidalShift_InCube x s2
    rw [omegaBarSqD_computing_formula (fun (_ : Fin 1) => toroidalShift x s2) h_inCube]
    simp [pairFactorAvg_diag]
  rw [h1, h2]
  ring

/-- **For `n = 1`, the pushforward of the triple product-uniform measure
under `omegaBarSqD(shift1) - omegaBarSqD(shift2)` has no atom at `0`.**
No `InCube` restriction needed — unconditional in `(x, s1, s2)`. -/
theorem omegaBarSqD_n1_two_shifts_diff_null_prod (d : ℕ) (hd : 0 < d) :
    ((Measure.pi fun _ : Fin d => uniformOnUnitInterval).prod
      ((Measure.pi fun _ : Fin d => uniformOnUnitInterval).prod
        (Measure.pi fun _ : Fin d => uniformOnUnitInterval)))
      {q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) |
        omegaBarSqD (fun (_ : Fin 1) => toroidalShift q.1 q.2.1)
        = omegaBarSqD (fun (_ : Fin 1) => toroidalShift q.1 q.2.2)} = 0 := by
  have hdiff : ∀ (x s1 s2 : Fin d → ℝ),
      omegaBarSqD (fun (_ : Fin 1) => toroidalShift x s1)
        = omegaBarSqD (fun (_ : Fin 1) => toroidalShift x s2) ↔
      crossFactorAvg (toroidalShift x s1) = crossFactorAvg (toroidalShift x s2) := by
    intro x s1 s2
    have h := omegaBarSqD_n1_two_shifts_diff_formula x s1 s2
    constructor
    · intro heq; rw [heq, sub_self] at h; linarith
    · intro heq; rw [heq] at h; simp at h; exact sub_eq_zero.mp h
  have hset_eq : {q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) |
      omegaBarSqD (fun (_ : Fin 1) => toroidalShift q.1 q.2.1)
      = omegaBarSqD (fun (_ : Fin 1) => toroidalShift q.1 q.2.2)}
      = {q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) |
        crossFactorAvg (toroidalShift q.1 q.2.1) = crossFactorAvg (toroidalShift q.1 q.2.2)} := by
    ext q; exact hdiff q.1 q.2.1 q.2.2
  rw [hset_eq]
  exact crossFactorAvg_diff_two_shifts_ae_null_prod d hd

/-! ### Wiring into `allStats_rand_no_ties`'s `hAtomless`, `(c1.succ, c2.succ)` pair -/

/-- Measurability of the `(c1.succ, c2.succ)` statistic-difference, for `n = 1`. -/
theorem measurable_allStats_diff_succ_succ_n1 {d B : ℕ} (c1 c2 : Fin B) :
    Measurable (fun p : (Fin 1 → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
      allStats p.1 p.2 c1.succ - allStats p.1 p.2 c2.succ) := by
  have hshift : ∀ c : Fin B, Measurable (fun p : (Fin 1 → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
      allStats p.1 p.2 c.succ) := by
    intro c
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
  exact (hshift c1).sub (hshift c2)

/-- **`hAtomless` is discharged for `n = 1`, at the `(c1.succ, c2.succ)` pair
(`c1 ≠ c2`).** Marginalizes the joint `(data, all `B` shifts)` product measure
down to `(data point, shift `c1`, shift `c2`)` via `measurePreserving_eval`
(data) and `measurePreserving_eval_pair` (the two distinct shift indices),
then applies `omegaBarSqD_n1_two_shifts_diff_null_prod`. -/
theorem hAtomless_succ_succ_n1 {d B : ℕ} (hd : 0 < d) {c1 c2 : Fin B} (hc : c1 ≠ c2) :
    (((dataMeasure 1 d).prod (Measure.pi fun _ : Fin B => shiftMeasure d)).map
      (fun p : (Fin 1 → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
        allStats p.1 p.2 c1.succ - allStats p.1 p.2 c2.succ)) {(0:ℝ)} = 0 := by
  set f : (Fin 1 → Fin d → ℝ) → (Fin d → ℝ) := Function.eval (0 : Fin 1) with hfdef
  set g : (Fin B → Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) := fun s => (s c1, s c2) with hgdef
  have hf : MeasurePreserving f (dataMeasure 1 d) (shiftMeasure d) :=
    measurePreserving_eval (fun _ : Fin 1 => shiftMeasure d) 0
  have hg : MeasurePreserving g (Measure.pi fun _ : Fin B => shiftMeasure d)
      ((shiftMeasure d).prod (shiftMeasure d)) :=
    measurePreserving_eval_pair (fun _ : Fin B => shiftMeasure d) hc
  have hfg : MeasurePreserving (Prod.map f g)
      ((dataMeasure 1 d).prod (Measure.pi fun _ : Fin B => shiftMeasure d))
      ((shiftMeasure d).prod ((shiftMeasure d).prod (shiftMeasure d))) := hf.prod hg
  set φ : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) → ℝ := fun q =>
      omegaBarSqD (fun _ : Fin 1 => toroidalShift q.1 q.2.1)
        - omegaBarSqD (fun _ : Fin 1 => toroidalShift q.1 q.2.2)
    with hφdef
  have hcomp : (fun p : (Fin 1 → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
      allStats p.1 p.2 c1.succ - allStats p.1 p.2 c2.succ) = φ ∘ (Prod.map f g) := by
    funext p
    have hp1 : p.1 = fun _ : Fin 1 => p.1 0 :=
      funext (fun i => congrArg p.1 (Subsingleton.elim i 0))
    have hshift1 : toroidalShiftDataset p.1 (p.2 c1)
        = fun _ : Fin 1 => toroidalShift (p.1 0) (p.2 c1) :=
      funext (fun i => by rw [show i = (0 : Fin 1) from Subsingleton.elim i 0]; rfl)
    have hshift2 : toroidalShiftDataset p.1 (p.2 c2)
        = fun _ : Fin 1 => toroidalShift (p.1 0) (p.2 c2) :=
      funext (fun i => by rw [show i = (0 : Fin 1) from Subsingleton.elim i 0]; rfl)
    show allStats p.1 p.2 c1.succ - allStats p.1 p.2 c2.succ = φ (f p.1, g p.2)
    rw [allStats_succ, allStats_succ]
    show stat (toroidalShiftDataset p.1 (p.2 c1)) - stat (toroidalShiftDataset p.1 (p.2 c2))
      = φ (f p.1, g p.2)
    show omegaBarSqD (toroidalShiftDataset p.1 (p.2 c1))
      - omegaBarSqD (toroidalShiftDataset p.1 (p.2 c2)) = φ (f p.1, g p.2)
    rw [hshift1, hshift2, hp1]
  rw [hcomp]
  have hφ_meas1 : Measurable (fun q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      omegaBarSqD (fun _ : Fin 1 => toroidalShift q.1 q.2.1)) := by
    have hshift_meas : Measurable (fun q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        toroidalShift q.1 q.2.1) := by
      apply measurable_pi_lambda; intro k; unfold toroidalShift; fun_prop
    exact measurable_omegaBarSqD.comp (Measurable.of_eval (fun _ => hshift_meas))
  have hφ_meas2 : Measurable (fun q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      omegaBarSqD (fun _ : Fin 1 => toroidalShift q.1 q.2.2)) := by
    have hshift_meas : Measurable (fun q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        toroidalShift q.1 q.2.2) := by
      apply measurable_pi_lambda; intro k; unfold toroidalShift; fun_prop
    exact measurable_omegaBarSqD.comp (Measurable.of_eval (fun _ => hshift_meas))
  have hφ_meas : Measurable φ := hφ_meas1.sub hφ_meas2
  rw [← Measure.map_map hφ_meas hfg.measurable, hfg.map_eq,
    Measure.map_apply hφ_meas (measurableSet_singleton (0:ℝ))]
  have hset_eq : φ ⁻¹' {(0:ℝ)}
      = {q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) |
          omegaBarSqD (fun (_ : Fin 1) => toroidalShift q.1 q.2.1)
          = omegaBarSqD (fun (_ : Fin 1) => toroidalShift q.1 q.2.2)} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hφdef, sub_eq_zero]
  rw [hset_eq]
  exact omegaBarSqD_n1_two_shifts_diff_null_prod d hd

/-! ### The capstone: `hAtomless` fully discharged for `n = 1`, any `B` -/

/-- **`allStats_rand_no_ties` fully discharged for `n = 1`, for ANY `B`.**
Every off-diagonal pair `(i, j)` in `Fin (B+1)` is either `(0, c.succ)`,
`(c.succ, 0)` (single-shift comparison, `ToroidalShiftRegionDecomposition.lean`),
or `(c1.succ, c2.succ)` with `c1 ≠ c2` (two-shift comparison, this file) —
so `hAtomless` is *completely* available at `n = 1`, closing the gap the
single-shift file's `allStats_rand_no_ties_n1_B1` only closed for `B = 1`. -/
theorem allStats_rand_no_ties_n1 {d B : ℕ} (hd : 0 < d) (hBpos : 0 < B)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin 1 → Ω → Fin d → ℝ) (shifts : Fin B → Ω → Fin d → ℝ)
    (hJoint : MeasurePreserving (fun ω => (fun i k => X i ω k, fun b k => shifts b ω k)) P
      ((dataMeasure 1 d).prod (Measure.pi fun _ : Fin B => shiftMeasure d))) :
    ∀ᵐ ω ∂P, ∀ (i j : Fin (B+1)), i ≠ j →
      allStats_rand X shifts i ω ≠ allStats_rand X shifts j ω := by
  refine allStats_rand_no_ties hBpos X shifts hJoint (fun i j hij => ?_)
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨c1, rfl⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨c2, rfl⟩
    · exact absurd rfl hij
    · exact hAtomless_zero_succ_n1 hd c2
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨c2, rfl⟩
    · exact hAtomless_succ_zero_n1 hd c1
    · have hc : c1 ≠ c2 := fun h => hij (by rw [h])
      exact hAtomless_succ_succ_n1 hd hc

end SteinGate
