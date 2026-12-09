/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Toroidal shift region decomposition: atomlessness for n=2, algebraic core

Plan-id: SB-SAC-B7 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** Extends `PairFactorAvgPolynomial.lean`'s region-conditioned
`pairFactorAvg` transcription to the actual `n = 2` toroidal-shift
`hAtomless` obligation: comparing `T₀ = ω̄²(X0,X1)` against a shifted
replicate `T_{c.succ} = ω̄²(shift(X0,s), shift(X1,s))`. For `n = 2`, the
computing formula collapses (using `pairFactorAvg`'s symmetry and
`pairFactorAvg_diag`) to

  `ω̄²(X0,X1) = 1/2^(d+1) + (1/2)·pairFactorAvg(X0,X1) − crossFactorAvg(X0)
    − crossFactorAvg(X1) + (1/3)^d`,

so the difference `D := T₀ − T_{c.succ}` involves **four independent wrap
patterns**: `w_pair` (sign of `X0 − X1`), `w0`/`w1` (the two points' own
toroidal wraps), and `w_pair'` (sign of the *shifted* difference) — `2^(4d)`
formal region combinations, not `2^d` or `4^d`.

**Why the n=1 witness technique doesn't scale directly.** The n=1 files used
a single- or two-parameter witness family valid uniformly across all
regions. Attempting the direct analogue here (solving for `s` to hit BOTH
`shift(X0,s)`'s and `shift(X1,s)`'s wrap-witness targets simultaneously,
with a single shared scalar parameter) is over-determined: fixing `s` to hit
one target *forces* the other (`shift(X1,s) = shift(X0,s) + (X1−X0) +
([w0]−[w1])`), and the forced value's local pattern varies too much across
the `16` possible `(w_pair,w0,w1,w_pair')` local combos per coordinate for
any single 2-scalar family to cover all of them. This was checked directly.

**The resolution: a mechanical, hw-free evaluation + a diagonal trick.**
Two new facts (`PairFactorAvgPolynomial.lean`, mechanical/diagonal witness
section) unlock a clean, fully general witness:

1. `pairFactorAvgPoly w`'s evaluation at ANY point can be computed
   **mechanically** — via its own `reflectCoordPolyPair` if-then-else
   definition, with no dependence on `max`/`reflectCoord`'s real semantics
   and no need for the point to "really" realize `w`. This is a strictly
   more general fact than the n=1-style witnesses (which went through the
   real `pairFactorAvg` function and needed `hw`-consistency).
2. In particular, at the **diagonal** `(z,z)` (any `z`), `pairFactorAvgPoly
   w` evaluates to the universal constant `1/2^d`, for ANY `w` — since `a =
   b` makes the wrap-pattern-dependent side-selection irrelevant.

Using witness `X0 = X1 = z` (diagonal — collapses `pairFactorAvg(X0,X1)` to
`1/2^d` regardless of `w_pair`, via fact 2) and solving `s` explicitly in
terms of `z` and the *given* `(w0, w1, w_pair')` (via fact 1, mechanically,
no `hw` needed) makes `pairFactorAvg(shift0,shift1)` and both
`crossFactorAvg(shift·)` terms **entirely independent of `z`** (the `z`
cancels exactly in the `s`-solving). The whole difference reduces to

  `D(z) = CONST(w0,w1,w_pair') − 2·crossFactorAvg(z)`,

an affine function of the *already known non-constant* `crossFactorAvg(z)`
(`crossFactorAvg_not_const`, proved in `CrossFactorAvgPolynomial.lean`). So
`D(0) ≠ D(1/2)`, hence **at least one of `z ∈ {0, 1/2}` gives `D(z) ≠ 0`**,
for every one of the `2^(4d)` combos — no case-splitting needed.

**Proof route.**
1. `shiftSubstN2_0`/`shiftSubstN2_1`: linear substitutions for
   `shift(X0,s)`/`shift(X1,s)` on wrap patterns `w0`/`w1`, in the index type
   `Fin d ⊕ Fin d ⊕ Fin d` (`X0`, `X1`, `s`).
2. `pairFactorAvgPolyBaseN2`/`pairFactorAvgPolyShiftedN2`,
   `crossFactorAvgPolyX0/1BaseN2`, `crossFactorAvgPolyX0/1ShiftedN2`:
   embeddings/compositions of `pairFactorAvgPoly`/`crossFactorAvgPoly` into
   the three-variable-group ring.
3. `diffPolyN2 w_pair w0 w1 w_pair'`: the assembled difference polynomial.
4. `QN2`: the unifying wrap-difference parameter (`[w1]-[w0]` or `[w0]-[w1]`
   depending on `w_pair'`), making `shift0`/`shift1` at the witness exactly
   match `pairFactorAvgPoly_mechanical_witness`'s witness shape.
5. `diffPolyN2_ne_zero`: for `d > 0`, `diffPolyN2 w_pair w0 w1 w_pair' ≠ 0`
   for EVERY combo — the `D(0) ≠ D(1/2)` argument above.

**The measure-theoretic half is done too.** `omegaBarSqD_n2_diff_eq_zero_iff_on_interior`
(the geometric bridge), `omegaBarSqD_n2_diff_ae_null`/`_prod` (region-union
over the `2^(4d)` combos + product-measure transport via the reused `e3` from
`ToroidalShiftTwoShiftRegionDecomposition.lean`), and `hAtomless_zero_succ_n2`
(the wiring, marginalizing `dataMeasure 2 d` via `measurePreserving_eval_pair`
on the two data-point indices plus `measurePreserving_eval` on the shift
index, reassociated via `measurePreserving_prodAssoc`) fully discharge
`hAtomless` for `n = 2` at the `(0, c.succ)` pair, any `B`.

**What this file does NOT establish, and why it's genuinely open (not just
unstarted).** The `(c1.succ, c2.succ)` two-shift comparison at `n = 2`
— comparing two *different* shifted replicates of the same `(X0,X1)` pair —
was investigated at length and found to resist every witness construction
tried, for a *structural* reason, not merely insufficient casework:

- The natural analogue of this file's `X0=X1=z` diagonal trick (see
  `diffPolyN2_ne_zero`'s proof) does not transfer, because **both** sides of
  the two-shift difference are shifted — there is no unshifted "base" term
  left to supply an already-known-nonconstant quantity
  (`crossFactorAvg_not_const`) the way it did for the single-shift case.
- A `b`-parametrized witness (`X0 = 0`, `X1 = b`, shifts solved via the
  mechanical `pairFactorAvgPoly` witness family for each side) makes both
  `pairFactorAvg` pieces degree-`d` polynomials in `b` with leading
  coefficient `±1` determined by the *parity* of `true`s in each `w_pair`.
  When the parities coincide, the degree-`d` terms cancel, and the
  degree-`(d-1)` coefficient (computed explicitly:
  `L·[2(#true(w_pair_1) − #true(w_pair_2)) + (Σm1_k − Σm2_k)]`) has the
  *same kind* of cancellation condition — evidence of an unbounded regress,
  not a one-step fix.
- A second, independently-derived construction (`X0=X1=0`, two independent
  shift scalars `y1, y2`, i.e. varying each replicate's shift alone) hits
  the identical phenomenon from a different angle: the degree-`2d` leading
  coefficient of `crossFactorAvg(shift(y))` was computed explicitly to be
  `(-1)^d/2^d`, **independent of the wrap pattern** — so the top-degree
  terms of the two sides always cancel, regardless of which of the `2^(6d)`
  combos is targeted.

Two structurally different constructions hitting the same cancellation
pattern is evidence this is inherent to the corner-averaged (`2^d`-corner,
`±1`-symmetric) construction of `pairFactorAvg`/`crossFactorAvg` under any
"uniform-direction" witness perturbation — not a matter of an insufficiently
clever choice of explicit evaluation points. Closing it likely needs a
genuinely different proof *strategy* (not witness-evaluation at explicit
points), which was not found. General `n ≥ 3` was not attempted at all;
given the two-shift `n = 2` obstruction, it should be expected to face at
least the same difficulty. -/
import SteinGate.CvM.GeneralDCvMOmegaBarComputingFormula
import SteinGate.Spatial.CrossFactorAvgPolynomial
import SteinGate.Spatial.MvPolynomialMeasureZero
import SteinGate.Spatial.PairFactorAvgPolynomial
import SteinGate.Spatial.ToroidalShiftBootstrap
import SteinGate.Spatial.ToroidalShiftRegionDecomposition
import SteinGate.Spatial.ToroidalShiftTwoShiftRegionDecomposition

open MeasureTheory MvPolynomial SteinGate

namespace SteinGate

/-! ### Polynomial definitions

Variables of type `Fin d ⊕ Fin d ⊕ Fin d`: `Sum.inl k` for `X0_k`,
`Sum.inr (Sum.inl k)` for `X1_k`, `Sum.inr (Sum.inr k)` for `s_k`. -/

/-- The substitution polynomial for `shift(X0,s)` on wrap pattern `w0`. -/
noncomputable def shiftSubstN2_0 {d : ℕ} (w0 : Fin d → Bool) (k : Fin d) :
    MvPolynomial (Fin d ⊕ Fin d ⊕ Fin d) ℝ :=
  X (Sum.inl k) + X (Sum.inr (Sum.inr k)) - C (if w0 k then (1:ℝ) else 0)

/-- The substitution polynomial for `shift(X1,s)` on wrap pattern `w1`. -/
noncomputable def shiftSubstN2_1 {d : ℕ} (w1 : Fin d → Bool) (k : Fin d) :
    MvPolynomial (Fin d ⊕ Fin d ⊕ Fin d) ℝ :=
  X (Sum.inr (Sum.inl k)) + X (Sum.inr (Sum.inr k)) - C (if w1 k then (1:ℝ) else 0)

/-- `pairFactorAvg(X0,X1)` on wrap pattern `w_pair`, embedded into the
three-variable-group ring. -/
noncomputable def pairFactorAvgPolyBaseN2 {d : ℕ} (w_pair : Fin d → Bool) :
    MvPolynomial (Fin d ⊕ Fin d ⊕ Fin d) ℝ :=
  MvPolynomial.rename (Sum.map id Sum.inl) (pairFactorAvgPoly w_pair)

/-- `pairFactorAvg(shift(X0,s), shift(X1,s))` on wrap patterns `(w_pair', w0, w1)`. -/
noncomputable def pairFactorAvgPolyShiftedN2 {d : ℕ} (w_pair' w0 w1 : Fin d → Bool) :
    MvPolynomial (Fin d ⊕ Fin d ⊕ Fin d) ℝ :=
  MvPolynomial.bind₁ (Sum.elim (shiftSubstN2_0 w0) (shiftSubstN2_1 w1)) (pairFactorAvgPoly w_pair')

/-- `crossFactorAvg(X0)`, embedded. -/
noncomputable def crossFactorAvgPolyX0BaseN2 (d : ℕ) : MvPolynomial (Fin d ⊕ Fin d ⊕ Fin d) ℝ :=
  MvPolynomial.rename Sum.inl (crossFactorAvgPoly d)

/-- `crossFactorAvg(X1)`, embedded. -/
noncomputable def crossFactorAvgPolyX1BaseN2 (d : ℕ) : MvPolynomial (Fin d ⊕ Fin d ⊕ Fin d) ℝ :=
  MvPolynomial.rename (fun k => Sum.inr (Sum.inl k)) (crossFactorAvgPoly d)

/-- `crossFactorAvg(shift(X0,s))` on wrap pattern `w0`. -/
noncomputable def crossFactorAvgPolyX0ShiftedN2 {d : ℕ} (w0 : Fin d → Bool) :
    MvPolynomial (Fin d ⊕ Fin d ⊕ Fin d) ℝ :=
  MvPolynomial.bind₁ (shiftSubstN2_0 w0) (crossFactorAvgPoly d)

/-- `crossFactorAvg(shift(X1,s))` on wrap pattern `w1`. -/
noncomputable def crossFactorAvgPolyX1ShiftedN2 {d : ℕ} (w1 : Fin d → Bool) :
    MvPolynomial (Fin d ⊕ Fin d ⊕ Fin d) ℝ :=
  MvPolynomial.bind₁ (shiftSubstN2_1 w1) (crossFactorAvgPoly d)

/-- The assembled `n = 2` difference polynomial: `T₀ - T_{c.succ}`'s
computing-formula expression, on wrap patterns `(w_pair, w0, w1, w_pair')`. -/
noncomputable def diffPolyN2 {d : ℕ} (w_pair w0 w1 w_pair' : Fin d → Bool) :
    MvPolynomial (Fin d ⊕ Fin d ⊕ Fin d) ℝ :=
  MvPolynomial.C (1/2 : ℝ) * (pairFactorAvgPolyBaseN2 w_pair - pairFactorAvgPolyShiftedN2 w_pair' w0 w1)
    - (crossFactorAvgPolyX0BaseN2 d - crossFactorAvgPolyX0ShiftedN2 w0)
    - (crossFactorAvgPolyX1BaseN2 d - crossFactorAvgPolyX1ShiftedN2 w1)

/-! ### The witness and the non-vanishing theorem -/

/-- The unifying wrap-difference parameter: `[w1 k] - [w0 k]` when
`w_pair' k = true`, else `[w0 k] - [w1 k]`. Chosen so that `target1 = if
w_pair' then QN2 else 0` and `target2 = if w_pair' then 0 else QN2` are
exactly the shifted witness values realized by solving for `s`. -/
noncomputable def QN2 {d : ℕ} (w_pair' w0 w1 : Fin d → Bool) (k : Fin d) : ℝ :=
  if w_pair' k
  then (if w1 k then (1:ℝ) else 0) - (if w0 k then (1:ℝ) else 0)
  else (if w0 k then (1:ℝ) else 0) - (if w1 k then (1:ℝ) else 0)

/-- The witness point: `X0 = X1 = z` (diagonal), `s` solved to hit the
`w_pair'`-witness targets for `shift(X0,s)`/`shift(X1,s)`. -/
noncomputable def witnessN2 {d : ℕ} (w_pair' w0 w1 : Fin d → Bool) (z : ℝ) :
    Fin d ⊕ Fin d ⊕ Fin d → ℝ :=
  Sum.elim (fun _ => z) (Sum.elim (fun _ => z) (fun k =>
    (if w_pair' k then QN2 w_pair' w0 w1 k else 0) - z + (if w0 k then (1:ℝ) else 0)))

theorem eval_pairFactorAvgPolyBaseN2_witness {d : ℕ} (w_pair w_pair' w0 w1 : Fin d → Bool) (z : ℝ) :
    eval (witnessN2 w_pair' w0 w1 z) (pairFactorAvgPolyBaseN2 w_pair) = 1 / 2 ^ d := by
  unfold pairFactorAvgPolyBaseN2 witnessN2
  rw [eval_rename]
  have : (Sum.elim (fun _ : Fin d => z) (Sum.elim (fun _ : Fin d => z) (fun k =>
      (if w_pair' k then QN2 w_pair' w0 w1 k else 0) - z + (if w0 k then (1:ℝ) else 0))))
      ∘ (Sum.map (id : Fin d → Fin d) Sum.inl) = Sum.elim (fun _ : Fin d => z) (fun _ : Fin d => z) := by
    funext i; rcases i with k | k <;> rfl
  rw [this]
  exact pairFactorAvgPoly_diagonal_witness w_pair (fun _ => z)

theorem eval_pairFactorAvgPolyShiftedN2_witness {d : ℕ} (w_pair' w0 w1 : Fin d → Bool) (z : ℝ) :
    eval (witnessN2 w_pair' w0 w1 z) (pairFactorAvgPolyShiftedN2 w_pair' w0 w1)
      = (∏ k, (1 - QN2 w_pair' w0 w1 k)) / 2 ^ d := by
  unfold pairFactorAvgPolyShiftedN2
  show (aeval (witnessN2 w_pair' w0 w1 z))
      ((bind₁ (Sum.elim (shiftSubstN2_0 w0) (shiftSubstN2_1 w1))) (pairFactorAvgPoly w_pair'))
      = _
  rw [aeval_bind₁]
  simp only [aeval_eq_eval]
  have heq : (fun i => eval (witnessN2 w_pair' w0 w1 z) (Sum.elim (shiftSubstN2_0 w0) (shiftSubstN2_1 w1) i))
      = Sum.elim (fun k => if w_pair' k then QN2 w_pair' w0 w1 k else 0)
          (fun k => if w_pair' k then 0 else QN2 w_pair' w0 w1 k) := by
    funext i
    rcases i with k | k
    · show eval (witnessN2 w_pair' w0 w1 z) (shiftSubstN2_0 w0 k) = _
      unfold shiftSubstN2_0 witnessN2
      simp only [eval_sub, eval_add, eval_X, eval_C, Sum.elim_inl, Sum.elim_inr]
      ring
    · show eval (witnessN2 w_pair' w0 w1 z) (shiftSubstN2_1 w1 k) = _
      unfold shiftSubstN2_1 witnessN2
      simp only [eval_sub, eval_add, eval_X, eval_C, Sum.elim_inl, Sum.elim_inr]
      by_cases hw : w_pair' k <;> simp [hw, QN2]; ring
  rw [heq]
  exact pairFactorAvgPoly_mechanical_witness w_pair' (QN2 w_pair' w0 w1)

theorem eval_crossFactorAvgPolyX0BaseN2_witness {d : ℕ} (w_pair' w0 w1 : Fin d → Bool) (z : ℝ) :
    eval (witnessN2 w_pair' w0 w1 z) (crossFactorAvgPolyX0BaseN2 d)
      = crossFactorAvg (fun _ : Fin d => z) := by
  unfold crossFactorAvgPolyX0BaseN2 witnessN2
  rw [eval_rename]
  rw [show (Sum.elim (fun _ : Fin d => z) (Sum.elim (fun _ : Fin d => z) (fun k =>
      (if w_pair' k then QN2 w_pair' w0 w1 k else 0) - z + (if w0 k then (1:ℝ) else 0))))
      ∘ (Sum.inl : Fin d → Fin d ⊕ Fin d ⊕ Fin d) = fun _ : Fin d => z from rfl]
  exact eval_crossFactorAvgPoly d _

theorem eval_crossFactorAvgPolyX1BaseN2_witness {d : ℕ} (w_pair' w0 w1 : Fin d → Bool) (z : ℝ) :
    eval (witnessN2 w_pair' w0 w1 z) (crossFactorAvgPolyX1BaseN2 d)
      = crossFactorAvg (fun _ : Fin d => z) := by
  unfold crossFactorAvgPolyX1BaseN2 witnessN2
  rw [eval_rename]
  rw [show (Sum.elim (fun _ : Fin d => z) (Sum.elim (fun _ : Fin d => z) (fun k =>
      (if w_pair' k then QN2 w_pair' w0 w1 k else 0) - z + (if w0 k then (1:ℝ) else 0))))
      ∘ (fun k : Fin d => Sum.inr (Sum.inl k)) = fun _ : Fin d => z from rfl]
  exact eval_crossFactorAvgPoly d _

theorem eval_crossFactorAvgPolyX0ShiftedN2_witness {d : ℕ} (w_pair' w0 w1 : Fin d → Bool) (z : ℝ) :
    eval (witnessN2 w_pair' w0 w1 z) (crossFactorAvgPolyX0ShiftedN2 w0)
      = crossFactorAvg (fun k => if w_pair' k then QN2 w_pair' w0 w1 k else 0) := by
  unfold crossFactorAvgPolyX0ShiftedN2
  show (aeval (witnessN2 w_pair' w0 w1 z)) ((bind₁ (shiftSubstN2_0 w0)) (crossFactorAvgPoly d)) = _
  rw [aeval_bind₁]
  simp only [aeval_eq_eval]
  have heq : (fun k => eval (witnessN2 w_pair' w0 w1 z) (shiftSubstN2_0 w0 k))
      = (fun k => if w_pair' k then QN2 w_pair' w0 w1 k else 0) := by
    funext k
    show eval (witnessN2 w_pair' w0 w1 z) (shiftSubstN2_0 w0 k) = _
    unfold shiftSubstN2_0 witnessN2
    simp only [eval_sub, eval_add, eval_X, eval_C, Sum.elim_inl, Sum.elim_inr]
    ring
  rw [heq]
  exact eval_crossFactorAvgPoly d _

theorem eval_crossFactorAvgPolyX1ShiftedN2_witness {d : ℕ} (w_pair' w0 w1 : Fin d → Bool) (z : ℝ) :
    eval (witnessN2 w_pair' w0 w1 z) (crossFactorAvgPolyX1ShiftedN2 w1)
      = crossFactorAvg (fun k => if w_pair' k then 0 else QN2 w_pair' w0 w1 k) := by
  unfold crossFactorAvgPolyX1ShiftedN2
  show (aeval (witnessN2 w_pair' w0 w1 z)) ((bind₁ (shiftSubstN2_1 w1)) (crossFactorAvgPoly d)) = _
  rw [aeval_bind₁]
  simp only [aeval_eq_eval]
  have heq : (fun k => eval (witnessN2 w_pair' w0 w1 z) (shiftSubstN2_1 w1 k))
      = (fun k => if w_pair' k then 0 else QN2 w_pair' w0 w1 k) := by
    funext k
    show eval (witnessN2 w_pair' w0 w1 z) (shiftSubstN2_1 w1 k) = _
    unfold shiftSubstN2_1 witnessN2
    simp only [eval_sub, eval_add, eval_X, eval_C, Sum.elim_inl, Sum.elim_inr]
    by_cases hw : w_pair' k <;> simp [hw, QN2]; ring
  rw [heq]
  exact eval_crossFactorAvgPoly d _

/-- **`diffPolyN2`'s evaluation at the witness collapses to an affine
function of `crossFactorAvg z` alone**, with a `z`-independent constant
(everything else in the witness formula was constructed precisely so `z`
cancels out of the `s`-solving). -/
theorem eval_diffPolyN2_witness {d : ℕ} (w_pair w0 w1 w_pair' : Fin d → Bool) (z : ℝ) :
    eval (witnessN2 w_pair' w0 w1 z) (diffPolyN2 w_pair w0 w1 w_pair')
      = ((1/2 : ℝ) * (1 / 2 ^ d - (∏ k, (1 - QN2 w_pair' w0 w1 k)) / 2 ^ d)
          + crossFactorAvg (fun k => if w_pair' k then QN2 w_pair' w0 w1 k else 0)
          + crossFactorAvg (fun k => if w_pair' k then 0 else QN2 w_pair' w0 w1 k))
        - 2 * crossFactorAvg (fun _ : Fin d => z) := by
  unfold diffPolyN2
  simp only [eval_sub, eval_mul, eval_C,
    eval_pairFactorAvgPolyBaseN2_witness w_pair w_pair' w0 w1 z,
    eval_pairFactorAvgPolyShiftedN2_witness w_pair' w0 w1 z,
    eval_crossFactorAvgPolyX0BaseN2_witness w_pair' w0 w1 z,
    eval_crossFactorAvgPolyX1BaseN2_witness w_pair' w0 w1 z,
    eval_crossFactorAvgPolyX0ShiftedN2_witness w_pair' w0 w1 z,
    eval_crossFactorAvgPolyX1ShiftedN2_witness w_pair' w0 w1 z]
  ring

/-- **The n=2 difference polynomial is nonzero, for EVERY combination of the
four wrap patterns `(w_pair, w0, w1, w_pair')`, `d > 0`.** At least one of
the two witnesses `z ∈ {0, 1/2}` gives a nonzero evaluation, since the
evaluation is `CONST - 2·crossFactorAvg z` for a `z`-independent `CONST`,
and `crossFactorAvg` is non-constant (`crossFactorAvg_not_const`). -/
theorem diffPolyN2_ne_zero {d : ℕ} (hd : 0 < d) (w_pair w0 w1 w_pair' : Fin d → Bool) :
    diffPolyN2 (d := d) w_pair w0 w1 w_pair' ≠ 0 := by
  intro h
  have h0 := eval_diffPolyN2_witness w_pair w0 w1 w_pair' 0
  have h1 := eval_diffPolyN2_witness w_pair w0 w1 w_pair' (1/2)
  rw [h] at h0 h1
  simp only [map_zero] at h0 h1
  have hne : crossFactorAvg (fun _ : Fin d => (0:ℝ)) ≠ crossFactorAvg (fun _ : Fin d => (1/2:ℝ)) :=
    fun heq => crossFactorAvg_not_const d hd heq.symm
  apply hne
  linarith [h0, h1]

/-! ### General (non-witness) evaluation identities, for the geometric bridge -/

theorem eval_pairFactorAvgPolyBaseN2 {d : ℕ} (w_pair : Fin d → Bool) (X0 X1 s : Fin d → ℝ) :
    eval (Sum.elim X0 (Sum.elim X1 s)) (pairFactorAvgPolyBaseN2 w_pair)
      = eval (Sum.elim X0 X1) (pairFactorAvgPoly w_pair) := by
  unfold pairFactorAvgPolyBaseN2
  rw [eval_rename]
  have heq : Sum.elim X0 (Sum.elim X1 s) ∘ (Sum.map (id : Fin d → Fin d) Sum.inl)
      = Sum.elim X0 X1 := by
    funext i
    rcases i with k | k <;> rfl
  rw [heq]

theorem eval_pairFactorAvgPolyShiftedN2 {d : ℕ} (w_pair' w0 w1 : Fin d → Bool) (X0 X1 s : Fin d → ℝ) :
    eval (Sum.elim X0 (Sum.elim X1 s)) (pairFactorAvgPolyShiftedN2 w_pair' w0 w1)
      = eval (Sum.elim (fun k => X0 k + s k - (if w0 k then (1:ℝ) else 0))
          (fun k => X1 k + s k - (if w1 k then (1:ℝ) else 0))) (pairFactorAvgPoly w_pair') := by
  unfold pairFactorAvgPolyShiftedN2
  show (aeval (Sum.elim X0 (Sum.elim X1 s)))
      ((bind₁ (Sum.elim (shiftSubstN2_0 w0) (shiftSubstN2_1 w1))) (pairFactorAvgPoly w_pair')) = _
  rw [aeval_bind₁]
  simp only [aeval_eq_eval]
  have heq : (fun i => eval (Sum.elim X0 (Sum.elim X1 s)) (Sum.elim (shiftSubstN2_0 w0) (shiftSubstN2_1 w1) i))
      = Sum.elim (fun k => X0 k + s k - (if w0 k then (1:ℝ) else 0))
          (fun k => X1 k + s k - (if w1 k then (1:ℝ) else 0)) := by
    funext i
    rcases i with k | k
    · show eval (Sum.elim X0 (Sum.elim X1 s)) (shiftSubstN2_0 w0 k) = _
      unfold shiftSubstN2_0
      simp
    · show eval (Sum.elim X0 (Sum.elim X1 s)) (shiftSubstN2_1 w1 k) = _
      unfold shiftSubstN2_1
      simp
  rw [heq]

theorem eval_crossFactorAvgPolyX0BaseN2 {d : ℕ} (X0 X1 s : Fin d → ℝ) :
    eval (Sum.elim X0 (Sum.elim X1 s)) (crossFactorAvgPolyX0BaseN2 d) = crossFactorAvg X0 := by
  unfold crossFactorAvgPolyX0BaseN2
  rw [eval_rename]
  exact eval_crossFactorAvgPoly d _

theorem eval_crossFactorAvgPolyX1BaseN2 {d : ℕ} (X0 X1 s : Fin d → ℝ) :
    eval (Sum.elim X0 (Sum.elim X1 s)) (crossFactorAvgPolyX1BaseN2 d) = crossFactorAvg X1 := by
  unfold crossFactorAvgPolyX1BaseN2
  rw [eval_rename]
  exact eval_crossFactorAvgPoly d _

theorem eval_crossFactorAvgPolyX0ShiftedN2 {d : ℕ} (w0 : Fin d → Bool) (X0 X1 s : Fin d → ℝ) :
    eval (Sum.elim X0 (Sum.elim X1 s)) (crossFactorAvgPolyX0ShiftedN2 w0)
      = crossFactorAvg (fun k => X0 k + s k - (if w0 k then (1:ℝ) else 0)) := by
  unfold crossFactorAvgPolyX0ShiftedN2
  show (aeval (Sum.elim X0 (Sum.elim X1 s))) ((bind₁ (shiftSubstN2_0 w0)) (crossFactorAvgPoly d)) = _
  rw [aeval_bind₁]
  simp only [aeval_eq_eval]
  have heq : (fun k => eval (Sum.elim X0 (Sum.elim X1 s)) (shiftSubstN2_0 w0 k))
      = (fun k => X0 k + s k - (if w0 k then (1:ℝ) else 0)) := by
    funext k
    show eval (Sum.elim X0 (Sum.elim X1 s)) (shiftSubstN2_0 w0 k) = _
    unfold shiftSubstN2_0
    simp
  rw [heq]
  exact eval_crossFactorAvgPoly d _

theorem eval_crossFactorAvgPolyX1ShiftedN2 {d : ℕ} (w1 : Fin d → Bool) (X0 X1 s : Fin d → ℝ) :
    eval (Sum.elim X0 (Sum.elim X1 s)) (crossFactorAvgPolyX1ShiftedN2 w1)
      = crossFactorAvg (fun k => X1 k + s k - (if w1 k then (1:ℝ) else 0)) := by
  unfold crossFactorAvgPolyX1ShiftedN2
  show (aeval (Sum.elim X0 (Sum.elim X1 s))) ((bind₁ (shiftSubstN2_1 w1)) (crossFactorAvgPoly d)) = _
  rw [aeval_bind₁]
  simp only [aeval_eq_eval]
  have heq : (fun k => eval (Sum.elim X0 (Sum.elim X1 s)) (shiftSubstN2_1 w1 k))
      = (fun k => X1 k + s k - (if w1 k then (1:ℝ) else 0)) := by
    funext k
    show eval (Sum.elim X0 (Sum.elim X1 s)) (shiftSubstN2_1 w1 k) = _
    unfold shiftSubstN2_1
    simp
  rw [heq]
  exact eval_crossFactorAvgPoly d _

/-! ### The `n = 2` computing-formula reduction and the geometric bridge -/

/-- `pairFactorAvg` is symmetric (`pairFactorGen`'s `max` is symmetric). -/
theorem pairFactorAvg_comm {d : ℕ} (a b : Fin d → ℝ) : pairFactorAvg a b = pairFactorAvg b a := by
  unfold pairFactorAvg pairFactorGen
  simp_rw [max_comm (reflectCoord _ a _) (reflectCoord _ b _)]

/-- `toroidalShift` output always lies in `[0,1]` (a fortiori `[0,1)`). -/
theorem toroidalShift_mem_Icc {d : ℕ} (x s : Fin d → ℝ) (k : Fin d) :
    toroidalShift x s k ∈ Set.Icc (0:ℝ) 1 := by
  unfold toroidalShift
  exact ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩

/-- **The `n = 2` computing formula.** For two points in the unit cube,
`omegaBarSqD` collapses via `pairFactorAvg_diag`/`pairFactorAvg_comm` to a
single `pairFactorAvg(X0,X1)` term plus the two individual `crossFactorAvg`
terms. -/
theorem omegaBarSqD_n2_simplify {d : ℕ} (X0 X1 : Fin d → ℝ)
    (hX0 : ∀ k, X0 k ∈ Set.Icc (0:ℝ) 1) (hX1 : ∀ k, X1 k ∈ Set.Icc (0:ℝ) 1) :
    omegaBarSqD (![X0, X1] : Fin 2 → Fin d → ℝ) =
      1 / (2:ℝ) ^ (d + 1) + (1/2) * pairFactorAvg X0 X1 - crossFactorAvg X0 - crossFactorAvg X1
        + ((1:ℝ)/3) ^ d := by
  have hInCube : InCube (![X0, X1] : Fin 2 → Fin d → ℝ) := by
    intro i k
    fin_cases i
    · simpa using hX0 k
    · simpa using hX1 k
  rw [omegaBarSqD_computing_formula (![X0, X1] : Fin 2 → Fin d → ℝ) hInCube]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [pairFactorAvg_diag X0, pairFactorAvg_diag X1, pairFactorAvg_comm X1 X0]
  have h2d1 : (2:ℝ) ^ (d + 1) = 2 * 2 ^ d := by ring
  rw [h2d1]
  field_simp
  ring

/-- Wrap pattern for `pairFactorAvg`'s max-kink region: `true` iff `b ≤ a`. -/
noncomputable def pairWrapPattern {d : ℕ} (a b : Fin d → ℝ) : Fin d → Bool :=
  fun k => decide (b k ≤ a k)

theorem pairWrapPattern_spec {d : ℕ} (a b : Fin d → ℝ) (k : Fin d) :
    (b k ≤ a k) ↔ pairWrapPattern a b k = true := by
  simp [pairWrapPattern]

/-- **The geometric bridge for `n = 2`.** On the unit cube interior, the
equality `ω̄²(shift(X0,s), shift(X1,s)) = ω̄²(X0,X1)` is exactly the vanishing
of `diffPolyN2` at the canonical wrap patterns determined by `(X0,X1,s)`. -/
theorem omegaBarSqD_n2_diff_eq_zero_iff_on_interior {d : ℕ} (X0 X1 s : Fin d → ℝ)
    (hX0 : ∀ k, X0 k ∈ Set.Ico (0:ℝ) 1) (hX1 : ∀ k, X1 k ∈ Set.Ico (0:ℝ) 1)
    (hs : ∀ k, s k ∈ Set.Ico (0:ℝ) 1) :
    (omegaBarSqD (![toroidalShift X0 s, toroidalShift X1 s] : Fin 2 → Fin d → ℝ)
      = omegaBarSqD (![X0, X1] : Fin 2 → Fin d → ℝ)) ↔
    (eval (Sum.elim X0 (Sum.elim X1 s))
      (diffPolyN2 (pairWrapPattern X0 X1) (wrapPattern X0 s) (wrapPattern X1 s)
        (pairWrapPattern (toroidalShift X0 s) (toroidalShift X1 s))) = 0) := by
  set w_pair := pairWrapPattern X0 X1 with hwpairdef
  set w0 := wrapPattern X0 s with hw0def
  set w1 := wrapPattern X1 s with hw1def
  set w_pair' := pairWrapPattern (toroidalShift X0 s) (toroidalShift X1 s) with hwpair'def
  have h_shift0 : toroidalShift X0 s = fun k => X0 k + s k - (if w0 k then 1 else 0) :=
    toroidalShift_eq_on_region X0 s hX0 hs w0 (wrapPattern_spec X0 s)
  have h_shift1 : toroidalShift X1 s = fun k => X1 k + s k - (if w1 k then 1 else 0) :=
    toroidalShift_eq_on_region X1 s hX1 hs w1 (wrapPattern_spec X1 s)
  have hX0' : ∀ k, X0 k ∈ Set.Icc (0:ℝ) 1 := fun k => ⟨(hX0 k).1, le_of_lt (hX0 k).2⟩
  have hX1' : ∀ k, X1 k ∈ Set.Icc (0:ℝ) 1 := fun k => ⟨(hX1 k).1, le_of_lt (hX1 k).2⟩
  have h_obs : omegaBarSqD (![X0, X1] : Fin 2 → Fin d → ℝ) =
      1 / (2:ℝ) ^ (d + 1) + (1/2) * pairFactorAvg X0 X1 - crossFactorAvg X0 - crossFactorAvg X1
        + ((1:ℝ)/3) ^ d := omegaBarSqD_n2_simplify X0 X1 hX0' hX1'
  have h_shifted : omegaBarSqD (![toroidalShift X0 s, toroidalShift X1 s] : Fin 2 → Fin d → ℝ) =
      1 / (2:ℝ) ^ (d + 1) + (1/2) * pairFactorAvg (toroidalShift X0 s) (toroidalShift X1 s)
        - crossFactorAvg (toroidalShift X0 s) - crossFactorAvg (toroidalShift X1 s) + ((1:ℝ)/3) ^ d :=
    omegaBarSqD_n2_simplify (toroidalShift X0 s) (toroidalShift X1 s)
      (fun k => toroidalShift_mem_Icc X0 s k) (fun k => toroidalShift_mem_Icc X1 s k)
  rw [h_obs, h_shifted]
  unfold diffPolyN2
  simp only [eval_sub, eval_mul, eval_C,
    eval_pairFactorAvgPolyBaseN2, eval_pairFactorAvgPolyShiftedN2,
    eval_crossFactorAvgPolyX0BaseN2, eval_crossFactorAvgPolyX1BaseN2,
    eval_crossFactorAvgPolyX0ShiftedN2, eval_crossFactorAvgPolyX1ShiftedN2]
  rw [show (fun k => X0 k + s k - (if w0 k then (1:ℝ) else 0)) = toroidalShift X0 s from
      h_shift0.symm,
    show (fun k => X1 k + s k - (if w1 k then (1:ℝ) else 0)) = toroidalShift X1 s from
      h_shift1.symm]
  rw [show eval (Sum.elim (toroidalShift X0 s) (toroidalShift X1 s))
      (pairFactorAvgPoly w_pair') = pairFactorAvg (toroidalShift X0 s) (toroidalShift X1 s) from
    eval_pairFactorAvgPoly w_pair' _ _ (fun k => (pairWrapPattern_spec _ _ k).symm)]
  rw [show eval (Sum.elim X0 X1) (pairFactorAvgPoly w_pair) = pairFactorAvg X0 X1 from
    eval_pairFactorAvgPoly w_pair _ _ (fun k => (pairWrapPattern_spec _ _ k).symm)]
  constructor <;> intro h <;> linarith

/-! ### Measure-theoretic core: the n=2 difference is a.e. nonzero

Reuses `goodSet2`/`goodSet2_ae` and the triple-product equivalence `e3`
from `ToroidalShiftTwoShiftRegionDecomposition.lean` — the index type
`Fin d ⊕ Fin d ⊕ Fin d` and its `(X0,X1,s)`-shaped product measure are
identical in structure to that file's `(x,s1,s2)`. -/

set_option maxHeartbeats 1000000 in
/-- **Core nullity theorem, n=2.** For `d > 0`, under the product-uniform
measure on `(Fin d ⊕ Fin d ⊕ Fin d → ℝ)` (the triple `(X0, X1, s)`), the set
where `ω̄²` of the toroidally-shifted `n=2` dataset equals `ω̄²` of the
original has measure zero. -/
theorem omegaBarSqD_n2_diff_ae_null (d : ℕ) (hd : 0 < d) :
    (Measure.pi fun _ : Fin d ⊕ Fin d ⊕ Fin d => uniformOnUnitInterval)
      {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
        omegaBarSqD (![toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inr k))),
              toroidalShift (fun k => z (Sum.inr (Sum.inl k))) (fun k => z (Sum.inr (Sum.inr k)))] :
            Fin 2 → Fin d → ℝ)
          = omegaBarSqD (![fun k => z (Sum.inl k), fun k => z (Sum.inr (Sum.inl k))] :
            Fin 2 → Fin d → ℝ)} = 0 := by
  let μ := Measure.pi fun _ : Fin d ⊕ Fin d ⊕ Fin d => uniformOnUnitInterval
  set E : Set (Fin d ⊕ Fin d ⊕ Fin d → ℝ) :=
    {z | omegaBarSqD (![toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inr k))),
            toroidalShift (fun k => z (Sum.inr (Sum.inl k))) (fun k => z (Sum.inr (Sum.inr k)))] :
          Fin 2 → Fin d → ℝ)
        = omegaBarSqD (![fun k => z (Sum.inl k), fun k => z (Sum.inr (Sum.inl k))] :
          Fin 2 → Fin d → ℝ)} with hEdef
  set G : Set (Fin d ⊕ Fin d ⊕ Fin d → ℝ) := goodSet2 d with hGdef
  have hG_ae : ∀ᵐ z ∂μ, z ∈ G := goodSet2_ae d
  have hGc_null : μ (Gᶜ) = 0 := by
    rw [ae_iff] at hG_ae
    exact hG_ae
  have h_diffPoly_null (w_pair w0 w1 w_pair' : Fin d → Bool) :
      μ {z | eval z (diffPolyN2 w_pair w0 w1 w_pair') = 0} = 0 := by
    have hp_ne : diffPolyN2 (d := d) w_pair w0 w1 w_pair' ≠ 0 := diffPolyN2_ne_zero hd w_pair w0 w1 w_pair'
    exact mvPolynomial_ae_ne_zero_of_ne_zero_measure_fintype uniformOnUnitInterval
      (Fin d ⊕ Fin d ⊕ Fin d) (diffPolyN2 w_pair w0 w1 w_pair') hp_ne
  have h_containment : E ∩ G ⊆
      ⋃ (w_pair : Fin d → Bool), ⋃ (w0 : Fin d → Bool), ⋃ (w1 : Fin d → Bool),
        ⋃ (w_pair' : Fin d → Bool),
          {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ | eval z (diffPolyN2 w_pair w0 w1 w_pair') = 0} := by
    intro z hz
    rcases hz with ⟨hzE, hzG⟩
    set X0 := fun k : Fin d => z (Sum.inl k) with hX0def
    set X1 := fun k : Fin d => z (Sum.inr (Sum.inl k)) with hX1def
    set s := fun k : Fin d => z (Sum.inr (Sum.inr k)) with hsdef
    have hz_split : z = Sum.elim X0 (Sum.elim X1 s) := by
      ext i; rcases i with (k | k | k) <;> simp [hX0def, hX1def, hsdef]
    have hX0_Ico : ∀ k, X0 k ∈ Set.Ico (0:ℝ) 1 := hzG.1
    have hX1_Ico : ∀ k, X1 k ∈ Set.Ico (0:ℝ) 1 := hzG.2.1
    have hs_Ico : ∀ k, s k ∈ Set.Ico (0:ℝ) 1 := hzG.2.2
    have h_eq : omegaBarSqD (![toroidalShift X0 s, toroidalShift X1 s] : Fin 2 → Fin d → ℝ)
        = omegaBarSqD (![X0, X1] : Fin 2 → Fin d → ℝ) := hzE
    have h_diff_zero : eval (Sum.elim X0 (Sum.elim X1 s))
        (diffPolyN2 (pairWrapPattern X0 X1) (wrapPattern X0 s) (wrapPattern X1 s)
          (pairWrapPattern (toroidalShift X0 s) (toroidalShift X1 s))) = 0 :=
      ((omegaBarSqD_n2_diff_eq_zero_iff_on_interior X0 X1 s hX0_Ico hX1_Ico hs_Ico).mp h_eq)
    refine Set.mem_iUnion.mpr ⟨pairWrapPattern X0 X1, ?_⟩
    refine Set.mem_iUnion.mpr ⟨wrapPattern X0 s, ?_⟩
    refine Set.mem_iUnion.mpr ⟨wrapPattern X1 s, ?_⟩
    refine Set.mem_iUnion.mpr ⟨pairWrapPattern (toroidalShift X0 s) (toroidalShift X1 s), ?_⟩
    rw [Set.mem_ofPred_eq, hz_split]
    exact h_diff_zero
  have h_union_null : μ (⋃ (w_pair : Fin d → Bool), ⋃ (w0 : Fin d → Bool), ⋃ (w1 : Fin d → Bool),
      ⋃ (w_pair' : Fin d → Bool),
        {z | eval z (diffPolyN2 w_pair w0 w1 w_pair') = 0}) = 0 :=
    measure_iUnion_null (fun w_pair => measure_iUnion_null (fun w0 => measure_iUnion_null
      (fun w1 => measure_iUnion_null (fun w_pair' => h_diffPoly_null w_pair w0 w1 w_pair'))))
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

/-- **Product-measure version.** For `d > 0`, the set where `n=2`'s `ω̄²` of
the toroidally-shifted dataset equals `ω̄²` of the original has measure zero
under the triple product-uniform measure `(X0, (X1, s))`. -/
theorem omegaBarSqD_n2_diff_ae_null_prod (d : ℕ) (hd : 0 < d) :
    ((Measure.pi fun _ : Fin d => uniformOnUnitInterval).prod
      ((Measure.pi fun _ : Fin d => uniformOnUnitInterval).prod
        (Measure.pi fun _ : Fin d => uniformOnUnitInterval)))
      {q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) |
        omegaBarSqD (![toroidalShift q.1 q.2.2, toroidalShift q.2.1 q.2.2] : Fin 2 → Fin d → ℝ)
          = omegaBarSqD (![q.1, q.2.1] : Fin 2 → Fin d → ℝ)} = 0 := by
  let ν := (Measure.pi fun _ : Fin d => uniformOnUnitInterval).prod
    ((Measure.pi fun _ : Fin d => uniformOnUnitInterval).prod
      (Measure.pi fun _ : Fin d => uniformOnUnitInterval))
  let μ := Measure.pi fun _ : Fin d ⊕ Fin d ⊕ Fin d => uniformOnUnitInterval
  have he_mp : MeasurePreserving (e3 d) μ ν := e3_measurePreserving d
  have hset_eq : {q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) |
        omegaBarSqD (![toroidalShift q.1 q.2.2, toroidalShift q.2.1 q.2.2] : Fin 2 → Fin d → ℝ)
          = omegaBarSqD (![q.1, q.2.1] : Fin 2 → Fin d → ℝ)}
      = (e3 d) '' {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
        omegaBarSqD (![toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inr k))),
              toroidalShift (fun k => z (Sum.inr (Sum.inl k))) (fun k => z (Sum.inr (Sum.inr k)))] :
            Fin 2 → Fin d → ℝ)
          = omegaBarSqD (![fun k => z (Sum.inl k), fun k => z (Sum.inr (Sum.inl k))] :
            Fin 2 → Fin d → ℝ)} := by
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
  have hmeas_shift0 : Measurable (fun z : Fin d ⊕ Fin d ⊕ Fin d → ℝ =>
      toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inr k)))) := by
    apply measurable_pi_lambda; intro k; unfold toroidalShift; fun_prop
  have hmeas_shift1 : Measurable (fun z : Fin d ⊕ Fin d ⊕ Fin d → ℝ =>
      toroidalShift (fun k => z (Sum.inr (Sum.inl k))) (fun k => z (Sum.inr (Sum.inr k)))) := by
    apply measurable_pi_lambda; intro k; unfold toroidalShift; fun_prop
  have hmeas_matrix_shift : Measurable (fun z : Fin d ⊕ Fin d ⊕ Fin d → ℝ =>
      (![toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inr k))),
          toroidalShift (fun k => z (Sum.inr (Sum.inl k))) (fun k => z (Sum.inr (Sum.inr k)))] :
        Fin 2 → Fin d → ℝ)) := by
    apply measurable_pi_lambda; intro i
    fin_cases i
    · simpa using hmeas_shift0
    · simpa using hmeas_shift1
  have h1 : Measurable (fun z : Fin d ⊕ Fin d ⊕ Fin d → ℝ =>
      omegaBarSqD (![toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inr k))),
            toroidalShift (fun k => z (Sum.inr (Sum.inl k))) (fun k => z (Sum.inr (Sum.inr k)))] :
          Fin 2 → Fin d → ℝ)) :=
    measurable_omegaBarSqD.comp hmeas_matrix_shift
  have hmeas_matrix_base : Measurable (fun z : Fin d ⊕ Fin d ⊕ Fin d → ℝ =>
      (![fun k => z (Sum.inl k), fun k => z (Sum.inr (Sum.inl k))] : Fin 2 → Fin d → ℝ)) := by
    apply measurable_pi_lambda; intro i
    fin_cases i
    · simpa using Measurable.of_eval (fun k => measurable_pi_apply (Sum.inl k))
    · simpa using Measurable.of_eval (fun k => measurable_pi_apply (Sum.inr (Sum.inl k)))
  have h2 : Measurable (fun z : Fin d ⊕ Fin d ⊕ Fin d → ℝ =>
      omegaBarSqD (![fun k => z (Sum.inl k), fun k => z (Sum.inr (Sum.inl k))] : Fin 2 → Fin d → ℝ)) :=
    measurable_omegaBarSqD.comp hmeas_matrix_base
  have h_meas : MeasurableSet
      {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
        omegaBarSqD (![toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inr k))),
              toroidalShift (fun k => z (Sum.inr (Sum.inl k))) (fun k => z (Sum.inr (Sum.inr k)))] :
            Fin 2 → Fin d → ℝ)
          = omegaBarSqD (![fun k => z (Sum.inl k), fun k => z (Sum.inr (Sum.inl k))] :
            Fin 2 → Fin d → ℝ)} := by
    have hset_eq2 : {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
        omegaBarSqD (![toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inr k))),
              toroidalShift (fun k => z (Sum.inr (Sum.inl k))) (fun k => z (Sum.inr (Sum.inr k)))] :
            Fin 2 → Fin d → ℝ)
          = omegaBarSqD (![fun k => z (Sum.inl k), fun k => z (Sum.inr (Sum.inl k))] :
            Fin 2 → Fin d → ℝ)}
        = (fun z : Fin d ⊕ Fin d ⊕ Fin d → ℝ =>
            omegaBarSqD (![toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inr k))),
                  toroidalShift (fun k => z (Sum.inr (Sum.inl k))) (fun k => z (Sum.inr (Sum.inr k)))] :
                Fin 2 → Fin d → ℝ)
              - omegaBarSqD (![fun k => z (Sum.inl k), fun k => z (Sum.inr (Sum.inl k))] :
                Fin 2 → Fin d → ℝ)) ⁻¹' {0} := by
      ext z; simp [sub_eq_zero]
    rw [hset_eq2]
    exact (h1.sub h2) (measurableSet_singleton 0)
  have he_symm_mp : MeasurePreserving (e3 d).symm ν μ := he_mp.symm (e3 d)
  have himg_eq : (e3 d) '' {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
        omegaBarSqD (![toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inr k))),
              toroidalShift (fun k => z (Sum.inr (Sum.inl k))) (fun k => z (Sum.inr (Sum.inr k)))] :
            Fin 2 → Fin d → ℝ)
          = omegaBarSqD (![fun k => z (Sum.inl k), fun k => z (Sum.inr (Sum.inl k))] :
            Fin 2 → Fin d → ℝ)}
      = (e3 d).symm ⁻¹' {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
        omegaBarSqD (![toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inr k))),
              toroidalShift (fun k => z (Sum.inr (Sum.inl k))) (fun k => z (Sum.inr (Sum.inr k)))] :
            Fin 2 → Fin d → ℝ)
          = omegaBarSqD (![fun k => z (Sum.inl k), fun k => z (Sum.inr (Sum.inl k))] :
            Fin 2 → Fin d → ℝ)} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨(e3 d).symm y, hy, by simp⟩
  have h_image : ν ((e3 d) '' {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
        omegaBarSqD (![toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inr k))),
              toroidalShift (fun k => z (Sum.inr (Sum.inl k))) (fun k => z (Sum.inr (Sum.inr k)))] :
            Fin 2 → Fin d → ℝ)
          = omegaBarSqD (![fun k => z (Sum.inl k), fun k => z (Sum.inr (Sum.inl k))] :
            Fin 2 → Fin d → ℝ)})
      = μ {z : Fin d ⊕ Fin d ⊕ Fin d → ℝ |
        omegaBarSqD (![toroidalShift (fun k => z (Sum.inl k)) (fun k => z (Sum.inr (Sum.inr k))),
              toroidalShift (fun k => z (Sum.inr (Sum.inl k))) (fun k => z (Sum.inr (Sum.inr k)))] :
            Fin 2 → Fin d → ℝ)
          = omegaBarSqD (![fun k => z (Sum.inl k), fun k => z (Sum.inr (Sum.inl k))] :
            Fin 2 → Fin d → ℝ)} := by
    rw [himg_eq, ← Measure.map_apply he_symm_mp.measurable h_meas, he_symm_mp.map_eq]
  rw [h_image, omegaBarSqD_n2_diff_ae_null d hd]

/-! ### Wiring into `allStats_rand_no_ties`'s `hAtomless`, for `n = 2` -/

/-- `X : Fin 2 → α` always equals `![X 0, X 1]`. -/
theorem fin2_eq_matrix {α : Type*} (X : Fin 2 → α) : X = ![X 0, X 1] := by
  funext i; fin_cases i <;> rfl

/-- **`hAtomless` is discharged for `n = 2`, at the `(0, c.succ)` pair.**
Marginalizes the joint `(data, all `B` shifts)` product measure down to
`(X0, X1, shift c)` via `measurePreserving_eval_pair` (the two data-index
coordinates `0 ≠ 1` of `Fin 2`) and `measurePreserving_eval` (the shift
index), reassociated via `measurePreserving_prodAssoc`, then applies
`omegaBarSqD_n2_diff_ae_null_prod`. -/
theorem hAtomless_zero_succ_n2 {d B : ℕ} (hd : 0 < d) (c : Fin B) :
    (((dataMeasure 2 d).prod (Measure.pi fun _ : Fin B => shiftMeasure d)).map
      (fun p : (Fin 2 → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
        allStats p.1 p.2 0 - allStats p.1 p.2 c.succ)) {(0:ℝ)} = 0 := by
  set f : (Fin 2 → Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) := fun x => (x 0, x 1) with hfdef
  set g : (Fin B → Fin d → ℝ) → (Fin d → ℝ) := Function.eval c with hgdef
  have hf : MeasurePreserving f (dataMeasure 2 d) ((shiftMeasure d).prod (shiftMeasure d)) :=
    measurePreserving_eval_pair (fun _ : Fin 2 => shiftMeasure d) (by decide : (0:Fin 2) ≠ 1)
  have hg : MeasurePreserving g (Measure.pi fun _ : Fin B => shiftMeasure d) (shiftMeasure d) :=
    measurePreserving_eval (fun _ : Fin B => shiftMeasure d) c
  have hfg : MeasurePreserving (Prod.map f g)
      ((dataMeasure 2 d).prod (Measure.pi fun _ : Fin B => shiftMeasure d))
      (((shiftMeasure d).prod (shiftMeasure d)).prod (shiftMeasure d)) := hf.prod hg
  have hassoc : MeasurePreserving MeasurableEquiv.prodAssoc
      (((shiftMeasure d).prod (shiftMeasure d)).prod (shiftMeasure d))
      ((shiftMeasure d).prod ((shiftMeasure d).prod (shiftMeasure d))) :=
    measurePreserving_prodAssoc (shiftMeasure d) (shiftMeasure d) (shiftMeasure d)
  have hfull : MeasurePreserving (MeasurableEquiv.prodAssoc ∘ (Prod.map f g))
      ((dataMeasure 2 d).prod (Measure.pi fun _ : Fin B => shiftMeasure d))
      ((shiftMeasure d).prod ((shiftMeasure d).prod (shiftMeasure d))) := hassoc.comp hfg
  set φ : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) → ℝ := fun q =>
      omegaBarSqD (![q.1, q.2.1] : Fin 2 → Fin d → ℝ)
        - omegaBarSqD (![toroidalShift q.1 q.2.2, toroidalShift q.2.1 q.2.2] : Fin 2 → Fin d → ℝ)
    with hφdef
  have hcomp : (fun p : (Fin 2 → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
      allStats p.1 p.2 0 - allStats p.1 p.2 c.succ)
      = φ ∘ (MeasurableEquiv.prodAssoc ∘ (Prod.map f g)) := by
    funext p
    show allStats p.1 p.2 0 - allStats p.1 p.2 c.succ
      = φ (MeasurableEquiv.prodAssoc (f p.1, g p.2))
    rw [allStats_zero, allStats_succ]
    show stat p.1 - stat (toroidalShiftDataset p.1 (p.2 c))
      = φ (MeasurableEquiv.prodAssoc (f p.1, g p.2))
    show omegaBarSqD p.1 - omegaBarSqD (toroidalShiftDataset p.1 (p.2 c))
      = φ (MeasurableEquiv.prodAssoc (f p.1, g p.2))
    have hMap : MeasurableEquiv.prodAssoc (f p.1, g p.2) = (p.1 0, (p.1 1, p.2 c)) := rfl
    rw [hMap]
    show omegaBarSqD p.1 - omegaBarSqD (toroidalShiftDataset p.1 (p.2 c))
      = omegaBarSqD (![p.1 0, p.1 1] : Fin 2 → Fin d → ℝ)
        - omegaBarSqD (![toroidalShift (p.1 0) (p.2 c), toroidalShift (p.1 1) (p.2 c)] :
          Fin 2 → Fin d → ℝ)
    rw [← fin2_eq_matrix p.1]
    have h_ts : toroidalShiftDataset p.1 (p.2 c)
        = (![toroidalShift (p.1 0) (p.2 c), toroidalShift (p.1 1) (p.2 c)] : Fin 2 → Fin d → ℝ) := by
      funext i
      fin_cases i <;> rfl
    rw [h_ts]
  rw [hcomp]
  have hφ_meas1 : Measurable (fun q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      omegaBarSqD (![q.1, q.2.1] : Fin 2 → Fin d → ℝ)) := by
    have hmeas_mat : Measurable (fun q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        (![q.1, q.2.1] : Fin 2 → Fin d → ℝ)) := by
      apply measurable_pi_lambda; intro i
      fin_cases i
      · simpa using measurable_fst
      · show Measurable (fun q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) => q.2.1)
        fun_prop
    exact measurable_omegaBarSqD.comp hmeas_mat
  have hφ_meas2 : Measurable (fun q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
      omegaBarSqD (![toroidalShift q.1 q.2.2, toroidalShift q.2.1 q.2.2] : Fin 2 → Fin d → ℝ)) := by
    have hshift1 : Measurable (fun q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        toroidalShift q.1 q.2.2) := by
      apply measurable_pi_lambda; intro k; unfold toroidalShift; fun_prop
    have hshift2 : Measurable (fun q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        toroidalShift q.2.1 q.2.2) := by
      apply measurable_pi_lambda; intro k; unfold toroidalShift; fun_prop
    have hmeas_mat : Measurable (fun q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) =>
        (![toroidalShift q.1 q.2.2, toroidalShift q.2.1 q.2.2] : Fin 2 → Fin d → ℝ)) := by
      apply measurable_pi_lambda; intro i
      fin_cases i
      · simpa using hshift1
      · simpa using hshift2
    exact measurable_omegaBarSqD.comp hmeas_mat
  have hφ_meas : Measurable φ := hφ_meas1.sub hφ_meas2
  rw [← Measure.map_map hφ_meas hfull.measurable, hfull.map_eq,
    Measure.map_apply hφ_meas (measurableSet_singleton (0:ℝ))]
  have hset_eq : φ ⁻¹' {(0:ℝ)}
      = {q : (Fin d → ℝ) × ((Fin d → ℝ) × (Fin d → ℝ)) |
          omegaBarSqD (![toroidalShift q.1 q.2.2, toroidalShift q.2.1 q.2.2] : Fin 2 → Fin d → ℝ)
          = omegaBarSqD (![q.1, q.2.1] : Fin 2 → Fin d → ℝ)} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hφdef, sub_eq_zero]
    exact eq_comm
  rw [hset_eq]
  exact omegaBarSqD_n2_diff_ae_null_prod d hd

end SteinGate
