/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Obligation #3: the *direct* countable comparison estimate (unclipped resolvent iteration)

**Topic.** `Coupling/FoellmerCountable.lean` proves Föllmer's Lemma 2.3 for an arbitrary index
type `ι`, but only in the local test class `IsEstimateELocal` (Föllmer's `C(E)`). Every earlier
attempt at a *global* estimate ran into the clipped-iteration **direction obstruction** recorded
in `docs/obligation3_dependent_case_2026-10-30.md`: the clipped vectors `a^J` are antitone in the
witness `J`, while `IsEstimateE` is monotone *upward* in the coefficient vector, so `⨅_J a^J`
does not inherit the per-`J` bounds.

**What this file does instead.** It iterates Föllmer's *unclipped* one-site update
`a ↦ aC + b` (`targetVecE`) from a constant **supersolution** `c`, with

`c := max 2 (B / (1 - β))`,

where `B` bounds the cross-kernel discrepancy `b` and `β < 1` is Dobrushin's column-sum bound
`∑'_i C i k ≤ β`. The structural facts are:

* the iteration is **nonincreasing** (`iterV_antitone`), because the constant start is a
  supersolution of the update;
* the resolvent vector `bD` (`dsumVec`) is a **fixed point** of the update
  (`targetVecE_dsumVec`, consuming `FoellmerResolvent.targetVecE_target`), and a **lower** bound
  for every iterate;
* hence every iterate is squeezed between `bD` and `bD + c·βⁿ` (`iterV_squeeze`): the excess is
  geometric and *uniform in the site*.

Because each iterate lies *below* its predecessor, the finite-witness `min`-clip of
`isEstimateELocal_updateOn` is **inactive**, and `isEstimateELocal_targetVecE_of_le` upgrades a
local estimate at `a` to a local estimate at `aC + b` — no limit over the witness `J` is taken,
so the direction obstruction never arises. Composing the squeeze with the local estimate yields
`IsEstimateELocal (bD)` with the **correct** vector (the clipped limit `⨅_J a^J` was only a valid
*upper* bound, hence a weaker statement).

A final uniform-approximation argument (`estimate_dsumVec_of_uniformLocal`) extends the bound
from the local class to its uniform closure — Föllmer's own test class `C(E)`. That step needs
the total mass `∑'_i (bD)_i` to be finite, and `lip₁` for `E1` (the kernel pair only carries
`lip₂`).

**The general bounded-`f` case.** The route above cannot reach it as it stands: passing from the
iterates to `bD` needs the tail control `∑'_{i ∉ s} a_i · osc_i f → 0`, and the constant start
`1` has infinite total mass, so the tail never vanishes for `f` with `∑'_i osc_i f = ⊤`. The final
section isolates the exact repair: iterate from a **summable, Künsch-tilted** start `w` instead of
a constant. Under a *weighted* base estimate `IsEstimateE E1 E2 w`, the tilted eigenvalue bound
`∑'_j w_j·C j k ≤ β·w_k`, the weighted discrepancy bound `b_k ≤ (1-β)·w_k`, and
`∑'_i w_i ≠ ⊤`, the excess of the iteration is `βⁿ·w` — now decaying *in the site* — and
`isEstimateE_dsumVec_of_tilted` proves the estimate for **every** bounded `f`
(`IsEstimateE E1 E2 (dsumVec C b)`). Producing such a `w` (on a lattice,
`w k = ofReal (exp (-(λ)·d k k₀))`, with `∑'_i w_i ≠ ⊤` from finite shell growth) and producing
the weighted base estimate are the remaining analytic inputs; both are strictly stronger than
Föllmer's `a ≡ 1`, and neither follows from `FoellmerKernelPair`. See
`docs/obligation3_dependent_case_2026-10-30.md` (section dated 2026-11-03).

## Roadmap

- ✔ `dsumVec`, `targetVecE_dsumVec` — the resolvent vector and its fixed-point identity.
- ✔ `targetVecE_mono`, `const_supersolution`, `dsumVec_le_const` — monotonicity and the bounded
  constant supersolution.
- ✔ `iterV`, `iterV_antitone`, `iterV_squeeze` — the unclipped iteration and its squeeze.
- ✔ `isEstimateELocal_targetVecE_of_le` — unclipped propagation inside the local class.
- ✔ `isEstimateELocal_dsumVec` — the comparison estimate in the local class, correct vector.
- ✔ `IsUniformLocal`, `estimate_dsumVec_of_uniformLocal` — the estimate on `C(E)`.
- ✔ `estimate_dsumVec_of_uniformLocal_of_two` — the same with the base case discharged.
- ✔ `iterFrom`, `iterFrom_squeeze`, `targetVecE_le_of_tilted`, `estimate_targetVecE_of_le` —
  the weighted-start iteration and its site-decaying excess.
- ✔ `isEstimateE_dsumVec_of_tilted` — **the estimate for every bounded `f`**, conditional on a
  weighted base estimate plus a summable Künsch tilt.
- ⏳ producing the summable tilt and the weighted base estimate for a concrete Gibbs
  specification (per-model input; not derivable from `FoellmerKernelPair`).
-/

import SteinGate.Coupling.FoellmerCountable
import SteinGate.Coupling.FoellmerResolvent
import SteinGate.Coupling.FoellmerOscWeighted

namespace SteinGate

open scoped BigOperators ENNReal

variable {ι : Type*} [DecidableEq ι]
variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

noncomputable section

/-! ## The resolvent vector `b · D`

`dsumVec C b` is Föllmer's `bD`, the limit vector of the unclipped iteration. It is defined with
the `ℝ≥0∞`-valued resolvent `Dsum (ofReal ∘ C)` of `DobrushinDecay.lean`, so no summability
side condition is needed for the definition itself. -/

/-- **The resolvent-weighted discrepancy vector** `(bD)_j = ∑'_i b_i · Dsum γ i j`, with
`γ = ofReal ∘ C`. This is the vector Föllmer's Theorem 2.4 converges to, and the vector the
countable comparison estimate must be stated with. -/
def dsumVec (C : ι → ι → ℝ) (b : ι → ℝ) (j : ι) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (b i) * Dsum (fun x y => ENNReal.ofReal (C x y)) i j

omit [DecidableEq ι] in
/-- **`bD` is a fixed point of Föllmer's one-site update** `a ↦ aC + b`. Direct instance of
`FoellmerResolvent.targetVecE_target`. -/
theorem targetVecE_dsumVec (C : ι → ι → ℝ) (b : ι → ℝ) :
    targetVecE C b (dsumVec C b) = dsumVec C b :=
  targetVecE_target C b (fun x y => ENNReal.ofReal (C x y)) fun _ _ => rfl

omit [DecidableEq ι] in
/-- **The update `a ↦ aC + b` is monotone** in the coefficient vector. -/
theorem targetVecE_mono (C : ι → ι → ℝ) (b : ι → ℝ) {a a' : ι → ℝ≥0∞} (h : ∀ i, a i ≤ a' i) :
    ∀ i, targetVecE C b a i ≤ targetVecE C b a' i := by
  intro i
  refine add_le_add (ENNReal.tsum_le_tsum fun j => ?_) le_rfl
  exact mul_le_mul_left (h j) _

omit [DecidableEq ι] in
/-- **The resolvent vector is bounded by the constant supersolution.** If `b ≤ B` and the
Dobrushin column sums are `≤ β < 1`, then `(bD)_i ≤ c` for every `c ≥ B/(1−β)`; in particular
`bD` is finite. Route: `bD = b·D` with `b ≤ B`, `D`'s column sums bounded by `(1-β)⁻¹`
(`Dsum_col_sum_le`), and `B·(1-β)⁻¹ ≤ c`. -/
theorem dsumVec_le_const (C : ι → ι → ℝ) (b : ι → ℝ) {β B c : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hC_col : ∀ k, (∑' i, ENNReal.ofReal (C i k)) ≤ ENNReal.ofReal β)
    (hb_le : ∀ i, b i ≤ B) (hB0 : 0 ≤ B) (hcB : B ≤ c * (1 - β)) :
    ∀ i, dsumVec C b i ≤ ENNReal.ofReal c := by
  have h1mβ : (0 : ℝ) < 1 - β := by linarith
  have h1mβ_eq : (1 : ℝ≥0∞) - ENNReal.ofReal β = ENNReal.ofReal (1 - β) := by
    rw [ENNReal.ofReal_sub 1 hβ0, ENNReal.ofReal_one]
  have hinv : (1 - ENNReal.ofReal β)⁻¹ = ENNReal.ofReal ((1 - β)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos h1mβ, h1mβ_eq]
  have hBc : B * (1 - β)⁻¹ ≤ c := by
    have h2 : B * (1 - β)⁻¹ ≤ (c * (1 - β)) * (1 - β)⁻¹ :=
      mul_le_mul_of_nonneg_right hcB (inv_nonneg.mpr h1mβ.le)
    rwa [mul_assoc, mul_inv_cancel₀ h1mβ.ne', mul_one] at h2
  intro i
  have hcolD : (∑' j, Dsum (fun x y => ENNReal.ofReal (C x y)) j i) ≤
      (1 - ENNReal.ofReal β)⁻¹ :=
    Dsum_col_sum_le _ (ENNReal.ofReal_lt_one.mpr hβ1) (fun k => hC_col k) i
  have hbB : ∀ j, ENNReal.ofReal (b j) ≤ ENNReal.ofReal B :=
    fun j => ENNReal.ofReal_le_ofReal (hb_le j)
  calc dsumVec C b i
      = ∑' j, ENNReal.ofReal (b j) * Dsum (fun x y => ENNReal.ofReal (C x y)) j i := rfl
    _ ≤ ∑' j, ENNReal.ofReal B * Dsum (fun x y => ENNReal.ofReal (C x y)) j i :=
        ENNReal.tsum_le_tsum fun j => mul_le_mul_left (hbB j) _
    _ = ENNReal.ofReal B * (∑' j, Dsum (fun x y => ENNReal.ofReal (C x y)) j i) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal B * (1 - ENNReal.ofReal β)⁻¹ := mul_le_mul_right hcolD _
    _ = ENNReal.ofReal B * ENNReal.ofReal ((1 - β)⁻¹) := by rw [hinv]
    _ = ENNReal.ofReal (B * (1 - β)⁻¹) := by rw [ENNReal.ofReal_mul hB0]
    _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal hBc

/-! ## The constant supersolution -/

omit [DecidableEq ι] in
/-- **The constant `c` is a supersolution of the update** whenever `c·(1-β) ≥ B`. Writing
`targetVecE C b (const c) k = c·(∑'_i C i k) + b k`, the column-sum bound and `b ≤ B` give
`c·β + B ≤ c`. -/
theorem const_supersolution (C : ι → ι → ℝ) (b : ι → ℝ) {β B c : ℝ}
    (hC_col : ∀ k, (∑' i, ENNReal.ofReal (C i k)) ≤ ENNReal.ofReal β)
    (hb_le : ∀ i, b i ≤ B) (hβ0 : 0 ≤ β) (hB0 : 0 ≤ B) (hc0 : 0 ≤ c)
    (hcB : B ≤ c * (1 - β)) :
    ∀ i, targetVecE C b (fun _ => ENNReal.ofReal c) i ≤ ENNReal.ofReal c := by
  intro i
  have htarget : targetVecE C b (fun _ => ENNReal.ofReal c) i
      = ENNReal.ofReal c * (∑' j, ENNReal.ofReal (C j i)) + ENNReal.ofReal (b i) := by
    unfold targetVecE
    rw [ENNReal.tsum_mul_left]
  rw [htarget]
  calc ENNReal.ofReal c * (∑' j, ENNReal.ofReal (C j i)) + ENNReal.ofReal (b i)
      ≤ ENNReal.ofReal c * ENNReal.ofReal β + ENNReal.ofReal B :=
        add_le_add (mul_le_mul_right (hC_col i) _) (ENNReal.ofReal_le_ofReal (hb_le i))
    _ = ENNReal.ofReal (c * β) + ENNReal.ofReal B := by rw [ENNReal.ofReal_mul hc0]
    _ = ENNReal.ofReal (c * β + B) := by
        rw [ENNReal.ofReal_add (mul_nonneg hc0 hβ0) hB0]
    _ ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal (by nlinarith)

/-! ## The unclipped iteration from a constant supersolution -/

/-- **The unclipped Föllmer iteration** started at the constant `c`: `iterV 0 = c`,
`iterV (n+1) = targetVecE C b (iterV n)`. Unlike `iterClip`, no `min`-clip is applied, so the
iterate is the genuine `n`-th Föllmer iterate. -/
def iterV (c : ℝ) (C : ι → ι → ℝ) (b : ι → ℝ) : ℕ → ι → ℝ≥0∞
  | 0 => fun _ => ENNReal.ofReal c
  | (n + 1) => targetVecE C b (iterV c C b n)

omit [DecidableEq ι] in
@[simp] theorem iterV_zero (c : ℝ) (C : ι → ι → ℝ) (b : ι → ℝ) :
    iterV c C b 0 = fun _ => ENNReal.ofReal c := rfl

omit [DecidableEq ι] in
@[simp] theorem iterV_succ (c : ℝ) (C : ι → ι → ℝ) (b : ι → ℝ) (n : ℕ) :
    iterV c C b (n + 1) = targetVecE C b (iterV c C b n) := rfl

omit [DecidableEq ι] in
/-- **The iteration is nonincreasing** when the start is a supersolution. -/
theorem iterV_antitone (c : ℝ) (C : ι → ι → ℝ) (b : ι → ℝ)
    (hCsol : ∀ i, targetVecE C b (fun _ => ENNReal.ofReal c) i ≤ ENNReal.ofReal c) :
    ∀ n i, iterV c C b (n + 1) i ≤ iterV c C b n i := by
  intro n
  induction n with
  | zero => intro i; exact hCsol i
  | succ n ih => intro i; exact targetVecE_mono C b ih i

omit [DecidableEq ι] in
/-- **Every iterate is below the constant start.** -/
theorem iterV_le_const (c : ℝ) (C : ι → ι → ℝ) (b : ι → ℝ)
    (hCsol : ∀ i, targetVecE C b (fun _ => ENNReal.ofReal c) i ≤ ENNReal.ofReal c) :
    ∀ n i, iterV c C b n i ≤ ENNReal.ofReal c := by
  intro n
  induction n with
  | zero => intro i; exact le_rfl
  | succ n ih => intro i; exact (iterV_antitone c C b hCsol n i).trans (ih i)

omit [DecidableEq ι] in
/-- **The `n`-th iterate is squeezed: `iterV n ≤ bD + c·βⁿ`.** The geometric excess is uniform
in the site; this is the quantitative content the clipped-iteration route lacked.

*Proof route.* Induction on `n`. The step writes
`iterV (n+1) = (iterV n)C + b ≤ (bD + cβⁿ)C + b = bD + cβⁿ·(column sum)` using the fixed-point
identity `targetVecE_dsumVec` and Tonelli, and then applies Dobrushin's column-sum bound
`∑'_i C i k ≤ β`. -/
theorem iterV_squeeze (c : ℝ) (C : ι → ι → ℝ) (b : ι → ℝ) {β : ℝ}
    (hC_col : ∀ k, (∑' i, ENNReal.ofReal (C i k)) ≤ ENNReal.ofReal β)
    (hβ0 : 0 ≤ β) (hc0 : 0 ≤ c) :
    ∀ n i, iterV c C b n i ≤ dsumVec C b i + ENNReal.ofReal (c * β ^ n) := by
  intro n
  induction n with
  | zero =>
      intro i
      have h0 : ENNReal.ofReal (c * β ^ 0) = ENNReal.ofReal c := by rw [pow_zero, mul_one]
      rw [h0, iterV_zero]
      exact le_add_left (le_refl (ENNReal.ofReal c))
  | succ n ih =>
      intro i
      have hstep : iterV c C b (n + 1) i
          = (∑' j, iterV c C b n j * ENNReal.ofReal (C j i)) + ENNReal.ofReal (b i) := rfl
      rw [hstep]
      have hmono : (∑' j, iterV c C b n j * ENNReal.ofReal (C j i))
          ≤ ∑' j, (dsumVec C b j + ENNReal.ofReal (c * β ^ n)) * ENNReal.ofReal (C j i) :=
        ENNReal.tsum_le_tsum fun j => mul_le_mul_left (ih j) _
      have hsplit : (∑' j, (dsumVec C b j + ENNReal.ofReal (c * β ^ n)) * ENNReal.ofReal (C j i))
          = (∑' j, dsumVec C b j * ENNReal.ofReal (C j i))
            + ENNReal.ofReal (c * β ^ n) * (∑' j, ENNReal.ofReal (C j i)) := by
        rw [← ENNReal.tsum_mul_left (a := ENNReal.ofReal (c * β ^ n))
          (f := fun j => ENNReal.ofReal (C j i)),
          ← ENNReal.tsum_add]
        exact tsum_congr fun j => by rw [add_mul]
      have hfix : (∑' j, dsumVec C b j * ENNReal.ofReal (C j i)) + ENNReal.ofReal (b i)
          = dsumVec C b i := by
        have h := congrFun (targetVecE_dsumVec C b) i
        unfold targetVecE at h
        exact h
      calc (∑' j, iterV c C b n j * ENNReal.ofReal (C j i)) + ENNReal.ofReal (b i)
          ≤ ((∑' j, dsumVec C b j * ENNReal.ofReal (C j i))
              + ENNReal.ofReal (c * β ^ n) * (∑' j, ENNReal.ofReal (C j i)))
            + ENNReal.ofReal (b i) := by
            rw [hsplit] at hmono
            exact add_le_add hmono (le_refl _)
        _ = ((∑' j, dsumVec C b j * ENNReal.ofReal (C j i)) + ENNReal.ofReal (b i))
              + ENNReal.ofReal (c * β ^ n) * (∑' j, ENNReal.ofReal (C j i)) := by
            rw [add_right_comm]
        _ ≤ dsumVec C b i + ENNReal.ofReal (c * β ^ n) * ENNReal.ofReal β := by
            rw [hfix]
            exact add_le_add (le_refl _) (mul_le_mul_right (hC_col i) _)
        _ = dsumVec C b i + ENNReal.ofReal (c * β ^ (n + 1)) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hc0 (pow_nonneg hβ0 n))]
            congr 1
            rw [mul_assoc, ← pow_succ]

/-! ## Propagation of the local estimate through the unclipped update

The `min`-clip of `isEstimateELocal_updateOn` is *inactive* whenever the update is below the
previous vector, so the finite-witness clip can be dropped and — crucially — no limit over the
witness is taken. -/

/-- **The unclipped update preserves local estimates** when it does not increase the vector.

*Proof route.* For a test function local on `J`, apply `isEstimateELocal_updateOn` at the very
witness `J`; there the clipped vector is `min a (aC+b) = aC + b` (because `aC + b ≤ a`) on `J`
and `a` off `J`, where the oscillation vanishes anyway. -/
theorem isEstimateELocal_targetVecE_of_le
    (E1 E2 : (Config ι S → ℝ) → ℝ) (κ₁ κ₂ : ι → Config ι S → S → ℝ)
    {R : ι → Finset ι} (hR : FiniteRange κ₁ R)
    (hpair : FoellmerKernelPair E1 E2 κ₁ κ₂)
    (C : ι → ι → ℝ)
    (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ₁ k x t - κ₁ k y t| ≤ C i k)
    (b : ι → ℝ) (hb_bound : ∀ k x, (1 / 2) * ∑ t : S, |κ₁ k x t - κ₂ k x t| ≤ b k)
    {a : ι → ℝ≥0∞} (ha : IsEstimateELocal E1 E2 a) (hle : ∀ i, targetVecE C b a i ≤ a i) :
    IsEstimateELocal E1 E2 (targetVecE C b a) := by
  intro f J hf M hM
  refine (isEstimateELocal_updateOn E1 E2 κ₁ κ₂ hR hpair C hC_bound b hb_bound a ha J
    f J hf M hM).trans (le_of_eq ?_)
  refine tsum_congr fun i => ?_
  by_cases hi : i ∈ J
  · rw [updateOnE_mem J a (targetVecE C b a) i hi, min_eq_right (hle i)]
  · rw [show updateOnE J a (targetVecE C b a) i = a i from by
      unfold updateOnE; rw [ite_eq_right hi],
      osc_eq_zero_of_not_mem J f hf i hi, mul_zero, mul_zero]

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- **`IsEstimateELocal` is monotone** in the coefficient vector. -/
theorem isEstimateELocal_mono (E1 E2 : (Config ι S → ℝ) → ℝ) {a a' : ι → ℝ≥0∞}
    (hle : ∀ i, a i ≤ a' i) (h : IsEstimateELocal E1 E2 a) : IsEstimateELocal E1 E2 a' := by
  intro f J hf M hM
  refine (h f J hf M hM).trans (ENNReal.tsum_le_tsum fun i => ?_)
  exact mul_le_mul_left (hle i) _

/-! ## The comparison estimate in the local class (`IsEstimateELocal`) -/

/-- **The direct countable comparison estimate, local test class.** For a finite-range first
kernel `κ₁`, Dobrushin column-sum summability `∑'_i C i k ≤ β < 1`, a bounded cross-kernel
discrepancy `b ≤ B`, and the local base estimate `IsEstimateELocal E1 E2 (fun _ => 2)`
(supplied by `isEstimateELocal_two` from the sup-norm Lipschitz and constant-fixing properties
of `E1`, `E2`), the resolvent vector `bD` is a local estimate:

`|E1 f − E2 f| ≤ ∑'_i (bD)_i · osc_i f` for every `f` local on a finite set.

*Proof route.* Iterate `a ↦ aC + b` from the constant `c = max 2 (B/(1−β))`, which is a
supersolution, so the iteration is nonincreasing (`iterV_antitone`) and the clip in
`isEstimateELocal_targetVecE_of_le` is inactive. Each iterate is a local estimate, and
`iterV_squeeze` bounds it by `bD + c·βⁿ` pointwise. For `f` local, the weighted sum is a finite
sum, so the excess `c·βⁿ·∑_{i∈J} osc_i f` tends to `0` and the bound passes to `bD`. -/
theorem isEstimateELocal_dsumVec
    (E1 E2 : (Config ι S → ℝ) → ℝ) (κ₁ κ₂ : ι → Config ι S → S → ℝ)
    {R : ι → Finset ι} (hR : FiniteRange κ₁ R)
    (hpair : FoellmerKernelPair E1 E2 κ₁ κ₂)
    (C : ι → ι → ℝ)
    (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ₁ k x t - κ₁ k y t| ≤ C i k)
    (b : ι → ℝ) (hb_bound : ∀ k x, (1 / 2) * ∑ t : S, |κ₁ k x t - κ₂ k x t| ≤ b k)
    (hbase : IsEstimateELocal E1 E2 (fun _ => 2))
    {β B : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hC_col : ∀ k, (∑' i, ENNReal.ofReal (C i k)) ≤ ENNReal.ofReal β)
    (hb_le : ∀ i, b i ≤ B) (hB0 : 0 ≤ B) :
    IsEstimateELocal E1 E2 (dsumVec C b) := by
  classical
  -- the constant `c = max 2 (B·(1-β)⁻¹)` and its three properties
  set c : ℝ := max 2 (B * (1 - β)⁻¹) with hc_def
  have h1mβ : (0 : ℝ) < 1 - β := by linarith
  have hc0 : 0 ≤ c := le_trans (by norm_num) (le_max_left _ _)
  have hc2 : 2 ≤ c := le_max_left _ _
  have hcB : B ≤ c * (1 - β) := by
    have hBle : B * (1 - β)⁻¹ ≤ c := le_max_right _ _
    have h2 : B * (1 - β)⁻¹ * (1 - β) ≤ c * (1 - β) :=
      mul_le_mul_of_nonneg_right hBle h1mβ.le
    rwa [mul_assoc, inv_mul_cancel₀ h1mβ.ne', mul_one] at h2
  -- the supersolution property
  have hCsol := const_supersolution C b hC_col hb_le hβ0 hB0 hc0 hcB
  -- the base estimate at the constant `c`
  have hbase_c : IsEstimateELocal E1 E2 (fun _ => ENNReal.ofReal c) :=
    isEstimateELocal_mono E1 E2 (a := fun _ => (2 : ℝ≥0∞)) (fun _ => by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal hc2) hbase
  -- every iterate is a local estimate
  have hiter : ∀ n, IsEstimateELocal E1 E2 (iterV c C b n) := by
    intro n
    induction n with
    | zero => exact hbase_c
    | succ n ih =>
        exact isEstimateELocal_targetVecE_of_le E1 E2 κ₁ κ₂ hR hpair C hC_bound b hb_bound ih
          (iterV_antitone c C b hCsol n)
  intro f J hf M hM
  -- the total oscillation of a local function is finite
  have hO : (∑' i, osc i f) ≠ ⊤ := by
    rw [tsum_eq_sum (s := J) (fun i hi => osc_eq_zero_of_not_mem J f hf i hi)]
    exact ENNReal.sum_ne_top.mpr fun i _ => osc_ne_top i f M hM
  -- the squeeze at the level of the weighted oscillation sum
  have key : ∀ n, ENNReal.ofReal |E1 f - E2 f|
      ≤ (∑' i, dsumVec C b i * osc i f) + ENNReal.ofReal (c * β ^ n) * (∑' i, osc i f) := by
    intro n
    refine (hiter n f J hf M hM).trans ?_
    have hsq := iterV_squeeze c C b hC_col hβ0 hc0 n
    calc (∑' i, iterV c C b n i * osc i f)
        ≤ ∑' i, (dsumVec C b i + ENNReal.ofReal (c * β ^ n)) * osc i f :=
          ENNReal.tsum_le_tsum fun i => mul_le_mul_left (hsq i) _
      _ = (∑' i, dsumVec C b i * osc i f) + ENNReal.ofReal (c * β ^ n) * (∑' i, osc i f) := by
          rw [← ENNReal.tsum_mul_left (a := ENNReal.ofReal (c * β ^ n))
            (f := fun i => osc i f), ← ENNReal.tsum_add]
          exact tsum_congr fun i => by rw [add_mul]
  set T : ℝ≥0∞ := ∑' i, dsumVec C b i * osc i f with hT
  rcases eq_or_ne T ⊤ with hTtop | hTne
  · rw [hTtop]; exact le_top
  -- reduce to the real inequality `|E1 f − E2 f| ≤ T.toReal`
  rw [ENNReal.ofReal_le_iff_le_toReal hTne]
  set O : ℝ := (∑' i, osc i f).toReal with hO_def
  -- the `n`-th excess is `c·βⁿ·O`
  have hreal : ∀ n, |E1 f - E2 f| ≤ T.toReal + c * β ^ n * O := by
    intro n
    have hx : ENNReal.ofReal (c * β ^ n) * (∑' i, osc i f) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hO
    have hsum_ne : T + ENNReal.ofReal (c * β ^ n) * (∑' i, osc i f) ≠ ⊤ := by
      rw [ENNReal.add_ne_top]; exact ⟨hTne, hx⟩
    have hb := ENNReal.toReal_mono hsum_ne (key n)
    have e1 : (ENNReal.ofReal |E1 f - E2 f|).toReal = |E1 f - E2 f| :=
      ENNReal.toReal_ofReal (abs_nonneg _)
    have e2 : (T + ENNReal.ofReal (c * β ^ n) * (∑' i, osc i f)).toReal
        = T.toReal + c * β ^ n * O := by
      rw [ENNReal.toReal_add hTne hx, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (mul_nonneg hc0 (pow_nonneg hβ0 n)), ← hO_def]
    rw [e1, e2] at hb
    exact hb
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set K : ℝ := c * O + 1 with hK_def
  have hKpos : 0 < K := by positivity
  have hcO : c * O ≤ K := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (x := δ / K) (by positivity) hβ1
  have hO0 : 0 ≤ O := ENNReal.toReal_nonneg
  have hcn : c * β ^ n * O ≤ δ := by
    have h1 : c * β ^ n ≤ c * (δ / K) := mul_le_mul_of_nonneg_left hn.le hc0
    have h2 : c * (δ / K) * O = δ * (c * O / K) := by field_simp
    have h3 : c * O / K ≤ 1 := by rw [div_le_one hKpos]; exact hcO
    calc c * β ^ n * O ≤ c * (δ / K) * O := mul_le_mul_of_nonneg_right h1 hO0
      _ = δ * (c * O / K) := h2
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left h3 hδ.le
      _ = δ := mul_one δ
  calc |E1 f - E2 f| ≤ T.toReal + c * β ^ n * O := hreal n
    _ ≤ T.toReal + δ := add_le_add (le_refl _) hcn

/-! ## The estimate on Föllmer's class `C(E)`: uniform limits of local functions -/

/-- **`f` is a uniform limit of local functions** — Föllmer's own test class `C(E)` (functions
"depending on finitely many coordinates" and their uniform closure). For `S` finite, `Config ι S`
is compact, so on that space this class consists of the uniformly continuous functions; it is
strictly smaller than the bounded measurable functions. -/
def IsUniformLocal (f : Config ι S → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (J : Finset ι) (g : Config ι S → ℝ),
    IsLocalOn J g ∧ ∀ x, |f x - g x| ≤ ε

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- **The comparison estimate on `C(E)`.** If `bD` is a local estimate
(`isEstimateELocal_dsumVec`), the total resolvent mass `∑'_i (bD)_i` is finite, and `E1` is
sup-norm 1-Lipschitz (the kernel pair supplies the same for `E2`), then the estimate holds for
every bounded uniform limit of local functions:

`|E1 f − E2 f| ≤ ∑'_i (bD)_i · osc_i f`.

*Proof route.* Approximate `f` uniformly by a local `g` within `ε`; compare
`|E1 f − E2 f| ≤ |E1 f − E1 g| + |E1 g − E2 g| + |E2 g − E2 f|`, bound the middle term by the
local estimate at `g`, and transfer `osc_i g ≤ osc_i f + osc_i (g − f)` with
`osc_i (g − f) ≤ ofReal (2ε)` (`FoellmerOscWeighted.osc_sub_le_of_bound`). The excess is
`2ε·(1 + ∑'_i (bD)_i)`, which vanishes with `ε`. -/
theorem estimate_dsumVec_of_uniformLocal
    (E1 E2 : (Config ι S → ℝ) → ℝ)
    (C : ι → ι → ℝ) (b : ι → ℝ)
    (hest : IsEstimateELocal E1 E2 (dsumVec C b))
    (hlip₁ : ∀ (g h : Config ι S → ℝ) (M : ℝ), (∀ x, |g x - h x| ≤ M) → |E1 g - E1 h| ≤ M)
    (hlip₂ : ∀ (g h : Config ι S → ℝ) (M : ℝ), (∀ x, |g x - h x| ≤ M) → |E2 g - E2 h| ≤ M)
    (hS : (∑' i, dsumVec C b i) ≠ ⊤)
    (f : Config ι S → ℝ) (M : ℝ) (hM : IsBoundedBy M f) (hf : IsUniformLocal f) :
    ENNReal.ofReal |E1 f - E2 f| ≤ ∑' i, dsumVec C b i * osc i f := by
  classical
  set T : ℝ≥0∞ := ∑' i, dsumVec C b i * osc i f with hT
  set Ssum : ℝ≥0∞ := ∑' i, dsumVec C b i with hSsum
  set S' : ℝ := Ssum.toReal with hS'_def
  have hS'0 : 0 ≤ S' := ENNReal.toReal_nonneg
  rcases eq_or_ne T ⊤ with hTtop | hTne
  · rw [hTtop]; exact le_top
  -- arbitrary `ε > 0` gives an excess `2ε·(1 + ‖bD‖₁)`
  have hstep : ∀ ε : ℝ, 0 < ε →
      |E1 f - E2 f| ≤ T.toReal + (2 * ε + 2 * ε * S') := by
    intro ε hε
    obtain ⟨J, g, hgloc, hclose⟩ := hf ε hε
    have hgb : IsBoundedBy (M + ε) g := by
      intro x
      have h1 := abs_le.mp (hM x)
      have h2 := abs_le.mp (hclose x)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hgclose : ∀ x, |g x - f x| ≤ ε := fun x =>
      (abs_sub_comm (g x) (f x)).le.trans (hclose x)
    -- the three-term decomposition
    have hdecomp : E1 f - E2 f
        = (E1 f - E1 g) + (E1 g - E2 g) + (E2 g - E2 f) := by ring
    have h1 : |E1 f - E1 g| ≤ ε := by
      refine hlip₁ f g ε ?_
      intro x
      exact hclose x
    have h2 : |E2 g - E2 f| ≤ ε := hlip₂ g f ε hgclose
    have hmid : ENNReal.ofReal |E1 g - E2 g| ≤ ∑' i, dsumVec C b i * osc i g :=
      hest g J hgloc (M + ε) hgb
    -- transfer the oscillations
    have hosc : ∀ i, osc i g ≤ osc i f + ENNReal.ofReal (2 * ε) := by
      intro i
      refine (osc_le_add_osc_sub i g f).trans (add_le_add (le_refl _) ?_)
      exact osc_sub_le_of_bound i g f (by positivity) hgclose
    have hsum_le : (∑' i, dsumVec C b i * osc i g)
        ≤ T + ENNReal.ofReal (2 * ε) * Ssum := by
      calc (∑' i, dsumVec C b i * osc i g)
          ≤ ∑' i, dsumVec C b i * (osc i f + ENNReal.ofReal (2 * ε)) :=
            ENNReal.tsum_le_tsum fun i => mul_le_mul_right (hosc i) _
        _ = (∑' i, dsumVec C b i * osc i f)
              + (∑' i, dsumVec C b i) * ENNReal.ofReal (2 * ε) := by
            rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
            exact tsum_congr fun i => mul_add _ _ _
        _ = T + ENNReal.ofReal (2 * ε) * Ssum := by rw [hT, hSsum, mul_comm]
    have hone : T + ENNReal.ofReal (2 * ε) * Ssum ≠ ⊤ := by
      rw [ENNReal.add_ne_top]
      exact ⟨hTne, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS⟩
    have hfin : ENNReal.ofReal |E1 g - E2 g| ≤ T + ENNReal.ofReal (2 * ε) * Ssum :=
      hmid.trans hsum_le
    have hg_le : |E1 g - E2 g| ≤ T.toReal + 2 * ε * S' := by
      have hb := ENNReal.toReal_mono hone hfin
      have e1 : (ENNReal.ofReal |E1 g - E2 g|).toReal = |E1 g - E2 g| :=
        ENNReal.toReal_ofReal (abs_nonneg _)
      have e2 : (T + ENNReal.ofReal (2 * ε) * Ssum).toReal = T.toReal + 2 * ε * S' := by
        rw [ENNReal.toReal_add hTne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← hS'_def]
      rw [e1, e2] at hb
      exact hb
    calc |E1 f - E2 f| = |(E1 f - E1 g) + (E1 g - E2 g) + (E2 g - E2 f)| := by rw [hdecomp]
      _ ≤ |E1 f - E1 g| + |E1 g - E2 g| + |E2 g - E2 f| := by
          refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
      _ ≤ ε + (T.toReal + 2 * ε * S') + ε := by linarith [h1, h2, hg_le]
      _ = T.toReal + (2 * ε + 2 * ε * S') := by ring
  -- take `ε → 0`
  refine ENNReal.ofReal_le_iff_le_toReal hTne |>.mpr ?_
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hden : (0 : ℝ) < 2 * (1 + S') + 1 := by positivity
  have hexcess : 2 * (δ / (2 * (1 + S') + 1)) + 2 * (δ / (2 * (1 + S') + 1)) * S' ≤ δ := by
    have hEq : 2 * (δ / (2 * (1 + S') + 1)) + 2 * (δ / (2 * (1 + S') + 1)) * S'
        = δ * (2 * (1 + S') / (2 * (1 + S') + 1)) := by
      field_simp
    rw [hEq]
    refine mul_le_of_le_one_right hδ.le ?_
    rw [div_le_one hden]
    linarith
  exact (hstep _ (by positivity)).trans (add_le_add (le_refl _) hexcess)

/-! ## Discharging the analytic hypotheses

The local base estimate `IsEstimateELocal E1 E2 (fun _ => 2)` is not derivable from the abstract
`FoellmerKernelPair` (see `Coupling/FoellmerBaseObstruction.lean` for what fails), but it *is*
derivable from the natural regularity of an expectation functional —
`FoellmerCountable.isEstimateELocal_two`. The corollaries below compose the two, so the comparison
estimate needs no hand-supplied base vector. -/

/-- **The local comparison estimate with the base case discharged**: sup-norm 1-Lipschitz
expectations that fix constants give `IsEstimateELocal E1 E2 (fun _ => 2)`, hence the estimate
with the resolvent vector. -/
theorem isEstimateELocal_dsumVec_of_two [Nonempty ι]
    (E1 E2 : (Config ι S → ℝ) → ℝ) (κ₁ κ₂ : ι → Config ι S → S → ℝ)
    {R : ι → Finset ι} (hR : FiniteRange κ₁ R)
    (hpair : FoellmerKernelPair E1 E2 κ₁ κ₂)
    (C : ι → ι → ℝ)
    (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ₁ k x t - κ₁ k y t| ≤ C i k)
    (b : ι → ℝ) (hb_bound : ∀ k x, (1 / 2) * ∑ t : S, |κ₁ k x t - κ₂ k x t| ≤ b k)
    (hlip₁ : ∀ (g h : Config ι S → ℝ) (M : ℝ), (∀ x, |g x - h x| ≤ M) → |E1 g - E1 h| ≤ M)
    (hconst₁ : ∀ c : ℝ, E1 (fun _ => c) = c) (hconst₂ : ∀ c : ℝ, E2 (fun _ => c) = c)
    {β B : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hC_col : ∀ k, (∑' i, ENNReal.ofReal (C i k)) ≤ ENNReal.ofReal β)
    (hb_le : ∀ i, b i ≤ B) (hB0 : 0 ≤ B) :
    IsEstimateELocal E1 E2 (dsumVec C b) :=
  isEstimateELocal_dsumVec E1 E2 κ₁ κ₂ hR hpair C hC_bound b hb_bound
    (isEstimateELocal_two E1 E2 hlip₁ hpair.lip₂ hconst₁ hconst₂) hβ0 hβ1 hC_col hb_le hB0

/-- **The countable comparison estimate on Föllmer's class `C(E)`, all analytic hypotheses
discharged.** For a finite-range first kernel, Dobrushin column summability with `β < 1`, a
bounded cross-kernel discrepancy `b ≤ B`, a finite total resolvent mass, and sup-norm
1-Lipschitz expectations fixing constants, every bounded uniform limit of local functions
satisfies

`|E1 f − E2 f| ≤ ∑'_i (bD)_i · osc_i f`,  `(bD)_i = ∑'_j b_j · Dsum (ofReal ∘ C) j i`.

*Note on `hS`.* The total resolvent mass `∑'_i (bD)_i` is **not** implied by Dobrushin's column
summability alone: `∑'_i (bD)_i = ∑'_j b_j · (∑'_i Dsum γ j i)` is a **row** sum of the resolvent,
while `Dsum_col_sum_le` bounds its **columns**. In the symmetric / translation-invariant case
(`C i k = C k i`, or `d_comm` on a lattice) the two agree, so `hS` then follows from
`∑'_i b_i ≠ ⊤`; in the abstract non-symmetric setting it is a genuine extra hypothesis. -/
theorem estimate_dsumVec_of_uniformLocal_of_two [Nonempty ι]
    (E1 E2 : (Config ι S → ℝ) → ℝ) (κ₁ κ₂ : ι → Config ι S → S → ℝ)
    {R : ι → Finset ι} (hR : FiniteRange κ₁ R)
    (hpair : FoellmerKernelPair E1 E2 κ₁ κ₂)
    (C : ι → ι → ℝ)
    (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ₁ k x t - κ₁ k y t| ≤ C i k)
    (b : ι → ℝ) (hb_bound : ∀ k x, (1 / 2) * ∑ t : S, |κ₁ k x t - κ₂ k x t| ≤ b k)
    (hlip₁ : ∀ (g h : Config ι S → ℝ) (M : ℝ), (∀ x, |g x - h x| ≤ M) → |E1 g - E1 h| ≤ M)
    (hconst₁ : ∀ c : ℝ, E1 (fun _ => c) = c) (hconst₂ : ∀ c : ℝ, E2 (fun _ => c) = c)
    {β B : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hC_col : ∀ k, (∑' i, ENNReal.ofReal (C i k)) ≤ ENNReal.ofReal β)
    (hb_le : ∀ i, b i ≤ B) (hB0 : 0 ≤ B)
    (hS : (∑' i, dsumVec C b i) ≠ ⊤)
    (f : Config ι S → ℝ) (M : ℝ) (hM : IsBoundedBy M f) (hf : IsUniformLocal f) :
    ENNReal.ofReal |E1 f - E2 f| ≤ ∑' i, dsumVec C b i * osc i f :=
  estimate_dsumVec_of_uniformLocal E1 E2 C b
    (isEstimateELocal_dsumVec_of_two E1 E2 κ₁ κ₂ hR hpair C hC_bound b hb_bound hlip₁ hconst₁
      hconst₂ hβ0 hβ1 hC_col hb_le hB0)
    hlip₁ hpair.lip₂ hS f M hM hf

/-! ## The weighted (tilted) start: the general bounded-`f` estimate modulo a weighted base

The constant start `c` of `isEstimateELocal_dsumVec` has infinite total mass `∑'_i c = ⊤` on an
infinite index set, so it cannot control the *tail* of the weighted oscillation sum — which is
exactly the requirement the general bounded-`f` case needs (see the module docstring and
`docs/obligation3_dependent_case_2026-10-30.md`, § 2026-11-03). This section isolates that input.

**The hypothesis set**, all on a single vector `w : ι → ℝ≥0∞`:

* `hbase : IsEstimateE E1 E2 w` — a **weighted base estimate**, strictly stronger than Föllmer's
  `a ≡ 1` whenever `w` is summable and not eventually `≥ 1`;
* `heig : ∑'_j w_j · C j k ≤ β · w_k` — the Künsch-tilted (weighted) Dobrushin eigenvalue bound;
* `hbw : b_k ≤ (1-β)·w_k` — the *weighted* discrepancy bound;
* `hsum : ∑'_i w_i ≠ ⊤` — summability of the tilt.

Under these, the unclipped iteration from `w` is decreasing, its excess is `βⁿ·w` — now decaying
*in the site* — and the estimate holds for **every** bounded `f` (`IsEstimateE`, not merely
`IsEstimateELocal`). Producing `w` (e.g. `w k = ofReal (exp (-(λ) * d k k₀))` on a lattice, where
`heig` is Künsch's tilted condition and `hsum` is finite shell growth) and producing the weighted
base estimate are the remaining analytic inputs. -/

section Weighted

/-- **The unclipped Föllmer iteration from an arbitrary start `w`.** -/
def iterFrom (w : ι → ℝ≥0∞) (C : ι → ι → ℝ) (b : ι → ℝ) : ℕ → ι → ℝ≥0∞
  | 0 => w
  | (n + 1) => targetVecE C b (iterFrom w C b n)

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- **`osc` of a bounded function is bounded by `ofReal (2M)`.** -/
theorem osc_le_of_bound (f : Config ι S → ℝ) {M : ℝ} (hM : IsBoundedBy M f) (i : ι) :
    osc i f ≤ ENNReal.ofReal (2 * M) := by
  refine iSup_le fun q => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := abs_le.mp (hM (Function.update q.2.2 i q.1))
  have h2 := abs_le.mp (hM (Function.update q.2.2 i q.2.1))
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

omit [DecidableEq ι] in
/-- **Iteration from `w` is nonincreasing** when `w` is a supersolution. -/
theorem iterFrom_antitone {w : ι → ℝ≥0∞} {C : ι → ι → ℝ} {b : ι → ℝ}
    (hsup : ∀ i, targetVecE C b w i ≤ w i) :
    ∀ n i, iterFrom w C b (n + 1) i ≤ iterFrom w C b n i := by
  intro n
  induction n with
  | zero => intro i; exact hsup i
  | succ n ih => intro i; exact targetVecE_mono C b ih i

omit [DecidableEq ι] in
/-- **Every iterate from `w` is below `w`.** -/
theorem iterFrom_le_start {w : ι → ℝ≥0∞} {C : ι → ι → ℝ} {b : ι → ℝ}
    (hsup : ∀ i, targetVecE C b w i ≤ w i) :
    ∀ n i, iterFrom w C b n i ≤ w i := by
  intro n
  induction n with
  | zero => intro i; exact le_rfl
  | succ n ih => intro i; exact (iterFrom_antitone hsup n i).trans (ih i)

omit [DecidableEq ι] in
/-- **`bD` is below any supersolution.** `bD` is the monotone supremum of the iteration from `0`
(`iSup_iterTargetVecE`), and a supersolution dominates every iterate from `0`. -/
theorem dsumVec_le_of_supersolution {w : ι → ℝ≥0∞} {C : ι → ι → ℝ} {b : ι → ℝ}
    (hsup : ∀ i, targetVecE C b w i ≤ w i) :
    ∀ i, dsumVec C b i ≤ w i := by
  set a : ℕ → ι → ℝ≥0∞ := fun n => iterFrom (fun _ => (0 : ℝ≥0∞)) C b n with ha_def
  have hiter_le : ∀ n i, a n i ≤ w i := by
    intro n
    induction n with
    | zero => intro i; exact zero_le
    | succ n ih => intro i; exact (targetVecE_mono C b ih i).trans (hsup i)
  have ha0 : a 0 = 0 := by rw [ha_def]; rfl
  have hastep : ∀ n, a (n + 1) = targetVecE C b (a n) := by
    intro n; rw [ha_def]; rfl
  have hconv : (⨆ n, a n) = dsumVec C b := iSup_iterTargetVecE C b a ha0 hastep
  intro i
  have hpt : dsumVec C b i = ⨆ n, a n i := by rw [← hconv, iSup_apply]
  rw [hpt]
  exact iSup_le fun n => hiter_le n i

omit [DecidableEq ι] in
/-- **`bD` is below every iterate from a supersolution.** -/
theorem dsumVec_le_iterFrom {w : ι → ℝ≥0∞} {C : ι → ι → ℝ} {b : ι → ℝ}
    (hsup : ∀ i, targetVecE C b w i ≤ w i) :
    ∀ n i, dsumVec C b i ≤ iterFrom w C b n i := by
  have hbD_le_w : ∀ i, dsumVec C b i ≤ w i := dsumVec_le_of_supersolution hsup
  intro n
  induction n with
  | zero => intro i; exact hbD_le_w i
  | succ n ih =>
      intro i
      calc dsumVec C b i = targetVecE C b (dsumVec C b) i :=
            (congrFun (targetVecE_dsumVec C b) i).symm
        _ ≤ targetVecE C b (iterFrom w C b n) i := targetVecE_mono C b ih i
        _ = iterFrom w C b (n + 1) i := rfl

omit [DecidableEq ι] in
/-- **The tilted squeeze**: `iterFrom w n ≤ bD + βⁿ·w`, the excess now decaying *in the site*. -/
theorem iterFrom_squeeze {w : ι → ℝ≥0∞} {C : ι → ι → ℝ} {b : ι → ℝ} {β : ℝ}
    (heig : ∀ k, (∑' j, w j * ENNReal.ofReal (C j k)) ≤ ENNReal.ofReal β * w k)
    (hβ0 : 0 ≤ β) :
    ∀ n i, iterFrom w C b n i ≤ dsumVec C b i + ENNReal.ofReal (β ^ n) * w i := by
  intro n
  induction n with
  | zero =>
      intro i
      have h1 : ENNReal.ofReal (β ^ 0) = 1 := by rw [pow_zero, ENNReal.ofReal_one]
      show w i ≤ dsumVec C b i + ENNReal.ofReal (β ^ 0) * w i
      rw [h1, one_mul]
      exact le_add_left (le_refl (w i))
  | succ n ih =>
      intro i
      have hstep : iterFrom w C b (n + 1) i
          = (∑' j, iterFrom w C b n j * ENNReal.ofReal (C j i)) + ENNReal.ofReal (b i) := rfl
      rw [hstep]
      have hmono : (∑' j, iterFrom w C b n j * ENNReal.ofReal (C j i))
          ≤ ∑' j, (dsumVec C b j + ENNReal.ofReal (β ^ n) * w j) * ENNReal.ofReal (C j i) :=
        ENNReal.tsum_le_tsum fun j => mul_le_mul_left (ih j) _
      have hsplit :
          (∑' j, (dsumVec C b j + ENNReal.ofReal (β ^ n) * w j) * ENNReal.ofReal (C j i))
            = (∑' j, dsumVec C b j * ENNReal.ofReal (C j i))
              + ENNReal.ofReal (β ^ n) * (∑' j, w j * ENNReal.ofReal (C j i)) := by
        rw [← ENNReal.tsum_mul_left (a := ENNReal.ofReal (β ^ n))
          (f := fun j => w j * ENNReal.ofReal (C j i)), ← ENNReal.tsum_add]
        exact tsum_congr fun j => by rw [add_mul, mul_assoc]
      have hfix : (∑' j, dsumVec C b j * ENNReal.ofReal (C j i)) + ENNReal.ofReal (b i)
          = dsumVec C b i := by
        have h := congrFun (targetVecE_dsumVec C b) i
        unfold targetVecE at h
        exact h
      calc (∑' j, iterFrom w C b n j * ENNReal.ofReal (C j i)) + ENNReal.ofReal (b i)
          ≤ ((∑' j, dsumVec C b j * ENNReal.ofReal (C j i))
              + ENNReal.ofReal (β ^ n) * (∑' j, w j * ENNReal.ofReal (C j i)))
            + ENNReal.ofReal (b i) := by
            rw [hsplit] at hmono
            exact add_le_add hmono (le_refl _)
        _ = ((∑' j, dsumVec C b j * ENNReal.ofReal (C j i)) + ENNReal.ofReal (b i))
              + ENNReal.ofReal (β ^ n) * (∑' j, w j * ENNReal.ofReal (C j i)) := by
            rw [add_right_comm]
        _ ≤ dsumVec C b i + ENNReal.ofReal (β ^ n) * (ENNReal.ofReal β * w i) := by
            rw [hfix]
            exact add_le_add (le_refl _) (mul_le_mul_right (heig i) _)
        _ = dsumVec C b i + ENNReal.ofReal (β ^ (n + 1)) * w i := by
            have hp : ENNReal.ofReal (β ^ (n + 1))
                = ENNReal.ofReal (β ^ n) * ENNReal.ofReal β := by
              rw [← ENNReal.ofReal_mul (pow_nonneg hβ0 n), ← pow_succ]
            rw [hp, mul_assoc]

omit [DecidableEq ι] in
/-- **The tilted supersolution**: the tilted eigenvalue bound plus the weighted discrepancy bound
make `w` a supersolution of the unclipped update. -/
theorem targetVecE_le_of_tilted {w : ι → ℝ≥0∞} {C : ι → ι → ℝ} {b : ι → ℝ} {β : ℝ}
    (heig : ∀ k, (∑' j, w j * ENNReal.ofReal (C j k)) ≤ ENNReal.ofReal β * w k)
    (hbw : ∀ k, ENNReal.ofReal (b k) ≤ ((1 : ℝ≥0∞) - ENNReal.ofReal β) * w k)
    (hβ1 : ENNReal.ofReal β ≤ 1) :
    ∀ k, targetVecE C b w k ≤ w k := by
  intro k
  show (∑' j, w j * ENNReal.ofReal (C j k)) + ENNReal.ofReal (b k) ≤ w k
  calc (∑' j, w j * ENNReal.ofReal (C j k)) + ENNReal.ofReal (b k)
      ≤ ENNReal.ofReal β * w k + ((1 : ℝ≥0∞) - ENNReal.ofReal β) * w k :=
        add_le_add (heig k) (hbw k)
    _ = (ENNReal.ofReal β + ((1 : ℝ≥0∞) - ENNReal.ofReal β)) * w k := by rw [← add_mul]
    _ = 1 * w k := by rw [add_comm, tsub_add_cancel_of_le hβ1]
    _ = w k := one_mul _

omit [Fintype S] [DecidableEq S] [Nonempty S] in
/-- **The weighted oscillation mass is finite for a summable tilt**:
`∑'_i w_i · osc_i f ≤ ofReal (2M) · ∑'_i w_i`. -/
theorem tsum_w_mul_osc_ne_top {w : ι → ℝ≥0∞} (hsum : (∑' i, w i) ≠ ⊤)
    (f : Config ι S → ℝ) {M : ℝ} (hM : IsBoundedBy M f) :
    (∑' i, w i * osc i f) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := (∑' i, w i) * ENNReal.ofReal (2 * M))
    (ENNReal.mul_ne_top hsum ENNReal.ofReal_ne_top) ?_
  calc (∑' i, w i * osc i f) ≤ ∑' i, w i * ENNReal.ofReal (2 * M) :=
        ENNReal.tsum_le_tsum fun i => mul_le_mul_right (osc_le_of_bound f hM i) _
    _ = (∑' i, w i) * ENNReal.ofReal (2 * M) := ENNReal.tsum_mul_right

set_option maxHeartbeats 0 in
/-- **The unclipped update preserves a *full* estimate, given tail control at that test function.**
This is the exact place where the general bounded-`f` case needs the weighted oscillation tail to
vanish; a summable tilt supplies it in `isEstimateE_dsumVec_of_tilted`. -/
theorem estimate_targetVecE_of_le
    (E1 E2 : (Config ι S → ℝ) → ℝ) (κ₁ κ₂ : ι → Config ι S → S → ℝ)
    (hpair : FoellmerKernelPair E1 E2 κ₁ κ₂)
    (C : ι → ι → ℝ)
    (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ₁ k x t - κ₁ k y t| ≤ C i k)
    (b : ι → ℝ) (hb_bound : ∀ k x, (1 / 2) * ∑ t : S, |κ₁ k x t - κ₂ k x t| ≤ b k)
    {a : ι → ℝ≥0∞} (ha : IsEstimateE E1 E2 a) (hle : ∀ i, targetVecE C b a i ≤ a i)
    (f : Config ι S → ℝ) (M : ℝ) (hM : IsBoundedBy M f)
    (hfin : (∑' i, a i * osc i f) ≠ ⊤) :
    ENNReal.ofReal |E1 f - E2 f| ≤ ∑' i, targetVecE C b a i * osc i f := by
  set L : ℝ≥0∞ := ENNReal.ofReal |E1 f - E2 f| with hL
  set T : ℝ≥0∞ := ∑' i, targetVecE C b a i * osc i f with hT
  have hstep : ∀ s : Finset ι, L ≤ ∑ i ∈ s, targetVecE C b a i * osc i f
      + ∑' (i : {i // i ∉ s}), a (i : ι) * osc (i : ι) f := by
    intro s
    have h1 := isEstimateE_updateOn E1 E2 κ₁ κ₂ hpair C hC_bound b hb_bound a ha s f M hM
    have hsplit : (∑' i : ι, updateOnE s a (targetVecE C b a) i * osc i f)
        = ∑ i ∈ s, targetVecE C b a i * osc i f
          + ∑' (i : {i // i ∉ s}), a (i : ι) * osc (i : ι) f := by
      rw [← ENNReal.sum_add_tsum_compl s
        (fun i => updateOnE s a (targetVecE C b a) i * osc i f)]
      congr 1
      · exact Finset.sum_congr rfl fun i hi => by
          rw [updateOnE_mem s a (targetVecE C b a) i hi, min_eq_right (hle i)]
      · refine tsum_congr fun i => ?_
        have hi : (i : ι) ∉ s := i.2
        rw [show updateOnE s a (targetVecE C b a) (i : ι) = a (i : ι) from by
          unfold updateOnE; rw [ite_eq_right hi]]
    rw [hsplit] at h1
    exact h1
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have htail : Filter.Tendsto
      (fun s : Finset ι => ∑' (i : {i // i ∉ s}), a (i : ι) * osc (i : ι) f)
      Filter.atTop (nhds 0) := ENNReal.tendsto_tsum_compl_atTop_zero hfin
  have hmem : ∀ᶠ s : Finset ι in Filter.atTop,
      (∑' (i : {i // i ∉ s}), a (i : ι) * osc (i : ι) f) ≤ (ε : ℝ≥0∞) := by
    have h := (ENNReal.tendsto_nhds (a := 0) (by simp)).1 htail (ε : ℝ≥0∞)
      (by exact_mod_cast hε)
    refine h.mono fun s hs => ?_
    simpa using hs.2
  obtain ⟨s, hs⟩ := hmem.exists
  exact (hstep s).trans (add_le_add (ENNReal.sum_le_tsum s) hs)

/-- **The countable comparison estimate for *all* bounded `f`, conditional on a weighted base.**
Under a weighted base estimate `IsEstimateE E1 E2 w`, the tilted Dobrushin eigenvalue bound
`∑'_j w_j · C j k ≤ β · w_k`, the weighted discrepancy bound `b_k ≤ (1-β)·w_k`, and summability
`∑'_i w_i ≠ ⊤`, the resolvent vector `bD` is a **full** estimate:

`|E1 f − E2 f| ≤ ∑'_i (bD)_i · osc_i f` for every bounded `f`.

*Proof route.* `w` is a supersolution (`targetVecE_le_of_tilted`), so the iteration from `w` is
nonincreasing and squeezed by `bD + βⁿ·w` (`iterFrom_squeeze`). Since `∑'_i w_i ≠ ⊤`, the
weighted oscillation mass `∑'_i w_i·osc_i f ≤ ofReal(2M)·∑'_i w_i` is finite at every bounded
`f`, which is exactly the tail-control hypothesis of `estimate_targetVecE_of_le`; hence the full
estimate propagates through the iteration. For test functions whose `bD`-weighted oscillation mass
is already `⊤` the bound is trivial because `bD ≤ iterFrom w n`. Passing `n → ∞` in `bD + βⁿ·w`
gives `bD`. -/
theorem isEstimateE_dsumVec_of_tilted
    (E1 E2 : (Config ι S → ℝ) → ℝ) (κ₁ κ₂ : ι → Config ι S → S → ℝ)
    (hpair : FoellmerKernelPair E1 E2 κ₁ κ₂)
    (C : ι → ι → ℝ)
    (hC_bound : ∀ i k x y, (∀ j, j ≠ i → x j = y j) →
      ∑ t : S, |κ₁ k x t - κ₁ k y t| ≤ C i k)
    (b : ι → ℝ) (hb_bound : ∀ k x, (1 / 2) * ∑ t : S, |κ₁ k x t - κ₂ k x t| ≤ b k)
    (w : ι → ℝ≥0∞) (hbase : IsEstimateE E1 E2 w)
    {β : ℝ} (heig : ∀ k, (∑' j, w j * ENNReal.ofReal (C j k)) ≤ ENNReal.ofReal β * w k)
    (hbw : ∀ k, ENNReal.ofReal (b k) ≤ ((1 : ℝ≥0∞) - ENNReal.ofReal β) * w k)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hsum : (∑' i, w i) ≠ ⊤) :
    IsEstimateE E1 E2 (dsumVec C b) := by
  have hβle : ENNReal.ofReal β ≤ 1 := le_of_lt (ENNReal.ofReal_lt_one.mpr hβ1)
  have hsup := targetVecE_le_of_tilted heig hbw hβle
  have hbD_le_iter := dsumVec_le_iterFrom (C := C) (b := b) hsup
  -- every iterate is a full estimate
  have hiter : ∀ n, IsEstimateE E1 E2 (iterFrom w C b n) := by
    intro n
    induction n with
    | zero => exact hbase
    | succ n ih =>
        intro f M hM
        rcases eq_or_ne (∑' i, dsumVec C b i * osc i f) ⊤ with hT | hT
        · -- the target mass is infinite, hence so is the iterate's
          have htop : (∑' i, iterFrom w C b (n + 1) i * osc i f) = ⊤ := by
            refine top_le_iff.mp ?_
            calc ⊤ = ∑' i, dsumVec C b i * osc i f := hT.symm
              _ ≤ ∑' i, iterFrom w C b (n + 1) i * osc i f :=
                  ENNReal.tsum_le_tsum fun i => mul_le_mul_left (hbD_le_iter (n + 1) i) _
          rw [htop]
          exact le_top
        · -- finite: tail control at the source, then propagate
          have hwfin : (∑' i, w i * osc i f) ≠ ⊤ := tsum_w_mul_osc_ne_top hsum f hM
          have hsq := iterFrom_squeeze (w := w) (C := C) (b := b) heig hβ0 n
          have hbound : (∑' i, iterFrom w C b n i * osc i f)
              ≤ (∑' i, dsumVec C b i * osc i f)
                + ENNReal.ofReal (β ^ n) * (∑' i, w i * osc i f) := by
            calc (∑' i, iterFrom w C b n i * osc i f)
                ≤ ∑' i, (dsumVec C b i + ENNReal.ofReal (β ^ n) * w i) * osc i f :=
                  ENNReal.tsum_le_tsum fun i => mul_le_mul_left (hsq i) _
              _ = (∑' i, dsumVec C b i * osc i f)
                    + ENNReal.ofReal (β ^ n) * (∑' i, w i * osc i f) := by
                  rw [← ENNReal.tsum_mul_left (a := ENNReal.ofReal (β ^ n))
                    (f := fun i => w i * osc i f), ← ENNReal.tsum_add]
                  exact tsum_congr fun i => by rw [add_mul, mul_assoc]
          have hsrc : (∑' i, iterFrom w C b n i * osc i f) ≠ ⊤ :=
            ne_top_of_le_ne_top
              (ENNReal.add_ne_top.mpr
                ⟨hT, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwfin⟩) hbound
          exact estimate_targetVecE_of_le E1 E2 κ₁ κ₂ hpair C hC_bound b hb_bound ih
            (iterFrom_antitone hsup n) f M hM hsrc
  -- pass to the limit in the squeeze
  intro f M hM
  rcases eq_or_ne (∑' i, dsumVec C b i * osc i f) ⊤ with hT | hT
  · rw [hT]; exact le_top
  have hwfin : (∑' i, w i * osc i f) ≠ ⊤ := tsum_w_mul_osc_ne_top hsum f hM
  set T' : ℝ := (∑' i, dsumVec C b i * osc i f).toReal with hT'_def
  set O : ℝ≥0∞ := ∑' i, w i * osc i f with hO_def
  set O' : ℝ := O.toReal with hO'_def
  have hO'0 : 0 ≤ O' := ENNReal.toReal_nonneg
  have key : ∀ n, ENNReal.ofReal |E1 f - E2 f|
      ≤ (∑' i, dsumVec C b i * osc i f) + ENNReal.ofReal (β ^ n) * O := by
    intro n
    refine (hiter n f M hM).trans ?_
    have hsq := iterFrom_squeeze (w := w) (C := C) (b := b) heig hβ0 n
    calc (∑' i, iterFrom w C b n i * osc i f)
        ≤ ∑' i, (dsumVec C b i + ENNReal.ofReal (β ^ n) * w i) * osc i f :=
          ENNReal.tsum_le_tsum fun i => mul_le_mul_left (hsq i) _
      _ = (∑' i, dsumVec C b i * osc i f) + ENNReal.ofReal (β ^ n) * O := by
          rw [← ENNReal.tsum_mul_left (a := ENNReal.ofReal (β ^ n))
            (f := fun i => w i * osc i f), ← ENNReal.tsum_add]
          exact tsum_congr fun i => by rw [add_mul, mul_assoc]
  rw [ENNReal.ofReal_le_iff_le_toReal hT]
  have hreal : ∀ n, |E1 f - E2 f| ≤ T' + β ^ n * O' := by
    intro n
    have hx : ENNReal.ofReal (β ^ n) * O ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwfin
    have hsumne : (∑' i, dsumVec C b i * osc i f) + ENNReal.ofReal (β ^ n) * O ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hT, hx⟩
    have hb := ENNReal.toReal_mono hsumne (key n)
    have e1 : (ENNReal.ofReal |E1 f - E2 f|).toReal = |E1 f - E2 f| :=
      ENNReal.toReal_ofReal (abs_nonneg _)
    have e2 : ((∑' i, dsumVec C b i * osc i f) + ENNReal.ofReal (β ^ n) * O).toReal
        = T' + β ^ n * O' := by
      rw [ENNReal.toReal_add hT hx, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg hβ0 n), ← hT'_def, ← hO'_def]
    rw [e1, e2] at hb
    exact hb
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set K : ℝ := O' + 1 with hK_def
  have hKpos : 0 < K := by positivity
  have hO'K : O' ≤ K := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (x := δ / K) (by positivity) hβ1
  have hexp : β ^ n * O' ≤ δ := by
    have h1 : β ^ n * O' ≤ (δ / K) * O' := mul_le_mul_of_nonneg_right hn.le hO'0
    have h2 : (δ / K) * O' = δ * (O' / K) := by field_simp
    have h3 : O' / K ≤ 1 := by rw [div_le_one hKpos]; exact hO'K
    calc β ^ n * O' ≤ (δ / K) * O' := h1
      _ = δ * (O' / K) := h2
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left h3 hδ.le
      _ = δ := mul_one δ
  calc |E1 f - E2 f| ≤ T' + β ^ n * O' := hreal n
    _ ≤ T' + δ := add_le_add (le_refl _) hexp

end Weighted

end

end SteinGate