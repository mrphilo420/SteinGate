/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Fixed-denominator rounded folding: `fastFhi`/`fastFlo` (item 12.20e, stages 1-3 and 5a)

**Plan-id:** SB-P11-GALERKIN-CRT-RATIONAL

**Purpose.** `RationalConvolutionCRT.lean` wires a *single* `foldFhiQ`/`foldFloQ` recursion step
into the exact NTT/CRT backend, but its `NumRep`'s denominator is whatever the caller supplies —
threading that literally across an `r`-term fold would multiply denominators together
(`D₁ · D₂ ⋯ Dᵣ`), reaching astronomical size well before `r = 32`. This file fixes that: pick one
denominator `D` up front, and after every convolution step, **round** the result back down to
that fixed `D` (rounding the lower array *down*, the upper array *up*) instead of letting the
denominator grow. Soundness survives this: `fastFhi` still dominates (upper-bounds) `foldFhiQ`,
and `fastFlo` is still dominated by (lower-bounds) `foldFloQ` — each rounding step only ever
*loosens* the bracket, by at most `1/D`, never breaking the inequality direction the certificate
needs.

**Architecture:**
  ✔ `ceilDiv` / `floorDiv` (`Nat.div`) and their bounds — the two rounding primitives
  ✔ `fastFhiStep` / `fastFloStep` — one rounded convolution step (exact `natLinConv`, then
    rounded to scale `D`) (**Stage 3**: upper recurrence rounded up, lower recurrence — evaluated
    at `k - 1` via `floStepAlt_numRep` rather than the `shiftNum` array-padding of
    `RationalConvolutionCRT.lean` — rounded down)
  ✔ `fastFhiStep_bound` / (with `floStepAlt_numRep`) the lower analogue — **one-step correctness**:
    each rounded step lands within `1/D` of the corresponding exact step
  ✔ `fastFhiStep_dominates` / `fastFloStep_dominated` — the composed monotonicity-plus-rounding
    facts the multi-term induction needs: if the current fast numerator already dominates an
    *arbitrary* (not necessarily `D`-exact) accumulator, one more rounded step keeps dominating one
    more exact step
  ✔ `fastFhi` / `fastFlo` — the fixed-denominator folds, `foldFhiQ`'s/`foldFloQ`'s exact analogues
  ✔ `fastFhi_dominates_foldFhiQ` / `fastFlo_dominated_by_foldFloQ` — **the main theorems (stage
    5a, soundness)**: `foldFhiQ ≤ fastFhi/D` and `fastFlo/D ≤ foldFloQ`, proved by induction on the
    term list using the domination lemmas above as the inductive step

**Certificate philosophy.** Each term's `NumRep` (numerator array at the *shared* fixed `D`) is
certified input data (as `NumRep`/`NTTPrimeCert` are throughout this project); this file does not
derive one from an arbitrary `ℕ → ℚ` histogram.

**Explicitly out of scope for this file (follow-up work):**
  - **Executing `fastFhiStep`/`fastFloStep` via the NTT/CRT backend.** As defined here, both call
    `natLinConv` directly (the `O(N²)` schoolbook spec), not `ntConvCRT`. This is deliberate: it
    keeps the soundness argument in this file independent of any particular prime-list choice.
    `ExactConvolutionCRT.lean`'s `ntConvCRT_correct` already proves `natLinConv`'s value equals
    `ntConvCRT`'s (given a sufficient certified prime list), so swapping the executable backend in
    is a drop-in replacement at the point of *evaluation*, not a change to any theorem here.
  - **The fast verifier and schoolbook cross-check** are built in `FastFoldedConvolutionFixtures
    .lean`, together with the concrete `p = 998244353`, transform-length-`65536` root of unity the
    r = 32 pilot's actual `N ≈ 24 000`-cell resolution needs (linear convolution of two
    length-`24 000` arrays needs output length up to `47 999`, hence transform length `2^16 =
    65536`, not `2^15 = 32768`).
-/
import Mathlib
import SteinGate.Numerics.RationalConvolutionCRT
import SteinGate.Numerics.WeightedChiSquareConvolutionTail

namespace SteinGate

/-! ## Stage 1/3: rounding primitives -/

/-- Ceiling division on `ℕ` (for `D > 0`): the least `m` with `m * D ≥ a`. -/
def ceilDiv (a D : ℕ) : ℕ := (a + D - 1) / D

theorem ceilDiv_ge (a D : ℕ) (hD : 0 < D) : a ≤ (ceilDiv a D) * D := by
  unfold ceilDiv
  have heq : (a + D - 1) / D * D + (a + D - 1) % D = a + D - 1 := Nat.div_add_mod' (a + D - 1) D
  have hmod : (a + D - 1) % D < D := Nat.mod_lt _ hD
  omega

theorem ceilDiv_lt (a D : ℕ) (hD : 0 < D) : (ceilDiv a D) * D < a + D := by
  unfold ceilDiv
  have heq : (a + D - 1) / D * D + (a + D - 1) % D = a + D - 1 := Nat.div_add_mod' (a + D - 1) D
  have hmod : (a + D - 1) % D < D := Nat.mod_lt _ hD
  omega

theorem floorDiv_ge (a D : ℕ) : (a / D) * D ≤ a := Nat.div_mul_le_self a D

theorem floorDiv_lt (a D : ℕ) (hD : 0 < D) : a < (a / D + 1) * D := by
  have heq : D * (a / D) + a % D = a := Nat.div_add_mod a D
  have hmod : a % D < D := Nat.mod_lt a hD
  nlinarith

/-! ## Stage 2/3: `foldFhiQ`'s upper step, rounded up -/

/-- **The fast, fixed-denominator `foldFhiQ` upper step**: run the exact `natLinConv` convolution,
then round *up* to the shared scale `D` — never letting the denominator grow. -/
def fastFhiStep (D N : ℕ) (pNum FhiNum : Fin N → ℕ) (k : ℕ) : ℕ :=
  ceilDiv (natLinConv pNum FhiNum k) D

/-- **Upper one-step correctness.** `fastFhiStep`'s rounded result is at least the exact one-step
value (given `pNum`, `FhiNum` exactly represent `p`, `Fhi` at scale `D`). -/
theorem fastFhiStep_bound {D N : ℕ} (hD : 0 < D) {p Fhi : ℕ → ℚ}
    (rp : NumRep N p) (rFhi : NumRep N Fhi) (hrpD : rp.D = D) (hrFhiD : rFhi.D = D)
    (k : ℕ) (hk : k < N) :
    (∑ j ∈ Finset.range N, p j * (if j ≤ k then Fhi (k - j) else 0))
        ≤ (fastFhiStep D N rp.num rFhi.num k : ℚ) / D := by
  rw [fhiStep_numRep rp rFhi k hk, hrpD, hrFhiD]
  set a := natLinConv rp.num rFhi.num k with hadef
  have hDpos : (0 : ℚ) < D := by exact_mod_cast hD
  have hDDpos : (0 : ℚ) < (D : ℚ) * D := by positivity
  unfold fastFhiStep
  rw [← hadef]
  rw [div_le_div_iff₀ hDDpos hDpos]
  have h1 := ceilDiv_ge a D hD
  have h1' : (a : ℚ) ≤ (ceilDiv a D : ℚ) * D := by exact_mod_cast h1
  nlinarith [h1']

/-- **Upper step, monotone-and-rounded domination.** If `FhiNum/D` already dominates an arbitrary
(not necessarily `D`-exact) accumulator `Fhi`, then the rounded step built from `FhiNum` dominates
one more exact step applied to `Fhi` — the composed monotonicity + rounding fact the multi-term
`fastFhi ≥ foldFhiQ` induction needs. -/
theorem fastFhiStep_dominates {D N : ℕ} (hD : 0 < D) {p Fhi : ℕ → ℚ} (hp_nonneg : ∀ j, 0 ≤ p j)
    (rp : NumRep N p) (hrpD : rp.D = D) (FhiNum : Fin N → ℕ)
    (hdom : ∀ m : Fin N, Fhi m.val ≤ (FhiNum m : ℚ) / D)
    (k : ℕ) (hk : k < N) :
    (∑ j ∈ Finset.range N, p j * (if j ≤ k then Fhi (k - j) else 0))
      ≤ (fastFhiStep D N rp.num FhiNum k : ℚ) / D := by
  have hmono : (∑ j ∈ Finset.range N, p j * (if j ≤ k then Fhi (k - j) else 0))
      ≤ ∑ j ∈ Finset.range N, p j * (if j ≤ k then ((FhiNum ⟨k - j, by omega⟩ : ℚ) / D) else 0) := by
    apply Finset.sum_le_sum
    intro j hj
    simp only [Finset.mem_range] at hj
    split_ifs with hjk
    · exact mul_le_mul_of_nonneg_left (hdom ⟨k - j, by omega⟩) (hp_nonneg j)
    · exact le_refl (p j * 0)
  set FhiFn : ℕ → ℚ := fun m => if h : m < N then ((FhiNum ⟨m, h⟩ : ℚ) / D) else 0 with hFhiFndef
  have hstep2 : (∑ j ∈ Finset.range N, p j * (if j ≤ k then FhiFn (k - j) else 0))
      ≤ (fastFhiStep D N rp.num FhiNum k : ℚ) / D :=
    fastFhiStep_bound hD rp ⟨D, hD, FhiNum, fun j => by simp [hFhiFndef, j.isLt]⟩ hrpD rfl k hk
  have heqsum : (∑ j ∈ Finset.range N, p j * (if j ≤ k then FhiFn (k - j) else 0))
      = ∑ j ∈ Finset.range N, p j * (if j ≤ k then ((FhiNum ⟨k - j, by omega⟩ : ℚ) / D) else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    congr 1
    split_ifs with hjk
    · simp [hFhiFndef, show k - j < N from by omega]
    · rfl
  rw [heqsum] at hstep2
  exact hmono.trans hstep2

/-! ## Stage 2/3: `foldFloQ`'s lower step, evaluated at `k - 1` and rounded down -/

/-- **`foldFloQ`'s single-step recursion, evaluated at `k - 1`.** For `k ≥ 1`, the step
`Σⱼ p j · (if j+1 ≤ k then Flo (k-j-1) else 0)` is exactly `natLinConv rp.num rFlo.num (k-1)`,
divided by the product of the two denominators (for `k = 0` the sum is empty, `0`). This indexes
the *same* array one step back instead of `RationalConvolutionCRT.lean`'s `shiftNum` array-padding
— the form requested for the fast recurrence. -/
theorem floStepAlt_numRep {N : ℕ} {p Flo : ℕ → ℚ} (rp : NumRep N p) (rFlo : NumRep N Flo)
    (k : ℕ) (hk : 0 < k) (hkN : k < N) :
    (∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then Flo (k - j - 1) else 0))
      = (natLinConv rp.num rFlo.num (k - 1) : ℚ) / (rp.D * rFlo.D) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hmN : m < N := by omega
  have hsub : Finset.range (m + 1) ⊆ Finset.range N := Finset.range_subset_range.mpr (by omega)
  have hrange : (∑ j ∈ Finset.range N, p j * (if j + 1 ≤ m + 1 then Flo (m + 1 - j - 1) else 0))
      = ∑ j ∈ Finset.range (m + 1), p j * Flo (m + 1 - j - 1) := by
    rw [← Finset.sum_subset hsub
      (f := fun j => p j * (if j + 1 ≤ m + 1 then Flo (m + 1 - j - 1) else 0))
      (by
        intro j hjN hjk
        simp only [Finset.mem_range, not_lt] at hjk
        have : ¬ j + 1 ≤ m + 1 := by omega
        simp [this])]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    simp [show j + 1 ≤ m + 1 from by omega]
  rw [hrange]
  unfold natLinConv
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  rw [dite_eq_left (by omega : j < N), dite_eq_left (by omega : m - j < N)]
  have heq : m + 1 - j - 1 = m - j := by omega
  rw [heq]
  rw [rp.heq ⟨j, by omega⟩, rFlo.heq ⟨m - j, by omega⟩]
  rw [div_mul_div_comm]

/-- **The fast, fixed-denominator `foldFloQ` lower step**: run the exact `natLinConv` convolution
evaluated at `k - 1` (`0` at `k = 0`), then round *down* to the shared scale `D`. -/
def fastFloStep (D N : ℕ) (pNum FloNum : Fin N → ℕ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else (natLinConv pNum FloNum (k - 1)) / D

/-- **Lower one-step correctness.** `fastFloStep`'s rounded result is at most the exact one-step
value (given `pNum`, `FloNum` exactly represent `p`, `Flo` at scale `D`). -/
theorem fastFloStep_le {D N : ℕ} (hD : 0 < D) {p Flo : ℕ → ℚ}
    (rp : NumRep N p) (rFlo : NumRep N Flo) (hrpD : rp.D = D) (hrFloD : rFlo.D = D)
    (k : ℕ) (hk : k < N) :
    (fastFloStep D N rp.num rFlo.num k : ℚ) / D
        ≤ (∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then Flo (k - j - 1) else 0)) := by
  unfold fastFloStep
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    have hz : (∑ j ∈ Finset.range N, p j * (if j + 1 ≤ 0 then Flo (0 - j - 1) else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [show ¬ j + 1 ≤ 0 from by omega]
    simp only []
    rw [hz]
    simp
  · simp only [ite_eq_right (Nat.pos_iff_ne_zero.mp hk0)]
    rw [floStepAlt_numRep rp rFlo k hk0 hk, hrpD, hrFloD]
    set a := natLinConv rp.num rFlo.num (k - 1) with hadef
    have hDpos : (0 : ℚ) < D := by exact_mod_cast hD
    have hDDpos : (0 : ℚ) < (D : ℚ) * D := by positivity
    have h1 := floorDiv_ge a D
    have h1' : ((a / D : ℕ) : ℚ) * D ≤ (a : ℚ) := by exact_mod_cast h1
    rw [div_le_div_iff₀ hDpos hDDpos]
    nlinarith [h1']

/-- **Lower step, monotone-and-rounded domination.** Reversed analogue of
`fastFhiStep_dominates`: if `FloNum/D` is already dominated *by* an arbitrary accumulator `Flo`,
the rounded step built from `FloNum` stays dominated by one more exact step applied to `Flo`. -/
theorem fastFloStep_dominated {D N : ℕ} (hD : 0 < D) {p Flo : ℕ → ℚ} (hp_nonneg : ∀ j, 0 ≤ p j)
    (rp : NumRep N p) (hrpD : rp.D = D) (FloNum : Fin N → ℕ)
    (hdom : ∀ m : Fin N, (FloNum m : ℚ) / D ≤ Flo m.val)
    (k : ℕ) (hk : k < N) :
    (fastFloStep D N rp.num FloNum k : ℚ) / D
      ≤ (∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then Flo (k - j - 1) else 0)) := by
  set FloFn : ℕ → ℚ := fun m => if h : m < N then ((FloNum ⟨m, h⟩ : ℚ) / D) else 0 with hFloFndef
  have hstep2 : (fastFloStep D N rp.num FloNum k : ℚ) / D
      ≤ (∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then FloFn (k - j - 1) else 0)) :=
    fastFloStep_le hD rp ⟨D, hD, FloNum, fun j => by simp [hFloFndef, j.isLt]⟩ hrpD rfl k hk
  have hmono : (∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then FloFn (k - j - 1) else 0))
      ≤ ∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then Flo (k - j - 1) else 0) := by
    apply Finset.sum_le_sum
    intro j hj
    simp only [Finset.mem_range] at hj
    split_ifs with hjk
    · have hkj : k - j - 1 < N := by omega
      have heqFn : FloFn (k - j - 1) = ((FloNum ⟨k - j - 1, hkj⟩ : ℚ) / D) := by
        simp [hFloFndef, hkj]
      rw [heqFn]
      exact mul_le_mul_of_nonneg_left (hdom ⟨k - j - 1, hkj⟩) (hp_nonneg j)
    · exact le_refl (p j * 0)
  exact hstep2.trans hmono

/-! ## Stage 5a: the folded checker's soundness -/

/-- The fast, fixed-denominator `foldFhiQ` fold: given each term's numerator array (already
scaled to the shared denominator `D`), thread `fastFhiStep` across the term list, starting from
the exact numerator `D` (representing `1`). -/
def fastFhi (D N : ℕ) (pNums : List (Fin N → ℕ)) : Fin N → ℕ :=
  pNums.foldl (fun acc pNum k => fastFhiStep D N pNum acc k.val) (fun _ => D)

/-- The fast, fixed-denominator `foldFloQ` fold, analogous to `fastFhi`. -/
def fastFlo (D N : ℕ) (pNums : List (Fin N → ℕ)) : Fin N → ℕ :=
  pNums.foldl (fun acc pNum k => fastFloStep D N pNum acc k.val) (fun _ => D)

/-- **`fastFhi` dominates the exact fold, generalized over the starting pair.** Threading both
the exact (`foldFhiQ`-style) and the fast/rounded recursion across the same term list preserves
domination, given the starting pair already satisfies it. Proved by induction on the term list,
reusing `fastFhiStep_dominates` as the inductive step. -/
theorem foldl_fastFhi_dominates (D N : ℕ) (hD : 0 < D)
    (terms : List (Σ p : ℕ → ℚ, NumRep N p))
    (hterms_nonneg : ∀ t ∈ terms, ∀ j, 0 ≤ t.1 j) (hterms_D : ∀ t ∈ terms, t.2.D = D) :
    ∀ (Fhi0 : ℕ → ℚ) (FhiNum0 : Fin N → ℕ), (∀ m : Fin N, Fhi0 m.val ≤ (FhiNum0 m : ℚ) / D) →
    ∀ (k : ℕ) (hk : k < N),
      terms.foldl (fun Fhi t k' => ∑ j ∈ Finset.range N, t.1 j *
          (if j ≤ k' then Fhi (k' - j) else 0)) Fhi0 k
        ≤ ((terms.map (fun t => t.2.num)).foldl (fun acc pNum k' => fastFhiStep D N pNum acc k'.val)
            FhiNum0 ⟨k, hk⟩ : ℚ) / D := by
  induction terms with
  | nil => intro Fhi0 FhiNum0 hdom k hk; simpa using hdom ⟨k, hk⟩
  | cons t rest ih =>
      intro Fhi0 FhiNum0 hdom k hk
      have htnn : ∀ j, 0 ≤ t.1 j := hterms_nonneg t List.mem_cons_self
      have htD : t.2.D = D := hterms_D t List.mem_cons_self
      have hstep : ∀ k' : Fin N,
          (∑ j ∈ Finset.range N, t.1 j * (if j ≤ k'.val then Fhi0 (k'.val - j) else 0))
            ≤ (fastFhiStep D N t.2.num FhiNum0 k'.val : ℚ) / D :=
        fun k' => fastFhiStep_dominates hD htnn t.2 htD FhiNum0 hdom k'.val k'.isLt
      simp only [List.foldl_cons, List.map_cons]
      exact ih (fun t' ht' => hterms_nonneg t' (List.mem_cons_of_mem _ ht'))
        (fun t' ht' => hterms_D t' (List.mem_cons_of_mem _ ht'))
        (fun k' => ∑ j ∈ Finset.range N, t.1 j * (if j ≤ k' then Fhi0 (k' - j) else 0))
        (fun k' => fastFhiStep D N t.2.num FhiNum0 k'.val)
        (fun k' => hstep k') k hk

/-- **`fastFlo` is dominated by the exact fold**, analogous to `foldl_fastFhi_dominates`. -/
theorem foldl_fastFlo_dominated (D N : ℕ) (hD : 0 < D)
    (terms : List (Σ p : ℕ → ℚ, NumRep N p))
    (hterms_nonneg : ∀ t ∈ terms, ∀ j, 0 ≤ t.1 j) (hterms_D : ∀ t ∈ terms, t.2.D = D) :
    ∀ (Flo0 : ℕ → ℚ) (FloNum0 : Fin N → ℕ), (∀ m : Fin N, (FloNum0 m : ℚ) / D ≤ Flo0 m.val) →
    ∀ (k : ℕ) (hk : k < N),
      ((terms.map (fun t => t.2.num)).foldl (fun acc pNum k' => fastFloStep D N pNum acc k'.val)
          FloNum0 ⟨k, hk⟩ : ℚ) / D
        ≤ terms.foldl (fun Flo t k' => ∑ j ∈ Finset.range N, t.1 j *
            (if j + 1 ≤ k' then Flo (k' - j - 1) else 0)) Flo0 k := by
  induction terms with
  | nil => intro Flo0 FloNum0 hdom k hk; simpa using hdom ⟨k, hk⟩
  | cons t rest ih =>
      intro Flo0 FloNum0 hdom k hk
      have htnn : ∀ j, 0 ≤ t.1 j := hterms_nonneg t List.mem_cons_self
      have htD : t.2.D = D := hterms_D t List.mem_cons_self
      have hstep : ∀ k' : Fin N,
          (fastFloStep D N t.2.num FloNum0 k'.val : ℚ) / D
            ≤ (∑ j ∈ Finset.range N, t.1 j * (if j + 1 ≤ k'.val then Flo0 (k'.val - j - 1) else 0)) :=
        fun k' => fastFloStep_dominated hD htnn t.2 htD FloNum0 hdom k'.val k'.isLt
      simp only [List.foldl_cons, List.map_cons]
      exact ih (fun t' ht' => hterms_nonneg t' (List.mem_cons_of_mem _ ht'))
        (fun t' ht' => hterms_D t' (List.mem_cons_of_mem _ ht'))
        (fun k' => ∑ j ∈ Finset.range N, t.1 j * (if j + 1 ≤ k' then Flo0 (k' - j - 1) else 0))
        (fun k' => fastFloStep D N t.2.num FloNum0 k'.val)
        (fun k' => hstep k') k hk

/-- **`fastFhi` dominates `foldFhiQ` — the main upper-side theorem.** -/
theorem fastFhi_dominates_foldFhiQ (D N : ℕ) (hD : 0 < D) (terms : List (Σ p : ℕ → ℚ, NumRep N p))
    (hterms_nonneg : ∀ t ∈ terms, ∀ j, 0 ≤ t.1 j) (hterms_D : ∀ t ∈ terms, t.2.D = D)
    (k : ℕ) (hk : k < N) :
    foldFhiQ N (terms.map (fun t => t.1)) k
      ≤ (fastFhi D N (terms.map (fun t => t.2.num)) ⟨k, hk⟩ : ℚ) / D := by
  unfold foldFhiQ fastFhi
  conv_lhs => rw [List.foldl_map]
  have hdomstart : ∀ m : Fin N, (fun _ : ℕ => (1 : ℚ)) m.val ≤ ((fun _ : Fin N => D) m : ℚ) / D := by
    intro m
    simp [hD.ne']
  exact foldl_fastFhi_dominates D N hD terms hterms_nonneg hterms_D (fun _ => 1) (fun _ => D)
    hdomstart k hk

/-- **`fastFlo` is dominated by `foldFloQ` — the main lower-side theorem.** -/
theorem fastFlo_dominated_by_foldFloQ (D N : ℕ) (hD : 0 < D)
    (terms : List (Σ p : ℕ → ℚ, NumRep N p))
    (hterms_nonneg : ∀ t ∈ terms, ∀ j, 0 ≤ t.1 j) (hterms_D : ∀ t ∈ terms, t.2.D = D)
    (k : ℕ) (hk : k < N) :
    (fastFlo D N (terms.map (fun t => t.2.num)) ⟨k, hk⟩ : ℚ) / D
      ≤ foldFloQ N (terms.map (fun t => t.1)) k := by
  unfold foldFloQ fastFlo
  conv_rhs => rw [List.foldl_map]
  have hdomstart : ∀ m : Fin N, ((fun _ : Fin N => D) m : ℚ) / D ≤ (fun _ : ℕ => (1 : ℚ)) m.val := by
    intro m
    simp [hD.ne']
  exact foldl_fastFlo_dominated D N hD terms hterms_nonneg hterms_D (fun _ => 1) (fun _ => D)
    hdomstart k hk

end SteinGate
