/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Assembling cells into shared-scale arrays, wired to a fast certificate (item 12.21b)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12.21b.

**Purpose.** `WeightedChiSquareHistogram.lean` (item 12.21a) certifies a single cell's `ℚ`
bracket `[pLoQ, pHiQ]` for one weighted-chi-square-1 term's mass. `FastFoldedConvolution.lean`'s
`fastFhi`/`fastFlo` need *exact-at-scale-`D`* numerator arrays (`NumRep`) for every term — but the
true weighted-chi-square-1 histogram is irrational, so no such exact array exists. This file
closes that gap: it generalizes the fast-fold domination theorems to accept a term histogram
known only via an upper/lower numerator bound (not an exact `NumRep`), then rounds each cell's
`ℚ` bracket to the shared integer scale `D`, and finally wires the result into a two-sided fast
certificate whose soundness is proved the same way `FastConvolutionTailCertificate`'s is.

**Architecture:**
  ✔ `fastFhiStep_dominates_general` / `fastFloStep_dominated_general` — the single-step
    domination theorems, generalized so *both* factors (the term histogram and the running
    accumulator) are known only via an upper/lower numerator-array bound, not an exact `NumRep`
  ✔ `foldl_fastFhi_dominates_general` / `foldl_fastFlo_dominated_general` — the same induction
    over the term list as `FastFoldedConvolution.lean`'s `foldl_fastFhi_dominates`/
    `foldl_fastFlo_dominated`, generalized identically
  ✔ `fastFhi_dominates_foldFhiQ_general` / `fastFlo_dominated_by_foldFloQ_general` — instantiated
    at the fold's actual starting point, giving `foldFhiQ ≤ fastFhi(termsHi)/D` and
    `fastFlo(termsLo)/D ≤ foldFloQ` for term lists that are only *bounded*, not exact
  ✔ `roundCellToScaleD` — rounds one cell's certified `ℚ` bracket (from
    `weightedChiSq1_cellMass_bounds`) to integer numerators at the shared scale `D`: floor for
    the lower numerator, ceiling for the upper — exactly the `1/D`-per-cell rounding
    `FastFoldedConvolution.lean`'s stage 1 already commits to
  ✔ **`WeightedChiSqFastCertificate`** — the two-sided fast certificate: unlike
    `FastConvolutionTailCertificate` (one exact `NumRep`-backed term list serving both
    directions), this carries *two* numerator-array term lists (`termsHi` for the lower
    tail-probability bound, `termsLo` for the upper) against a shared `trueTerms` (the actual,
    possibly irrational, per-term histograms) — `pLoFast_le_pLo`/`pHi_le_pHiFast` prove its
    bracket `[pLoFast, pHiFast]` is a valid (if looser) bound on `1 - foldFhiQ`/`1 - foldFloQ`.

**Certificate philosophy.** As throughout this project, `termsHi`/`termsLo` are supplied data
(the *result* of calling `weightedChiSq1_cellMass_bounds` + `roundCellToScaleD` once per cell per
term, outside this file), not derived here from `trueTerms` by any search procedure.

**Explicitly out of scope for this file (follow-up work, not attempted here):**
  - **Actually calling `weightedChiSq1_cellMass_bounds` once per cell, per term**, to produce a
    concrete `WeightedChiSqFastCertificate` for the r = 32 pilot's `N ≈ 24 000`-cell grid — this
    file gives the assembly *machinery* (the generalized domination theorems, the rounding
    lemma, the certificate and its soundness), not a concrete instance. Building one needs `r · N`
    calls, each supplying its own rational sqrt-bracket precision and Taylor order — a numeric
    generation task, not a proof-theoretic one.
  - **Wiring `termsHi`/`termsLo` to the executable `ntConvCRT` backend** for evaluation — as with
    `FastFoldedConvolution.lean`'s `fastFhiStep`/`fastFloStep`, this file's `fastFhi`/`fastFlo`
    calls still use `natLinConv` (the `O(N²)` spec); `ExactConvolutionCRT.lean`'s
    `ntConvCRT_correct` already lets that be swapped for the fast backend at the point of
    evaluation without touching any theorem here.
-/
import Mathlib
import SteinGate.Numerics.FastFoldedConvolution

namespace SteinGate

/-! ## Single-step domination, generalized to bracket both factors -/

/-- **Upper step, fully general domination.** If `pNum/D` dominates an arbitrary nonnegative `p`
and `FhiNum/D` dominates an arbitrary nonnegative `Fhi`, the rounded step built from both
numerator arrays dominates one more exact step applied to `p`, `Fhi`. Unlike
`FastFoldedConvolution.lean`'s `fastFhiStep_dominates`, no `NumRep` (exact representation) is
required for either factor — both are handled via inequality alone, which is what the
weighted-chi-square-1 term histogram (only known via a `ℚ` bracket, never exactly) needs. -/
theorem fastFhiStep_dominates_general {D N : ℕ} (hD : 0 < D) {p Fhi : ℕ → ℚ}
    (hp_nonneg : ∀ j, 0 ≤ p j)
    (pNum FhiNum : Fin N → ℕ)
    (hpdom : ∀ m : Fin N, p m.val ≤ (pNum m : ℚ) / D)
    (hFhidom : ∀ m : Fin N, Fhi m.val ≤ (FhiNum m : ℚ) / D)
    (k : ℕ) (hk : k < N) :
    (∑ j ∈ Finset.range N, p j * (if j ≤ k then Fhi (k - j) else 0))
      ≤ (fastFhiStep D N pNum FhiNum k : ℚ) / D := by
  have hDpos : (0 : ℚ) < D := by exact_mod_cast hD
  set pFn : ℕ → ℚ := fun m => if h : m < N then ((pNum ⟨m, h⟩ : ℚ) / D) else 0 with hpFndef
  set FhiFn : ℕ → ℚ := fun m => if h : m < N then ((FhiNum ⟨m, h⟩ : ℚ) / D) else 0 with hFhiFndef
  have hmono1 : (∑ j ∈ Finset.range N, p j * (if j ≤ k then Fhi (k - j) else 0))
      ≤ ∑ j ∈ Finset.range N, p j * (if j ≤ k then FhiFn (k - j) else 0) := by
    apply Finset.sum_le_sum
    intro j hj
    simp only [Finset.mem_range] at hj
    split_ifs with hjk
    · have heqFn : FhiFn (k - j) = ((FhiNum ⟨k - j, by omega⟩ : ℚ) / D) := by
        simp [hFhiFndef, show k - j < N from by omega]
      rw [heqFn]
      exact mul_le_mul_of_nonneg_left (hFhidom ⟨k - j, by omega⟩) (hp_nonneg j)
    · exact le_refl (p j * 0)
  have hmono2 : (∑ j ∈ Finset.range N, p j * (if j ≤ k then FhiFn (k - j) else 0))
      ≤ ∑ j ∈ Finset.range N, pFn j * (if j ≤ k then FhiFn (k - j) else 0) := by
    apply Finset.sum_le_sum
    intro j hj
    simp only [Finset.mem_range] at hj
    have heqFn : pFn j = ((pNum ⟨j, hj⟩ : ℚ) / D) := by simp [hpFndef, hj]
    rw [heqFn]
    split_ifs with hjk
    · have hFhiFnnn : 0 ≤ FhiFn (k - j) := by
        have heqFn2 : FhiFn (k - j) = ((FhiNum ⟨k - j, by omega⟩ : ℚ) / D) := by
          simp [hFhiFndef, show k - j < N from by omega]
        rw [heqFn2]; positivity
      exact mul_le_mul_of_nonneg_right (hpdom ⟨j, hj⟩) hFhiFnnn
    · simp
  have hident : (∑ j ∈ Finset.range N, pFn j * (if j ≤ k then FhiFn (k - j) else 0))
      ≤ (fastFhiStep D N pNum FhiNum k : ℚ) / D :=
    fastFhiStep_bound hD (p := pFn) (Fhi := FhiFn)
      ⟨D, hD, pNum, fun j => by simp [hpFndef, j.isLt]⟩
      ⟨D, hD, FhiNum, fun j => by simp [hFhiFndef, j.isLt]⟩ rfl rfl k hk
  linarith [hmono1, hmono2, hident]

/-- **Lower step, fully general domination.** Dual of `fastFhiStep_dominates_general`. -/
theorem fastFloStep_dominated_general {D N : ℕ} (hD : 0 < D) {p Flo : ℕ → ℚ}
    (hp_nonneg : ∀ j, 0 ≤ p j)
    (pNum FloNum : Fin N → ℕ)
    (hpdom : ∀ m : Fin N, (pNum m : ℚ) / D ≤ p m.val)
    (hFlodom : ∀ m : Fin N, (FloNum m : ℚ) / D ≤ Flo m.val)
    (k : ℕ) (hk : k < N) :
    (fastFloStep D N pNum FloNum k : ℚ) / D
      ≤ (∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then Flo (k - j - 1) else 0)) := by
  have hDpos : (0 : ℚ) < D := by exact_mod_cast hD
  set pFn : ℕ → ℚ := fun m => if h : m < N then ((pNum ⟨m, h⟩ : ℚ) / D) else 0 with hpFndef
  set FloFn : ℕ → ℚ := fun m => if h : m < N then ((FloNum ⟨m, h⟩ : ℚ) / D) else 0 with hFloFndef
  have hident : (fastFloStep D N pNum FloNum k : ℚ) / D
      ≤ (∑ j ∈ Finset.range N, pFn j * (if j + 1 ≤ k then FloFn (k - j - 1) else 0)) :=
    fastFloStep_le hD (p := pFn) (Flo := FloFn)
      ⟨D, hD, pNum, fun j => by simp [hpFndef, j.isLt]⟩
      ⟨D, hD, FloNum, fun j => by simp [hFloFndef, j.isLt]⟩ rfl rfl k hk
  have hmono2 : (∑ j ∈ Finset.range N, pFn j * (if j + 1 ≤ k then FloFn (k - j - 1) else 0))
      ≤ ∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then FloFn (k - j - 1) else 0) := by
    apply Finset.sum_le_sum
    intro j hj
    simp only [Finset.mem_range] at hj
    have heqFn : pFn j = ((pNum ⟨j, hj⟩ : ℚ) / D) := by simp [hpFndef, hj]
    rw [heqFn]
    split_ifs with hjk
    · have hFloFnnn : 0 ≤ FloFn (k - j - 1) := by
        have heqFn2 : FloFn (k - j - 1) = ((FloNum ⟨k - j - 1, by omega⟩ : ℚ) / D) := by
          simp [hFloFndef, show k - j - 1 < N from by omega]
        rw [heqFn2]; positivity
      exact mul_le_mul_of_nonneg_right (hpdom ⟨j, hj⟩) hFloFnnn
    · simp
  have hmono1 : (∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then FloFn (k - j - 1) else 0))
      ≤ (∑ j ∈ Finset.range N, p j * (if j + 1 ≤ k then Flo (k - j - 1) else 0)) := by
    apply Finset.sum_le_sum
    intro j hj
    simp only [Finset.mem_range] at hj
    split_ifs with hjk
    · have heqFn : FloFn (k - j - 1) = ((FloNum ⟨k - j - 1, by omega⟩ : ℚ) / D) := by
        simp [hFloFndef, show k - j - 1 < N from by omega]
      rw [heqFn]
      exact mul_le_mul_of_nonneg_left (hFlodom ⟨k - j - 1, by omega⟩) (hp_nonneg j)
    · exact le_refl (p j * 0)
  linarith [hident, hmono2, hmono1]

/-! ## Term-list domination, generalized to bracket both factors -/

/-- **`fastFhi` dominates the exact fold with bracketed terms.** Generalizes
`FastFoldedConvolution.lean`'s `foldl_fastFhi_dominates`: each term's own histogram need only be
*bounded above* by its numerator array (not exactly represented), matching the
weighted-chi-square-1 case where the true per-term histogram is irrational. -/
theorem foldl_fastFhi_dominates_general (D N : ℕ) (hD : 0 < D)
    (terms : List ((ℕ → ℚ) × (Fin N → ℕ)))
    (hterms_nonneg : ∀ t ∈ terms, ∀ j, 0 ≤ t.1 j)
    (hterms_dom : ∀ t ∈ terms, ∀ m : Fin N, t.1 m.val ≤ (t.2 m : ℚ) / D) :
    ∀ (Fhi0 : ℕ → ℚ) (FhiNum0 : Fin N → ℕ), (∀ m : Fin N, Fhi0 m.val ≤ (FhiNum0 m : ℚ) / D) →
    ∀ (k : ℕ) (hk : k < N),
      terms.foldl (fun Fhi t k' => ∑ j ∈ Finset.range N, t.1 j *
          (if j ≤ k' then Fhi (k' - j) else 0)) Fhi0 k
        ≤ ((terms.map (fun t => t.2)).foldl
            (fun acc pNum k' => fastFhiStep D N pNum acc k'.val) FhiNum0 ⟨k, hk⟩ : ℚ) / D := by
  induction terms with
  | nil => intro Fhi0 FhiNum0 hdom k hk; simpa using hdom ⟨k, hk⟩
  | cons t rest ih =>
      intro Fhi0 FhiNum0 hdom k hk
      have htnn : ∀ j, 0 ≤ t.1 j := hterms_nonneg t List.mem_cons_self
      have htdom : ∀ m : Fin N, t.1 m.val ≤ (t.2 m : ℚ) / D := hterms_dom t List.mem_cons_self
      have hstep : ∀ k' : Fin N,
          (∑ j ∈ Finset.range N, t.1 j * (if j ≤ k'.val then Fhi0 (k'.val - j) else 0))
            ≤ (fastFhiStep D N t.2 FhiNum0 k'.val : ℚ) / D :=
        fun k' => fastFhiStep_dominates_general hD htnn t.2 FhiNum0 htdom hdom k'.val k'.isLt
      simp only [List.foldl_cons, List.map_cons]
      exact ih (fun t' ht' => hterms_nonneg t' (List.mem_cons_of_mem _ ht'))
        (fun t' ht' => hterms_dom t' (List.mem_cons_of_mem _ ht'))
        (fun k' => ∑ j ∈ Finset.range N, t.1 j * (if j ≤ k' then Fhi0 (k' - j) else 0))
        (fun k' => fastFhiStep D N t.2 FhiNum0 k'.val)
        (fun k' => hstep k') k hk

/-- **`fastFlo` is dominated by the exact fold with bracketed terms.** Dual of
`foldl_fastFhi_dominates_general`, using lower bounds on each term's histogram. -/
theorem foldl_fastFlo_dominated_general (D N : ℕ) (hD : 0 < D)
    (terms : List ((ℕ → ℚ) × (Fin N → ℕ)))
    (hterms_nonneg : ∀ t ∈ terms, ∀ j, 0 ≤ t.1 j)
    (hterms_dom : ∀ t ∈ terms, ∀ m : Fin N, (t.2 m : ℚ) / D ≤ t.1 m.val) :
    ∀ (Flo0 : ℕ → ℚ) (FloNum0 : Fin N → ℕ), (∀ m : Fin N, (FloNum0 m : ℚ) / D ≤ Flo0 m.val) →
    ∀ (k : ℕ) (hk : k < N),
      ((terms.map (fun t => t.2)).foldl
          (fun acc pNum k' => fastFloStep D N pNum acc k'.val) FloNum0 ⟨k, hk⟩ : ℚ) / D
        ≤ terms.foldl (fun Flo t k' => ∑ j ∈ Finset.range N, t.1 j *
            (if j + 1 ≤ k' then Flo (k' - j - 1) else 0)) Flo0 k := by
  induction terms with
  | nil => intro Flo0 FloNum0 hdom k hk; simpa using hdom ⟨k, hk⟩
  | cons t rest ih =>
      intro Flo0 FloNum0 hdom k hk
      have htnn : ∀ j, 0 ≤ t.1 j := hterms_nonneg t List.mem_cons_self
      have htdom : ∀ m : Fin N, (t.2 m : ℚ) / D ≤ t.1 m.val := hterms_dom t List.mem_cons_self
      have hstep : ∀ k' : Fin N,
          (fastFloStep D N t.2 FloNum0 k'.val : ℚ) / D
            ≤ (∑ j ∈ Finset.range N, t.1 j *
                (if j + 1 ≤ k'.val then Flo0 (k'.val - j - 1) else 0)) :=
        fun k' => fastFloStep_dominated_general hD htnn t.2 FloNum0 htdom hdom k'.val k'.isLt
      simp only [List.foldl_cons, List.map_cons]
      exact ih (fun t' ht' => hterms_nonneg t' (List.mem_cons_of_mem _ ht'))
        (fun t' ht' => hterms_dom t' (List.mem_cons_of_mem _ ht'))
        (fun k' => ∑ j ∈ Finset.range N, t.1 j * (if j + 1 ≤ k' then Flo0 (k' - j - 1) else 0))
        (fun k' => fastFloStep D N t.2 FloNum0 k'.val)
        (fun k' => hstep k') k hk

/-- **`fastFhi` dominates `foldFhiQ` with bracketed terms**, instantiated at the fold's actual
starting point (`Fhi0 = 1`, `FhiNum0 = D`). -/
theorem fastFhi_dominates_foldFhiQ_general (D N : ℕ) (hD : 0 < D)
    (terms : List ((ℕ → ℚ) × (Fin N → ℕ)))
    (hterms_nonneg : ∀ t ∈ terms, ∀ j, 0 ≤ t.1 j)
    (hterms_dom : ∀ t ∈ terms, ∀ m : Fin N, t.1 m.val ≤ (t.2 m : ℚ) / D)
    (k : ℕ) (hk : k < N) :
    foldFhiQ N (terms.map (fun t => t.1)) k
      ≤ (fastFhi D N (terms.map (fun t => t.2)) ⟨k, hk⟩ : ℚ) / D := by
  unfold foldFhiQ fastFhi
  conv_lhs => rw [List.foldl_map]
  have hdomstart : ∀ m : Fin N, (fun _ : ℕ => (1 : ℚ)) m.val ≤ ((fun _ : Fin N => D) m : ℚ) / D := by
    intro m; simp [hD.ne']
  exact foldl_fastFhi_dominates_general D N hD terms hterms_nonneg hterms_dom
    (fun _ => 1) (fun _ => D) hdomstart k hk

/-- **`fastFlo` is dominated by `foldFloQ` with bracketed terms**, dual of
`fastFhi_dominates_foldFhiQ_general`. -/
theorem fastFlo_dominated_by_foldFloQ_general (D N : ℕ) (hD : 0 < D)
    (terms : List ((ℕ → ℚ) × (Fin N → ℕ)))
    (hterms_nonneg : ∀ t ∈ terms, ∀ j, 0 ≤ t.1 j)
    (hterms_dom : ∀ t ∈ terms, ∀ m : Fin N, (t.2 m : ℚ) / D ≤ t.1 m.val)
    (k : ℕ) (hk : k < N) :
    (fastFlo D N (terms.map (fun t => t.2)) ⟨k, hk⟩ : ℚ) / D
      ≤ foldFloQ N (terms.map (fun t => t.1)) k := by
  unfold foldFloQ fastFlo
  conv_rhs => rw [List.foldl_map]
  have hdomstart : ∀ m : Fin N, ((fun _ : Fin N => D) m : ℚ) / D ≤ (fun _ : ℕ => (1 : ℚ)) m.val := by
    intro m; simp [hD.ne']
  exact foldl_fastFlo_dominated_general D N hD terms hterms_nonneg hterms_dom
    (fun _ => 1) (fun _ => D) hdomstart k hk

/-! ## Rounding a cell's certified bracket to the shared scale `D` -/

/-- **Rounding one cell's certified `ℚ` bracket to the shared scale `D`.** Given
`weightedChiSq1_cellMass_bounds`'s certified `[pLoQ, pHiQ]` bracket for one cell's true mass,
round `pHiQ` *up* and `pLoQ` *down* to integer numerators at the shared scale `D` — the two
numerators the true mass needs at scale `D`, matching `hterms_dom`'s hypothesis shape in
`fastFhi_dominates_foldFhiQ_general`/`fastFlo_dominated_by_foldFloQ_general`. -/
theorem roundCellToScaleD (D : ℕ) (hD : 0 < D) (trueMass pLoQ pHiQ : ℚ)
    (hpLoQ : pLoQ ≤ trueMass) (hpHiQ : trueMass ≤ pHiQ) (hpLoQ_nonneg : 0 ≤ pLoQ) :
    ∃ pLoNum pHiNum : ℕ,
      (pLoNum : ℚ) / D ≤ trueMass ∧ trueMass ≤ (pHiNum : ℚ) / D := by
  refine ⟨⌊pLoQ * D⌋₊, ⌈pHiQ * D⌉₊, ?_, ?_⟩
  · have hDpos : (0 : ℚ) < D := by exact_mod_cast hD
    rw [div_le_iff₀ hDpos]
    calc ((⌊pLoQ * D⌋₊ : ℕ) : ℚ) ≤ pLoQ * D := Nat.floor_le (by positivity)
      _ ≤ trueMass * D := by nlinarith [hpLoQ]
  · have hDpos : (0 : ℚ) < D := by exact_mod_cast hD
    rw [le_div_iff₀ hDpos]
    calc trueMass * D ≤ pHiQ * D := by nlinarith [hpHiQ]
      _ ≤ ((⌈pHiQ * D⌉₊ : ℕ) : ℚ) := Nat.le_ceil _

/-! ## The two-sided fast certificate -/

/-- **The two-sided fast certificate for bracketed (irrational) term histograms.** Generalizes
`FastConvolutionTailCertificate` (`FastFoldedConvolutionFixtures.lean`): instead of one exact
`NumRep`-backed term list serving both directions, carries *two* numerator-array term lists —
`termsHi` (upper bounds, used for the lower tail-probability bound `pLoFast`) and `termsLo`
(lower bounds, used for the upper bound `pHiFast`) — against the same underlying `trueTerms`
(the true, possibly irrational per-term histograms, e.g. weighted-chi-square-1 cell masses). -/
structure WeightedChiSqFastCertificate where
  N : ℕ
  D : ℕ
  hD : 0 < D
  trueTerms : List (ℕ → ℚ)
  termsHi : List (Fin N → ℕ)
  termsLo : List (Fin N → ℕ)
  k : ℕ

/-- The certified lower bound on `P(S > q)`: `1 - fastFhi(termsHi)/D`. -/
def WeightedChiSqFastCertificate.pLoFast (c : WeightedChiSqFastCertificate) : ℚ :=
  if h : c.k < c.N then 1 - (fastFhi c.D c.N c.termsHi ⟨c.k, h⟩ : ℚ) / c.D else 0

/-- The certified upper bound on `P(S > q)`: `1 - fastFlo(termsLo)/D`. -/
def WeightedChiSqFastCertificate.pHiFast (c : WeightedChiSqFastCertificate) : ℚ :=
  if h : c.k < c.N then 1 - (fastFlo c.D c.N c.termsLo ⟨c.k, h⟩ : ℚ) / c.D else 1

/-- Structural well-formedness: `k < N`, each true term is nonnegative, term lists match
`trueTerms` in length, and `termsHi`/`termsLo` genuinely dominate/are dominated by the
corresponding true term (at the shared scale `D`) — exactly what `weightedChiSq1_cellMass_bounds`
+ `roundCellToScaleD`, called once per cell per term, are expected to establish. -/
def WeightedChiSqFastCertificate.wf (c : WeightedChiSqFastCertificate) : Prop :=
  c.k < c.N
    ∧ (∀ p ∈ c.trueTerms, ∀ j, 0 ≤ p j)
    ∧ c.trueTerms.length = c.termsHi.length ∧ c.trueTerms.length = c.termsLo.length
    ∧ (∀ i : ℕ, i < c.trueTerms.length → ∀ m : Fin c.N,
        (c.trueTerms.getD i (fun _ => 0)) m.val
          ≤ ((c.termsHi.getD i (fun _ => 0)) m : ℚ) / c.D)
    ∧ (∀ i : ℕ, i < c.trueTerms.length → ∀ m : Fin c.N,
        ((c.termsLo.getD i (fun _ => 0)) m : ℚ) / c.D
          ≤ (c.trueTerms.getD i (fun _ => 0)) m.val)

/-- `List.zip`'s left/right projections, expressed via `getD` — needed to connect
`WeightedChiSqFastCertificate`'s separate `trueTerms`/`termsHi` lists to the
`(ℕ → ℚ) × (Fin N → ℕ)` pair-list form `fastFhi_dominates_foldFhiQ_general` expects. -/
theorem zip_fst_getD {α β} (l1 : List α) (l2 : List β) (d1 : α) (d2 : β) (i : ℕ)
    (h1 : i < l1.length) (h2 : i < l2.length) :
    (l1.zip l2).getD i (d1, d2) = (l1.getD i d1, l2.getD i d2) := by
  rw [List.getD_eq_getElem _ _ (by simp [h1, h2]), List.getD_eq_getElem _ _ h1,
    List.getD_eq_getElem _ _ h2]
  simp [List.getElem_zip]

/-- **`pLoFast` is at most the exact `pLo` formula** (`1 - foldFhiQ`) — the fast checker's lower
bound stays valid whenever `c.wf` holds. -/
theorem WeightedChiSqFastCertificate.pLoFast_le_pLo (c : WeightedChiSqFastCertificate)
    (hwf : c.wf) :
    c.pLoFast ≤ 1 - foldFhiQ c.N c.trueTerms c.k := by
  obtain ⟨hk, hnn, hlenHi, _, hdomHi, _⟩ := hwf
  unfold WeightedChiSqFastCertificate.pLoFast
  rw [dite_eq_left hk]
  set terms := c.trueTerms.zip c.termsHi with htermsdef
  have hmapfst : terms.map (fun t => t.1) = c.trueTerms := by
    rw [htermsdef]; exact List.map_fst_zip (by omega)
  have hmapsnd : terms.map (fun t => t.2) = c.termsHi := by
    rw [htermsdef]; exact List.map_snd_zip (by omega)
  have hterms_nonneg : ∀ t ∈ terms, ∀ j, 0 ≤ t.1 j := by
    intro t ht j
    have : t.1 ∈ c.trueTerms := by rw [← hmapfst]; exact List.mem_map_of_mem ht
    exact hnn t.1 this j
  have hterms_dom : ∀ t ∈ terms, ∀ m : Fin c.N, t.1 m.val ≤ (t.2 m : ℚ) / c.D := by
    intro t ht m
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ht
    have hi' : i < terms.length := hi
    have hi'' : i < c.trueTerms.length := by rw [htermsdef, List.length_zip] at hi'; omega
    have hzipeq : terms.getD i (0, fun _ => 0)
        = (c.trueTerms.getD i 0, c.termsHi.getD i (fun _ => 0)) := by
      rw [htermsdef]
      exact zip_fst_getD c.trueTerms c.termsHi 0 (fun _ => 0) i hi''
        (by rw [← hlenHi]; exact hi'')
    have hteq : t = (c.trueTerms.getD i 0, c.termsHi.getD i (fun _ => 0)) := by
      rw [← hzipeq, ← heq, List.getD_eq_getElem terms _ hi']
    rw [hteq]
    exact hdomHi i hi'' m
  have hfast := fastFhi_dominates_foldFhiQ_general c.D c.N c.hD terms hterms_nonneg hterms_dom
    c.k hk
  rw [hmapfst, hmapsnd] at hfast
  linarith [hfast]

/-- **`pHiFast` is at least the exact `pHi` formula** (`1 - foldFloQ`), dual of
`pLoFast_le_pLo`. -/
theorem WeightedChiSqFastCertificate.pHi_le_pHiFast (c : WeightedChiSqFastCertificate)
    (hwf : c.wf) :
    1 - foldFloQ c.N c.trueTerms c.k ≤ c.pHiFast := by
  obtain ⟨hk, hnn, _, hlenLo, _, hdomLo⟩ := hwf
  unfold WeightedChiSqFastCertificate.pHiFast
  rw [dite_eq_left hk]
  set terms := c.trueTerms.zip c.termsLo with htermsdef
  have hmapfst : terms.map (fun t => t.1) = c.trueTerms := by
    rw [htermsdef]; exact List.map_fst_zip (by omega)
  have hmapsnd : terms.map (fun t => t.2) = c.termsLo := by
    rw [htermsdef]; exact List.map_snd_zip (by omega)
  have hterms_nonneg : ∀ t ∈ terms, ∀ j, 0 ≤ t.1 j := by
    intro t ht j
    have : t.1 ∈ c.trueTerms := by rw [← hmapfst]; exact List.mem_map_of_mem ht
    exact hnn t.1 this j
  have hterms_dom : ∀ t ∈ terms, ∀ m : Fin c.N, (t.2 m : ℚ) / c.D ≤ t.1 m.val := by
    intro t ht m
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ht
    have hi' : i < terms.length := hi
    have hi'' : i < c.trueTerms.length := by rw [htermsdef, List.length_zip] at hi'; omega
    have hzipeq : terms.getD i (0, fun _ => 0)
        = (c.trueTerms.getD i 0, c.termsLo.getD i (fun _ => 0)) := by
      rw [htermsdef]
      exact zip_fst_getD c.trueTerms c.termsLo 0 (fun _ => 0) i hi''
        (by rw [← hlenLo]; exact hi'')
    have hteq : t = (c.trueTerms.getD i 0, c.termsLo.getD i (fun _ => 0)) := by
      rw [← hzipeq, ← heq, List.getD_eq_getElem terms _ hi']
    rw [hteq]
    exact hdomLo i hi'' m
  have hfast := fastFlo_dominated_by_foldFloQ_general c.D c.N c.hD terms hterms_nonneg
    hterms_dom c.k hk
  rw [hmapfst, hmapsnd] at hfast
  linarith [hfast]

end SteinGate
