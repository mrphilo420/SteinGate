/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Weighted-χ²₁ histogram generation (item 12.21)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12.21.

**Purpose.** `WeightedChiSquareConvolutionTail.lean`'s `foldFhiQ`/`foldFloQ` recursion (and its
`RationalConvolutionCRT.lean`/`FastFoldedConvolution.lean` fast/exact-NTT descendants) consume a
*certified rational cell histogram* `p : ℕ → ℚ` per term — but for the actual r = 32 pilot, each
term is `Y = θᵢ Zᵢ²` (a weighted chi-square-1 variable, `Zᵢ` standard normal), whose cell masses
are irrational in general. This file is the connector: given a cell `[a, b)` (rational endpoints)
and *rational sqrt-brackets* on the two cut points `√(a/θ)`, `√(b/θ)`, it produces a certified
rational bracket `[pLo, pHi]` for `P(Y ∈ [a, b))`, bridging `GaussianIntervalMass.lean`'s /
`WeightedChiSquareBoxTail.lean`'s certified 1-D Gaussian density machinery to the chi-square-1
grid histogram format.

**Route:**
  ✔ `ratSqrt_bounds` — a certified rational bracket for `√q` (`q : ℚ`, `q ≥ 0`): if rationals
    `lo, hi ≥ 0` satisfy `lo² ≤ q ≤ hi²`, then `lo ≤ √q ≤ hi`. A small, reusable, general-purpose
    lemma (`GaussianIntervalMass.lean`'s `sqrtTwoPi_bounds` already uses this exact technique
    ad hoc, for the one constant `√(2π)`; this generalizes it).
  ✔ `chiSq_event_eq` — the key set identity: for `θ > 0`, `0 ≤ a < b`,
    `{z | θz² ∈ [a,b)} = [√(a/θ), √(b/θ)) ∪ (-√(b/θ), -√(a/θ)]` — splitting the chi-square-1
    event into its two symmetric halves in `Z`-space, proved directly from `Real.sqrt`'s defining
    inequalities (`Real.le_sqrt`, `Real.lt_sqrt`, `Real.sqrt_le_left`), *without* invoking any
    general "the standard Gaussian is symmetric under negation" theorem (none was found readily
    available in Mathlib for `gaussianReal`; the final bound also avoids needing one — see below).
  ✔ `gaussianReal_nullSingletonClass` — `gaussianReal 0 1` has no atoms (it is `volume.withDensity`
    of a density, and `volume` itself has none), used to (a) equate `Set.Ico`/`Set.Ioc` mass (the
    two conventions `chiSq_event_eq`'s positive piece and `WeightedChiSquareBoxTail.lean`'s
    `cellMass_sound` respectively use) and (b) show the positive/negative pieces' overlap (at
    most the single point `0`, when `a = 0`) has measure zero.
  ✔ `measureReal_union_disjoint_pt` — mass of a union is the sum of the two masses whenever their
    intersection is at most a single point (via `measure_union_add_inter` plus the no-atoms fact,
    rather than requiring true set-disjointness) — lets the two chi-square-1 halves be added even
    though they can share the single boundary point `z = 0`.
  ✔ **`weightedChiSq1_cellMass_bounds`** — **the main theorem**: combines all of the above with
    `WeightedChiSquareBoxTail.lean`'s `cellMass_sound`, applied *twice* (once to the positive
    piece, once independently to its negative mirror, each at both a narrow/inner and a
    wide/outer rational sub-interval built from the `√` brackets) and added — giving the
    certified `[pLo, pHi]` bracket for `P(θZ² ∈ [a,b))` with **no symmetry argument needed at
    all**: each half is bounded entirely on its own terms, then the two independent bounds are
    simply summed.

**Certificate philosophy (as throughout this project).** The rational sqrt-bracket data
(`loLo, loHi, hiLo, hiHi`) is supplied as certified input (matching `ratSqrt_bounds`'s
hypotheses), not derived via a sqrt-approximation *algorithm* — the certificate generator (outside
Lean) is expected to already know a good rational approximation to `√(a/θ)`/`√(b/θ)` (e.g. via a
few Newton steps), exactly as `GaussianIntervalMassCertificate`'s cut points and
`densityBoundsOnInterval`'s Taylor orders are supplied rather than searched for.

**Explicitly out of scope for this file (follow-up work, not attempted here):**
  - **Wiring into `NumRep`/`foldFhiQ`/`foldFloQ` directly.** This file produces a single cell's
    `[pLo, pHi]` bracket; assembling a full `N`-cell histogram (one call per `j = 0, …, N-1`,
    tracking the necessary sqrt-bracket precision and Taylor orders across the whole grid) and
    feeding it through `RationalConvolutionCRT.lean`'s `NumRep`-based adapter is the natural next
    connecting step, not attempted here.
  - **An algorithm for generating the rational sqrt-bracket data itself** (e.g. a certified
    Newton-iteration sqrt approximator) — `ratSqrt_bounds` takes the brackets as given data.
-/
import Mathlib
import SteinGate.Numerics.WeightedChiSquareBoxTail

namespace SteinGate

open Real MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ## A certified rational bracket for `√q` -/

/-- **Rational bracket for `Real.sqrt q`.** If `lo, hi ≥ 0` are rational with `lo² ≤ q ≤ hi²`,
then `lo ≤ √q ≤ hi`. Generalizes `GaussianIntervalMass.lean`'s `sqrtTwoPi_bounds`'s ad hoc
technique (there specialized to the one constant `√(2π)`) into a reusable lemma. -/
theorem ratSqrt_bounds {q lo hi : ℚ} (hlo0 : 0 ≤ lo) (hhi0 : 0 ≤ hi)
    (hloSq : lo ^ 2 ≤ q) (hqhi : q ≤ hi ^ 2) :
    (lo : ℝ) ≤ Real.sqrt (q : ℝ) ∧ Real.sqrt (q : ℝ) ≤ (hi : ℝ) := by
  have hlo0R : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo0
  have hhi0R : (0 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhi0
  have hloSqR : (lo : ℝ) ^ 2 ≤ (q : ℝ) := by exact_mod_cast hloSq
  have hqhiR : (q : ℝ) ≤ (hi : ℝ) ^ 2 := by exact_mod_cast hqhi
  refine ⟨?_, ?_⟩
  · calc (lo : ℝ) = Real.sqrt ((lo : ℝ) ^ 2) := (Real.sqrt_sq hlo0R).symm
      _ ≤ Real.sqrt (q : ℝ) := Real.sqrt_le_sqrt hloSqR
  · calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((hi : ℝ) ^ 2) := Real.sqrt_le_sqrt hqhiR
      _ = (hi : ℝ) := Real.sqrt_sq hhi0R

/-! ## Splitting the weighted-chi-square-1 event into its two `Z`-space halves -/

/-- **The chi-square-1 event, split by sign.** For `θ > 0`, `0 ≤ a < b`, the event
`θZ² ∈ [a, b)` splits into its positive half `[√(a/θ), √(b/θ))` and its negative mirror
`(-√(b/θ), -√(a/θ)]` — proved directly from `Real.sqrt`'s defining inequalities, with no general
"the standard Gaussian is symmetric" theorem invoked (`weightedChiSq1_cellMass_bounds` below
does not need one either: it bounds each half independently). -/
theorem chiSq_event_eq (θ a b : ℝ) (hθ : 0 < θ) (ha : 0 ≤ a) (hab : a < b) :
    {z : ℝ | θ * z ^ 2 ∈ Set.Ico a b}
      = Set.Ico (Real.sqrt (a / θ)) (Real.sqrt (b / θ))
        ∪ Set.Ioc (-Real.sqrt (b / θ)) (-Real.sqrt (a / θ)) := by
  have haθ : 0 ≤ a / θ := div_nonneg ha hθ.le
  have hbθ : 0 < b / θ := div_pos (by linarith) hθ
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_union, Set.mem_Ioc]
  have hiff1 : ∀ w : ℝ, a / θ ≤ w ^ 2 ↔ a ≤ θ * w ^ 2 := by
    intro w
    rw [div_le_iff₀ hθ]
    constructor <;> intro h <;> nlinarith
  have hiff2 : ∀ w : ℝ, w ^ 2 < b / θ ↔ θ * w ^ 2 < b := by
    intro w
    rw [lt_div_iff₀ hθ]
    constructor <;> intro h <;> nlinarith
  constructor
  · rintro ⟨h1, h2⟩
    have haz : a / θ ≤ z ^ 2 := (hiff1 z).mpr h1
    have hzb : z ^ 2 < b / θ := (hiff2 z).mpr h2
    rcases le_total 0 z with hz | hz
    · left
      exact ⟨(Real.sqrt_le_left hz).mpr haz, (Real.lt_sqrt hz).mpr hzb⟩
    · right
      have hnz : 0 ≤ -z := by linarith
      have haz' : a / θ ≤ (-z) ^ 2 := by rw [neg_sq]; exact haz
      have hzb' : (-z) ^ 2 < b / θ := by rw [neg_sq]; exact hzb
      exact ⟨by linarith [(Real.lt_sqrt hnz).mpr hzb'],
        by linarith [(Real.sqrt_le_left hnz).mpr haz']⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hz : 0 ≤ z := le_trans (Real.sqrt_nonneg _) h1
      have haz : a / θ ≤ z ^ 2 := (Real.sqrt_le_left hz).mp h1
      have hzb : z ^ 2 < b / θ := (Real.lt_sqrt hz).mp h2
      exact ⟨(hiff1 z).mp haz, (hiff2 z).mp hzb⟩
    · have hnz : 0 ≤ -z := by linarith [Real.sqrt_nonneg (a / θ)]
      have haz' : a / θ ≤ (-z) ^ 2 := (Real.sqrt_le_left hnz).mp (by linarith)
      have hzb' : (-z) ^ 2 < b / θ := (Real.lt_sqrt hnz).mp (by linarith)
      have haz : a / θ ≤ z ^ 2 := by rw [neg_sq] at haz'; exact haz'
      have hzb : z ^ 2 < b / θ := by rw [neg_sq] at hzb'; exact hzb'
      exact ⟨(hiff1 z).mp haz, (hiff2 z).mp hzb⟩

/-! ## `gaussianReal 0 1` has no atoms -/

/-- **`gaussianReal 0 1` has no atoms.** It is `volume.withDensity` of a density
(`gaussianReal_of_var_ne_zero`), and `volume` itself has no atoms (`Real.volume_singleton`);
integrating any density over a Lebesgue-null set gives `0`. -/
instance gaussianReal_nullSingletonClass : NullSingletonClass (gaussianReal 0 1) where
  measure_singleton x := by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    rw [withDensity_apply' _ {x}]
    rw [MeasureTheory.Measure.restrict_singleton]
    simp

/-- **Additivity across an at-most-single-point overlap.** `gaussianReal 0 1`'s mass of a union
`A ∪ B` is the sum of the two masses whenever `A ∩ B` contains at most one point — weaker than
requiring true disjointness (which the positive/negative chi-square-1 halves do *not* satisfy
exactly, since both can contain `z = 0` when `a = 0`), but sufficient since single points are
null (`gaussianReal_nullSingletonClass`). Via the general inclusion-exclusion identity
`measure_union_add_inter`. -/
theorem measureReal_union_disjoint_pt (A B : Set ℝ) (hB : MeasurableSet B)
    (hAB : A ∩ B ⊆ {(0 : ℝ)}) :
    (gaussianReal 0 1).real (A ∪ B) = (gaussianReal 0 1).real A + (gaussianReal 0 1).real B := by
  have hinter : (gaussianReal 0 1) (A ∩ B) = 0 :=
    measure_mono_null hAB (measure_singleton 0)
  have hkey := measure_union_add_inter (μ := gaussianReal 0 1) A hB
  rw [hinter, add_zero] at hkey
  unfold MeasureTheory.Measure.real
  rw [hkey, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

/-! ## The main connector -/

/-- **Certified cell-mass bracket for a single weighted-chi-square-1 cell.** For `Y = θ Z²`
(`Z` standard normal, `θ > 0`), certifies `P(Y ∈ [a, b))` via rational sqrt-brackets on the two
cut points `√(a/θ)`, `√(b/θ)` (`loLo ≤ √(a/θ) ≤ loHi`, `hiLo ≤ √(b/θ) ≤ hiHi`, via `ratSqrt_bounds`'s
hypotheses), feeding the narrow (inner) and wide (outer) rational sub-intervals — for *both* the
positive piece and its mirror negative piece — into `WeightedChiSquareBoxTail.lean`'s
`cellMass_sound`, then adding the two independently-bounded pieces (`measureReal_union_disjoint_pt`
+ `chiSq_event_eq`; no symmetry argument needed anywhere). -/
theorem weightedChiSq1_cellMass_bounds (θ a b : ℚ) (hθ : 0 < θ) (ha : 0 ≤ a) (hab : a < b)
    (loLo loHi hiLo hiHi : ℚ)
    (hloLo0 : 0 ≤ loLo) (hloHi0 : 0 ≤ loHi) (hhiLo0 : 0 ≤ hiLo) (hhiHi0 : 0 ≤ hiHi)
    (hloLoSq : loLo ^ 2 ≤ a / θ) (hloHiSq : a / θ ≤ loHi ^ 2)
    (hhiLoSq : hiLo ^ 2 ≤ b / θ) (hhiHiSq : b / θ ≤ hiHi ^ 2)
    (hnarrow : loHi ≤ hiLo) (hwide : loLo ≤ hiHi)
    (k n1 n2 : ℕ) (hn1 : 0 < n1) (hn2 : 0 < n2)
    (hk1 : (densityQBounds loHi hiLo).2 / (2 ^ k : ℕ) ≤ 1)
    (hk2 : (densityQBounds loLo hiHi).2 / (2 ^ k : ℕ) ≤ 1)
    (hk1' : (densityQBounds (-hiLo) (-loHi)).2 / (2 ^ k : ℕ) ≤ 1)
    (hk2' : (densityQBounds (-hiHi) (-loLo)).2 / (2 ^ k : ℕ) ≤ 1) :
    (((densityBoundsOnInterval loHi hiLo k n1).1 * (hiLo - loHi)
        + (densityBoundsOnInterval (-hiLo) (-loHi) k n1).1 * (hiLo - loHi) : ℚ) : ℝ)
      ≤ (gaussianReal 0 1).real {z : ℝ | (θ : ℝ) * z ^ 2 ∈ Set.Ico (a : ℝ) (b : ℝ)}
    ∧ (gaussianReal 0 1).real {z : ℝ | (θ : ℝ) * z ^ 2 ∈ Set.Ico (a : ℝ) (b : ℝ)}
      ≤ (((densityBoundsOnInterval loLo hiHi k n2).2 * (hiHi - loLo)
        + (densityBoundsOnInterval (-hiHi) (-loLo) k n2).2 * (hiHi - loLo) : ℚ) : ℝ) := by
  have hθR : (0 : ℝ) < (θ : ℝ) := by exact_mod_cast hθ
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  rw [chiSq_event_eq (θ : ℝ) (a : ℝ) (b : ℝ) hθR haR habR]
  set sLo := Real.sqrt ((a : ℝ) / (θ : ℝ)) with hsLodef
  set sHi := Real.sqrt ((b : ℝ) / (θ : ℝ)) with hsHidef
  have hbndLo : (loLo : ℝ) ≤ sLo ∧ sLo ≤ (loHi : ℝ) := by
    have := ratSqrt_bounds hloLo0 hloHi0 hloLoSq hloHiSq
    rwa [show ((a / θ : ℚ) : ℝ) = (a : ℝ) / (θ : ℝ) from by push_cast; ring] at this
  have hbndHi : (hiLo : ℝ) ≤ sHi ∧ sHi ≤ (hiHi : ℝ) := by
    have := ratSqrt_bounds hhiLo0 hhiHi0 hhiLoSq hhiHiSq
    rwa [show ((b / θ : ℚ) : ℝ) = (b : ℝ) / (θ : ℝ) from by push_cast; ring] at this
  have hposSub : Set.Ioc (loHi : ℝ) (hiLo : ℝ) ⊆ Set.Ioc sLo sHi :=
    Set.Ioc_subset_Ioc hbndLo.2 hbndHi.1
  have hposSup : Set.Ioc sLo sHi ⊆ Set.Ioc (loLo : ℝ) (hiHi : ℝ) :=
    Set.Ioc_subset_Ioc hbndLo.1 hbndHi.2
  have hnegSub : Set.Ioc (-(hiLo : ℝ)) (-(loHi : ℝ)) ⊆ Set.Ioc (-sHi) (-sLo) :=
    Set.Ioc_subset_Ioc (by linarith [hbndHi.1]) (by linarith [hbndLo.2])
  have hnegSup : Set.Ioc (-sHi) (-sLo) ⊆ Set.Ioc (-(hiHi : ℝ)) (-(loLo : ℝ)) :=
    Set.Ioc_subset_Ioc (by linarith [hbndHi.2]) (by linarith [hbndLo.1])
  have hsplit : (gaussianReal 0 1).real (Set.Ico sLo sHi ∪ Set.Ioc (-sHi) (-sLo))
      = (gaussianReal 0 1).real (Set.Ico sLo sHi)
        + (gaussianReal 0 1).real (Set.Ioc (-sHi) (-sLo)) := by
    apply measureReal_union_disjoint_pt _ _ measurableSet_Ioc
    intro x hx
    obtain ⟨⟨hx1, _⟩, ⟨_, hx4⟩⟩ := hx
    have h1 : sLo ≤ 0 := by linarith
    have h2 : 0 ≤ sLo := hsLodef ▸ Real.sqrt_nonneg _
    have : sLo = 0 := le_antisymm h1 h2
    simp only [Set.mem_singleton_iff]
    linarith [hx1, this]
  have hIcoIoc : (gaussianReal 0 1).real (Set.Ico sLo sHi)
      = (gaussianReal 0 1).real (Set.Ioc sLo sHi) := by
    unfold MeasureTheory.Measure.real
    congr 1
    exact measure_congr Ico_ae_eq_Ioc
  rw [hsplit, hIcoIoc]
  have hposBound := cellMass_sound loHi hiLo hnarrow k n1 hn1 hk1
  have hposBoundWide := cellMass_sound loLo hiHi hwide k n2 hn2 hk2
  have hnegNarrowOrder : -hiLo ≤ -loHi := by linarith
  have hnegWideOrder : -hiHi ≤ -loLo := by linarith
  have hnegBound := cellMass_sound (-hiLo) (-loHi) hnegNarrowOrder k n1 hn1 hk1'
  have hnegBoundWide := cellMass_sound (-hiHi) (-loLo) hnegWideOrder k n2 hn2 hk2'
  have hposMono1 : (gaussianReal 0 1).real (Set.Ioc (loHi : ℝ) (hiLo : ℝ))
      ≤ (gaussianReal 0 1).real (Set.Ioc sLo sHi) :=
    measureReal_mono hposSub (measure_ne_top _ _)
  have hposMono2 : (gaussianReal 0 1).real (Set.Ioc sLo sHi)
      ≤ (gaussianReal 0 1).real (Set.Ioc (loLo : ℝ) (hiHi : ℝ)) :=
    measureReal_mono hposSup (measure_ne_top _ _)
  have hnegMono1 : (gaussianReal 0 1).real (Set.Ioc (-(hiLo : ℝ)) (-(loHi : ℝ)))
      ≤ (gaussianReal 0 1).real (Set.Ioc (-sHi) (-sLo)) :=
    measureReal_mono hnegSub (measure_ne_top _ _)
  have hnegMono2 : (gaussianReal 0 1).real (Set.Ioc (-sHi) (-sLo))
      ≤ (gaussianReal 0 1).real (Set.Ioc (-(hiHi : ℝ)) (-(loLo : ℝ))) :=
    measureReal_mono hnegSup (measure_ne_top _ _)
  have hcast1 : ((-(hiLo : ℚ) : ℚ) : ℝ) = -(hiLo : ℝ) := by push_cast; ring
  have hcast2 : ((-(loHi : ℚ) : ℚ) : ℝ) = -(loHi : ℝ) := by push_cast; ring
  have hcast3 : ((-(hiHi : ℚ) : ℚ) : ℝ) = -(hiHi : ℝ) := by push_cast; ring
  have hcast4 : ((-(loLo : ℚ) : ℚ) : ℝ) = -(loLo : ℝ) := by push_cast; ring
  rw [← hcast1, ← hcast2] at hnegMono1
  rw [← hcast3, ← hcast4] at hnegMono2
  refine ⟨?_, ?_⟩
  · push_cast
    have h1 := hposBound.1
    have h2 := hnegBound.1
    rw [hcast1, hcast2] at h2 hnegMono1
    linarith [hposMono1, hnegMono1, h1, h2]
  · push_cast
    have h1 := hposBoundWide.2
    have h2 := hnegBoundWide.2
    rw [hcast3, hcast4] at h2 hnegMono2
    linarith [hposMono2, hnegMono2, h1, h2]

/-! ## Cell-mass bracket for an irrational weight (item 12.21c, step 3)

The d = 2 pilot's twelve positive eigenvalues are irrational (roots of the degree-32
characteristic polynomial), so `weightedChiSq1_cellMass_bounds` above — which is stated for a
*rational* weight `θ` — cannot be applied with `θ = λ_j` directly. But the eigenvalue is
already enclosed by a rational bracket `[λ_lo, λ_hi]` (item 12.21c step 2, `λ_lo ≤ λ ≤ λ_hi`),
and the cell mass `M(λ) = P(λ Z² ∈ [a, b)) = P(Z² ∈ [a/λ, b/λ))` is bounded, *uniformly over
the whole bracket*, by **interval containment** — no monotonicity of `M` in `λ` is needed.

The key observation: as `λ` ranges over `[λ_lo, λ_hi]`, the cut point `√(a/λ)` ranges over
`[√(a/λ_hi), √(a/λ_lo)]` (because `a ≥ 0` makes `a/λ` decreasing in `λ`, and `√` is
increasing), and similarly `√(b/λ)` ranges over `[√(b/λ_hi), √(b/λ_lo)]`. So a single pair
of rational brackets
  `loLo ≤ √(a/λ_hi)`  (below the minimum of `√(a/λ)`)  and  `√(a/λ_lo) ≤ loHi`  (above its
maximum)
covers `√(a/λ)` for **every** `λ ∈ [λ_lo, λ_hi]` — and likewise `hiLo ≤ √(b/λ_hi)`,
`√(b/λ_lo) ≤ hiHi` cover `√(b/λ)`. Feeding these four extrema-brackets into the same
inner/outer interval-containment argument as `weightedChiSq1_cellMass_bounds` then yields a
certified rational bracket on `P(λ Z² ∈ [a, b))` valid for the irrational `λ` itself. The
seven hundred sixty-eight per-cell instantiations (twelve eigenvalues × sixty-four cells)
reduce to supplying the four rational `√`-extrema per cell — a numeric-generation job that
lives outside Lean, exactly as the rational `√`-brackets themselves do for
`weightedChiSq1_cellMass_bounds`. -/

/-- **Certified cell-mass bracket for a single weighted-χ²₁ cell with an *irrational* weight.**
For `Y = λ Z²` (`Z` standard normal, `λ > 0` real — in the pilot, an irrational eigenvalue
enclosed by the rational bracket `[λ_lo, λ_hi]`), this certifies `P(Y ∈ [a, b))` via rational
sqrt-brackets on the *extrema* of the two cut points over `λ ∈ [λ_lo, λ_hi]`:
`loLo ≤ √(a/λ_hi)`, `√(a/λ_lo) ≤ loHi`, `hiLo ≤ √(b/λ_hi)`, `√(b/λ_lo) ≤ hiHi`. Because
`√(a/λ)` ranges over `[√(a/λ_hi), √(a/λ_lo)]` and `√(b/λ)` over `[√(b/λ_hi), √(b/λ_lo)]`, these
four brackets cover the cut points for every `λ` in the eigenvalue bracket, and the same
inner/outer interval-containment + independent-half summation as
`weightedChiSq1_cellMass_bounds` gives the certified `[pLo, pHi]` bracket — with **no
monotonicity of the cell mass in `λ` required** (interval containment alone). This is the
item-12.21c step-3 mechanism: it lets the per-cell mass brackets be certified for the
irrational pilot eigenvalues, not merely for rational surrogate weights. -/
theorem weightedChiSq1_cellMass_bounds_lambdaBracket
    (w wLo wHi : ℝ) (a b : ℚ)
    (hwlo : 0 < wLo) (hwhi : wLo ≤ wHi) (hw : wLo ≤ w ∧ w ≤ wHi)
    (ha : 0 ≤ a) (hab : a < b)
    (loLo loHi hiLo hiHi : ℚ)
    (hloLo0 : 0 ≤ loLo) (hloHi0 : 0 ≤ loHi) (hhiLo0 : 0 ≤ hiLo) (hhiHi0 : 0 ≤ hiHi)
    (hloLoSq : ((loLo : ℝ)) ^ 2 ≤ (a : ℝ) / wHi)
    (hloHiSq : (a : ℝ) / wLo ≤ ((loHi : ℝ)) ^ 2)
    (hhiLoSq : ((hiLo : ℝ)) ^ 2 ≤ (b : ℝ) / wHi)
    (hhiHiSq : (b : ℝ) / wLo ≤ ((hiHi : ℝ)) ^ 2)
    (hnarrow : loHi ≤ hiLo) (hwide : loLo ≤ hiHi)
    (k n1 n2 : ℕ) (hn1 : 0 < n1) (hn2 : 0 < n2)
    (hk1 : (densityQBounds loHi hiLo).2 / (2 ^ k : ℕ) ≤ 1)
    (hk2 : (densityQBounds loLo hiHi).2 / (2 ^ k : ℕ) ≤ 1)
    (hk1' : (densityQBounds (-hiLo) (-loHi)).2 / (2 ^ k : ℕ) ≤ 1)
    (hk2' : (densityQBounds (-hiHi) (-loLo)).2 / (2 ^ k : ℕ) ≤ 1) :
    (((densityBoundsOnInterval loHi hiLo k n1).1 * (hiLo - loHi)
        + (densityBoundsOnInterval (-hiLo) (-loHi) k n1).1 * (hiLo - loHi) : ℚ) : ℝ)
      ≤ (gaussianReal 0 1).real {z : ℝ | w * z ^ 2 ∈ Set.Ico (a : ℝ) (b : ℝ)}
    ∧ (gaussianReal 0 1).real {z : ℝ | w * z ^ 2 ∈ Set.Ico (a : ℝ) (b : ℝ)}
      ≤ (((densityBoundsOnInterval loLo hiHi k n2).2 * (hiHi - loLo)
        + (densityBoundsOnInterval (-hiHi) (-loLo) k n2).2 * (hiHi - loLo) : ℚ) : ℝ) := by
  have hwR : (0 : ℝ) < w := lt_of_lt_of_le hwlo hw.1
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hbR : (0 : ℝ) ≤ (b : ℝ) := haR.trans habR.le
  have hloLo0R : (0 : ℝ) ≤ (loLo : ℝ) := by exact_mod_cast hloLo0
  have hloHi0R : (0 : ℝ) ≤ (loHi : ℝ) := by exact_mod_cast hloHi0
  have hhiLo0R : (0 : ℝ) ≤ (hiLo : ℝ) := by exact_mod_cast hhiLo0
  have hhiHi0R : (0 : ℝ) ≤ (hiHi : ℝ) := by exact_mod_cast hhiHi0
  rw [chiSq_event_eq w (a : ℝ) (b : ℝ) hwR haR habR]
  set sLo := Real.sqrt ((a : ℝ) / w) with hsLodef
  set sHi := Real.sqrt ((b : ℝ) / w) with hsHidef
  -- `√(a/w)` ranges over `[√(a/wHi), √(a/wLo)]` as `w ∈ [wLo, wHi]` (a ≥ 0 ⇒ a/w decreasing);
  -- the rational brackets `loLo, loHi` cover the two extrema, hence bound `sLo` for all such w.
  have hawHi_le : (a : ℝ) / wHi ≤ (a : ℝ) / w :=
    div_le_div_of_nonneg_left haR hwR hw.2
  have haw_le_wLo : (a : ℝ) / w ≤ (a : ℝ) / wLo :=
    div_le_div_of_nonneg_left haR hwlo hw.1
  have hbndLo : (loLo : ℝ) ≤ sLo ∧ sLo ≤ (loHi : ℝ) := by
    refine ⟨?_, ?_⟩
    · calc (loLo : ℝ) = Real.sqrt ((loLo : ℝ) ^ 2) := (Real.sqrt_sq hloLo0R).symm
        _ ≤ Real.sqrt ((a : ℝ) / wHi) := Real.sqrt_le_sqrt hloLoSq
        _ ≤ Real.sqrt ((a : ℝ) / w) := Real.sqrt_le_sqrt hawHi_le
        _ = sLo := rfl
    · calc sLo = Real.sqrt ((a : ℝ) / w) := rfl
        _ ≤ Real.sqrt ((a : ℝ) / wLo) := Real.sqrt_le_sqrt haw_le_wLo
        _ ≤ (loHi : ℝ) := by
          have h := Real.sqrt_le_sqrt hloHiSq
          rwa [Real.sqrt_sq hloHi0R] at h
  have hbwHi_le : (b : ℝ) / wHi ≤ (b : ℝ) / w :=
    div_le_div_of_nonneg_left hbR hwR hw.2
  have hbw_le_wLo : (b : ℝ) / w ≤ (b : ℝ) / wLo :=
    div_le_div_of_nonneg_left hbR hwlo hw.1
  have hbndHi : (hiLo : ℝ) ≤ sHi ∧ sHi ≤ (hiHi : ℝ) := by
    refine ⟨?_, ?_⟩
    · calc (hiLo : ℝ) = Real.sqrt ((hiLo : ℝ) ^ 2) := (Real.sqrt_sq hhiLo0R).symm
        _ ≤ Real.sqrt ((b : ℝ) / wHi) := Real.sqrt_le_sqrt hhiLoSq
        _ ≤ Real.sqrt ((b : ℝ) / w) := Real.sqrt_le_sqrt hbwHi_le
        _ = sHi := rfl
    · calc sHi = Real.sqrt ((b : ℝ) / w) := rfl
        _ ≤ Real.sqrt ((b : ℝ) / wLo) := Real.sqrt_le_sqrt hbw_le_wLo
        _ ≤ (hiHi : ℝ) := by
          have h := Real.sqrt_le_sqrt hhiHiSq
          rwa [Real.sqrt_sq hhiHi0R] at h
  have hposSub : Set.Ioc (loHi : ℝ) (hiLo : ℝ) ⊆ Set.Ioc sLo sHi :=
    Set.Ioc_subset_Ioc hbndLo.2 hbndHi.1
  have hposSup : Set.Ioc sLo sHi ⊆ Set.Ioc (loLo : ℝ) (hiHi : ℝ) :=
    Set.Ioc_subset_Ioc hbndLo.1 hbndHi.2
  have hnegSub : Set.Ioc (-(hiLo : ℝ)) (-(loHi : ℝ)) ⊆ Set.Ioc (-sHi) (-sLo) :=
    Set.Ioc_subset_Ioc (by linarith [hbndHi.1]) (by linarith [hbndLo.2])
  have hnegSup : Set.Ioc (-sHi) (-sLo) ⊆ Set.Ioc (-(hiHi : ℝ)) (-(loLo : ℝ)) :=
    Set.Ioc_subset_Ioc (by linarith [hbndHi.2]) (by linarith [hbndLo.1])
  have hsplit : (gaussianReal 0 1).real (Set.Ico sLo sHi ∪ Set.Ioc (-sHi) (-sLo))
      = (gaussianReal 0 1).real (Set.Ico sLo sHi)
        + (gaussianReal 0 1).real (Set.Ioc (-sHi) (-sLo)) := by
    apply measureReal_union_disjoint_pt _ _ measurableSet_Ioc
    intro x hx
    obtain ⟨⟨hx1, _⟩, ⟨_, hx4⟩⟩ := hx
    have h1 : sLo ≤ 0 := by linarith
    have h2 : 0 ≤ sLo := hsLodef ▸ Real.sqrt_nonneg _
    have : sLo = 0 := le_antisymm h1 h2
    simp only [Set.mem_singleton_iff]
    linarith [hx1, this]
  have hIcoIoc : (gaussianReal 0 1).real (Set.Ico sLo sHi)
      = (gaussianReal 0 1).real (Set.Ioc sLo sHi) := by
    unfold MeasureTheory.Measure.real
    congr 1
    exact measure_congr Ico_ae_eq_Ioc
  rw [hsplit, hIcoIoc]
  have hposBound := cellMass_sound loHi hiLo hnarrow k n1 hn1 hk1
  have hposBoundWide := cellMass_sound loLo hiHi hwide k n2 hn2 hk2
  have hnegNarrowOrder : -hiLo ≤ -loHi := by linarith
  have hnegWideOrder : -hiHi ≤ -loLo := by linarith
  have hnegBound := cellMass_sound (-hiLo) (-loHi) hnegNarrowOrder k n1 hn1 hk1'
  have hnegBoundWide := cellMass_sound (-hiHi) (-loLo) hnegWideOrder k n2 hn2 hk2'
  have hposMono1 : (gaussianReal 0 1).real (Set.Ioc (loHi : ℝ) (hiLo : ℝ))
      ≤ (gaussianReal 0 1).real (Set.Ioc sLo sHi) :=
    measureReal_mono hposSub (measure_ne_top _ _)
  have hposMono2 : (gaussianReal 0 1).real (Set.Ioc sLo sHi)
      ≤ (gaussianReal 0 1).real (Set.Ioc (loLo : ℝ) (hiHi : ℝ)) :=
    measureReal_mono hposSup (measure_ne_top _ _)
  have hnegMono1 : (gaussianReal 0 1).real (Set.Ioc (-(hiLo : ℝ)) (-(loHi : ℝ)))
      ≤ (gaussianReal 0 1).real (Set.Ioc (-sHi) (-sLo)) :=
    measureReal_mono hnegSub (measure_ne_top _ _)
  have hnegMono2 : (gaussianReal 0 1).real (Set.Ioc (-sHi) (-sLo))
      ≤ (gaussianReal 0 1).real (Set.Ioc (-(hiHi : ℝ)) (-(loLo : ℝ))) :=
    measureReal_mono hnegSup (measure_ne_top _ _)
  have hcast1 : ((-(hiLo : ℚ) : ℚ) : ℝ) = -(hiLo : ℝ) := by push_cast; ring
  have hcast2 : ((-(loHi : ℚ) : ℚ) : ℝ) = -(loHi : ℝ) := by push_cast; ring
  have hcast3 : ((-(hiHi : ℚ) : ℚ) : ℝ) = -(hiHi : ℝ) := by push_cast; ring
  have hcast4 : ((-(loLo : ℚ) : ℚ) : ℝ) = -(loLo : ℝ) := by push_cast; ring
  rw [← hcast1, ← hcast2] at hnegMono1
  rw [← hcast3, ← hcast4] at hnegMono2
  refine ⟨?_, ?_⟩
  · push_cast
    have h1 := hposBound.1
    have h2 := hnegBound.1
    rw [hcast1, hcast2] at h2 hnegMono1
    linarith [hposMono1, hnegMono1, h1, h2]
  · push_cast
    have h1 := hposBoundWide.2
    have h2 := hnegBoundWide.2
    rw [hcast3, hcast4] at h2 hnegMono2
    linarith [hposMono2, hnegMono2, h1, h2]

end SteinGate
