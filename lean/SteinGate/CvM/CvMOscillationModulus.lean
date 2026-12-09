/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The free oscillation modulus of `cvmProcessRel`

`OPEN_OBLIGATIONS.md` Obligation #11's tightness-in-`ℓ∞(I_d)` step needs the
**uniform oscillation** of the empirical process to vanish — the quantity
`ω ↦ sup_{cvmDist j j' < δ} |X_n(j) ω - X_n(j') ω|` (van der Vaart & Wellner
1996, condition 2.1.8). This file defines the modulus, proves its
boundedness, defines the countable rational-corner pair sup, proves its
measurability (via `Measurable.iSup` over a countable `Subtype`), and proves
the trivial lower bound (rational ⊆ continuum).

The choice of formulation (the **free** oscillation modulus, not the diagonal
residual) is the recommendation of the `reasoning_traces/tightness_*`
Co-Scientist pipeline recorded in `OPEN_OBLIGATIONS.md`.

**Honest scope statement.** This file establishes:
- ✔ The modulus definition and its `4√n` boundedness.
- ✔ The countable `RatCvMIndex d` type and `cvmRatPoint` conversion.
- ✔ The rational-corner pair sup `cvmRatPairSup` and its measurability.
- ✔ The trivial lower bound `cvmRatPairSup ≤ cvmOscillationModulus`.
- ✔ **The exact equality `cvmOscillationModulus l0 δ = cvmRatPairSup l0 δ`** (same `δ`, no
  enlargement) — proved via `exists_ratPoint_cvmProcessRel_dist_approx` (a rational
  approximation carrying *both* a process-value cushion and a `cvmDist` cushion from the
  *same* rational point) plus the `cvmDist` triangle inequality, combined with the already-
  proved trivial lower bound. **This corrects an earlier remark in this file** (removed
  below) that guessed the same-`δ` equality was "likely false" — it isn't: since the proof
  works pair-by-pair (each continuum pair gets its own approximation quality `η`, chosen
  from *its own* slack `δ - cvmDist j j' > 0`), no uniform cushion or radius enlargement is
  ever needed, and no cross-corner `cvmDist` lower bound is needed either — the
  corner-preserving rational lift only ever needs same-corner Lipschitz control. The
  enlarged-radius statement (`δ' > δ`) is now a two-line corollary via `cvmRatPairSup`
  monotonicity, kept for backward reference.
- ✔ **`AEMeasurable` of the continuum modulus** w.r.t. `cvmSampleMeasure d n` (the
  codebase's canonical iid-`cvmP d` sample measure) — an immediate consequence of the exact
  equality plus `cvmRatPairSup_measurable`, since `cvmSampleMeasure` gives full mass to the
  unit cube (where the equality holds). Genuine (unconditional) `Measurable` is not claimed:
  the equality itself needs `hω`, which cannot hold for every `ω : Fin n → (Fin d → ℝ)`
  unconditionally (see git history for the abandoned `Measurable` attempt) — `AEMeasurable`
  is what integration (`E[modulus] → 0`) actually needs downstream, matching how this
  directory already uses `AEMeasurable` pervasively rather than unconditional `Measurable`.

The `E[modulus] → 0` rate is downstream of the `AEMeasurable` fact above.

**Honest rate statement:** the rate `E[modulus] → 0` is a δ → 0 limit, with
no `|F|^{-1/54}` / `|F|^{-1/72}` figure.
-/

import Mathlib
import SteinGate.CvM.CvMIndexMetric
import SteinGate.CvM.CvMBernsteinIncrement
import SteinGate.CvM.CvMRationalMatch
import SteinGate.CvM.CvMRationalApprox
import SteinGate.CvM.CvMIndexLipschitz

open SteinGate

namespace SteinGate

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-! ## The free oscillation modulus -/

/-- **The free oscillation modulus**: sup of `|X_n(j) ω - X_n(j') ω|` over
all pairs `j, j'` with `cvmDist j j' < δ`. -/
noncomputable def cvmOscillationModulus {d n : ℕ} (l0 : CvMIndex d) (δ : ℝ) (_hδ : 0 ≤ δ)
    (ω : Fin n → (Fin d → ℝ)) : ℝ :=
  sSup {x : ℝ | ∃ j j' : CvMIndex d, ∃ _hj : cvmDist j j' < δ,
    x = |cvmProcessRel l0 n j ω - cvmProcessRel l0 n j' ω|}

/-- **Boundedness by `4√n`.** Each `|X_j - X_{j'}|` is at most `4√n`. -/
theorem cvmOscillationModulus_bddAbove {d n : ℕ} (l0 : CvMIndex d) (δ : ℝ) (_hδ : 0 ≤ δ)
    (ω : Fin n → (Fin d → ℝ)) :
    BddAbove {x : ℝ | ∃ j j' : CvMIndex d, ∃ _hj : cvmDist j j' < δ,
      x = |cvmProcessRel l0 n j ω - cvmProcessRel l0 n j' ω|} := by
  refine ⟨4 * (n : ℝ).sqrt, ?_⟩
  rintro _ ⟨j, j', _hj, rfl⟩
  have hj : |cvmProcessRel l0 n j ω| ≤ 2 * (n : ℝ).sqrt := by
    have hmem := Set.mem_Icc.mp (cvmProcessRel_bounded l0 n j ω)
    rw [abs_le]; exact ⟨hmem.1, hmem.2⟩
  have hj' : |cvmProcessRel l0 n j' ω| ≤ 2 * (n : ℝ).sqrt := by
    have hmem := Set.mem_Icc.mp (cvmProcessRel_bounded l0 n j' ω)
    rw [abs_le]; exact ⟨hmem.1, hmem.2⟩
  have h3 : |cvmProcessRel l0 n j ω - cvmProcessRel l0 n j' ω|
      ≤ |cvmProcessRel l0 n j ω| + |cvmProcessRel l0 n j' ω| := by
    have := abs_add_le (cvmProcessRel l0 n j ω) (-cvmProcessRel l0 n j' ω)
    simpa [sub_eq_add_neg] using this
  calc |cvmProcessRel l0 n j ω - cvmProcessRel l0 n j' ω|
      ≤ |cvmProcessRel l0 n j ω| + |cvmProcessRel l0 n j' ω| := h3
    _ ≤ 2 * (n : ℝ).sqrt + 2 * (n : ℝ).sqrt := by gcongr
    _ = 4 * (n : ℝ).sqrt := by ring

/-! ## The countable dense index set -/

/-- **The rational-corner index type**: `Corner d × {q : Fin d → ℚ // q ∈ [0,1]^d}`.
Countable (corners Fintype, rationals Countable). -/
abbrev RatCvMIndex (d : ℕ) : Type :=
  Corner d × {q : Fin d → ℚ // ∀ k, (q k : ℝ) ∈ Set.Icc (0:ℝ) 1}

/-- **Convert a `RatCvMIndex d` to a `CvMIndex d`.** -/
noncomputable def cvmRatPoint {d : ℕ} (r : RatCvMIndex d) : CvMIndex d :=
  (r.1, ratPoint r.2.1 r.2.2)

/-! ## The rational-corner pair sup and its measurability -/

/-- **The rational-corner pair sup**: sup of `|X_n(r) ω - X_n(r') ω|` over
rational-corner pairs `r, r'` with `cvmDist (cvmRatPoint r) (cvmRatPoint r') < δ`.
This is the **countable** version of the continuum modulus. Defined directly
as an `iSup` over the `Subtype` (countable), so measurability is immediate. -/
noncomputable def cvmRatPairSup {d n : ℕ} (l0 : CvMIndex d) (δ : ℝ) (_hδ : 0 ≤ δ)
    (ω : Fin n → (Fin d → ℝ)) : ℝ :=
  ⨆ p : {p : RatCvMIndex d × RatCvMIndex d //
      cvmDist (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).1)
        (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).2) < δ},
    |cvmProcessRel l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).1) ω
      - cvmProcessRel l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).2) ω|

/-- **Boundedness of the rational-corner pair sup by `4√n`.** -/
theorem cvmRatPairSup_bddAbove {d n : ℕ} (l0 : CvMIndex d) (δ : ℝ) (_hδ : 0 ≤ δ)
    (ω : Fin n → (Fin d → ℝ)) :
    BddAbove (Set.range (fun p : {p : RatCvMIndex d × RatCvMIndex d //
      cvmDist (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).1)
        (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).2) < δ} =>
      |cvmProcessRel l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).1) ω
        - cvmProcessRel l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).2) ω|)) := by
  refine ⟨4 * (n : ℝ).sqrt, ?_⟩
  rintro _ ⟨p, rfl⟩
  have hr : |cvmProcessRel l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).1) ω|
      ≤ 2 * (n : ℝ).sqrt := by
    have hmem := Set.mem_Icc.mp
      (cvmProcessRel_bounded l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).1) ω)
    rw [abs_le]; exact ⟨hmem.1, hmem.2⟩
  have hr' : |cvmProcessRel l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).2) ω|
      ≤ 2 * (n : ℝ).sqrt := by
    have hmem := Set.mem_Icc.mp
      (cvmProcessRel_bounded l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).2) ω)
    rw [abs_le]; exact ⟨hmem.1, hmem.2⟩
  have h3 : |cvmProcessRel l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).1) ω
        - cvmProcessRel l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).2) ω|
      ≤ |cvmProcessRel l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).1) ω|
        + |cvmProcessRel l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).2) ω| := by
    have := abs_add_le
      (cvmProcessRel l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).1) ω)
      (-cvmProcessRel l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).2) ω)
    simpa [sub_eq_add_neg] using this
  calc |cvmProcessRel l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).1) ω
        - cvmProcessRel l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).2) ω|
      ≤ |cvmProcessRel l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).1) ω|
        + |cvmProcessRel l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).2) ω| := h3
    _ ≤ 2 * (n : ℝ).sqrt + 2 * (n : ℝ).sqrt := by gcongr
    _ = 4 * (n : ℝ).sqrt := by ring

/-- **The rational-corner pair sup is measurable in `ω`.**

The sup is rewritten as an `iSup` over the `Subtype`
`{p : RatCvMIndex d × RatCvMIndex d // cvmDist (cvmRatPoint p.1) (cvmRatPoint p.2) < δ}`
— a `Subtype` of a countable type, hence countable. Each summand is measurable
by `cvmProcessRel_meas` + arithmetic. `Measurable.iSup` gives the result. -/
theorem cvmRatPairSup_measurable {d n : ℕ} (l0 : CvMIndex d) (δ : ℝ) (hδ : 0 ≤ δ) :
    Measurable (fun ω : Fin n → (Fin d → ℝ) => cvmRatPairSup l0 δ hδ ω) := by
  unfold cvmRatPairSup
  exact Measurable.iSup (fun p =>
    (cvmProcessRel_meas l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).1)).sub
      (cvmProcessRel_meas l0 n (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).2)) |>.abs)

/-! ## The trivial lower bound: rational ⊆ continuum -/

/-- **The rational-corner pair sup is at most the continuum modulus.** Every
rational-corner pair is a continuum pair, so the rational-corner pair set is a
subset of the continuum pair set. The sup over a subset is at most the sup
over the whole set (when the whole set is bounded above). -/
theorem cvmRatPairSup_le_cvmOscillationModulus {d n : ℕ} (l0 : CvMIndex d) (δ : ℝ)
    (hδ : 0 ≤ δ) (ω : Fin n → (Fin d → ℝ)) :
    cvmRatPairSup l0 δ hδ ω ≤ cvmOscillationModulus l0 δ hδ ω := by
  -- Every rational-corner pair is a continuum pair, so each value in the
  -- rational-corner pair sup is also a value in the continuum modulus's set.
  unfold cvmRatPairSup cvmOscillationModulus
  by_cases hne : (∃ p : RatCvMIndex d × RatCvMIndex d,
      cvmDist (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).1)
        (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).2) < δ)
  · -- Nonempty: each element of the iSup is ≤ the continuum sSup.
    obtain ⟨p, hp⟩ := hne
    haveI : Nonempty {p : RatCvMIndex d × RatCvMIndex d //
        cvmDist (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).1)
          (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).2) < δ} :=
      ⟨⟨p, hp⟩⟩
    apply ciSup_le
    intro q
    apply le_csSup (cvmOscillationModulus_bddAbove l0 δ hδ ω)
    exact ⟨cvmRatPoint (q : RatCvMIndex d × RatCvMIndex d).1,
      cvmRatPoint (q : RatCvMIndex d × RatCvMIndex d).2, q.2, rfl⟩
  · -- Empty: the iSup over an empty type is 0 (by `Real.iSup_of_isEmpty`),
    -- and the continuum sSup is ≥ 0 (all values are |·| ≥ 0).
    have hI : IsEmpty {p : RatCvMIndex d × RatCvMIndex d //
        cvmDist (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).1)
          (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).2) < δ} :=
      ⟨fun p => absurd ⟨p.1, p.2⟩ hne⟩
    rw [Real.iSup_of_isEmpty]
    exact Real.sSup_nonneg (fun _ hx => by
      obtain ⟨j, j', _, rfl⟩ := hx; exact abs_nonneg _)

/-! ## The exact upper bound (the load-bearing lifting step)

An earlier pass through this file guessed the exact equality `cvmOscillationModulus l0 δ =
cvmRatPairSup l0 δ` at the *same* `δ` was likely **false** — reasoning that the rational
approximation could push a pair just outside the `δ`-ball while keeping the process values
close — and set out to prove a weaker **enlarged-radius** substitute instead (`δ' > δ`).
That worry doesn't survive contact with the actual proof: the rational-corner lifting is
done **pair-by-pair**, so each continuum pair `(j, j')` gets its own approximation quality
`η`, chosen from *its own* positive slack `δ - cvmDist j j' > 0` — there is no need for a
single `η` (or a radius enlargement) to work uniformly across all pairs at once. The same-`δ`
bound holds outright.
-/

/-- **The rational approximation, carrying both cushions from the same point.** Combines
`exists_ratPoint_close_matching_cornerLe`'s coordinatewise closeness with the process-value
bound `exists_ratPoint_cvmProcessRel_approx` derives from it — using the *same* rational
point `q` for both conclusions is essential: the enlarged-radius lifting below needs a
single `q` whose process value is close to `pt`'s *and* whose `cvmDist` from `(c,pt)` is
controlled, and two independent existentials would not guarantee the same witness. -/
theorem exists_ratPoint_cvmProcessRel_dist_approx {d n : ℕ} (l0 : CvMIndex d) (c : Corner d)
    (pt : Fin d → Set.Icc (0:ℝ) 1) (ω : Fin n → (Fin d → ℝ))
    (hω : ∀ i k, ω i k ∈ Set.Icc (0:ℝ) 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (q : Fin d → ℚ) (hq : ∀ k, (q k : ℝ) ∈ Set.Icc (0:ℝ) 1),
      |cvmProcessRel l0 n (c, ratPoint q hq) ω - cvmProcessRel l0 n (c, pt) ω|
        ≤ (n : ℝ).sqrt * d * δ
      ∧ cvmDist (c, ratPoint q hq) (c, pt) ≤ Real.sqrt (d * δ) := by
  obtain ⟨q, hq, hqmatch, hqclose⟩ := exists_ratPoint_close_matching_cornerLe c ω hω pt δ hδ
  refine ⟨q, hq, ?_, ?_⟩
  · have hind_eq : ∀ i, cvmInd (c, ratPoint q hq) (ω i) = cvmInd (c, pt) (ω i) := by
      intro i
      unfold cvmInd
      exact if_congr (hqmatch i) rfl rfl
    have hconst : ∀ i, cvmIncrement (c, ratPoint q hq) l0 (ω i) - cvmIncrement (c, pt) l0 (ω i)
        = cornerCdf c (fun k => (pt k : ℝ)) - cornerCdf c (fun k => ((ratPoint q hq) k : ℝ)) := by
      intro i
      unfold cvmIncrement CvMIndex.pt
      simp only
      rw [hind_eq i]
      ring
    have hcdf_bound :
        |cornerCdf c (fun k => (pt k : ℝ)) - cornerCdf c (fun k => ((ratPoint q hq) k : ℝ))|
        ≤ (d : ℝ) * δ := by
      refine (abs_cornerCdf_sub_cornerCdf_le c _ _ (fun k => (pt k).2) (fun k => hq k)).trans ?_
      calc ∑ k : Fin d, |(pt k : ℝ) - (q k : ℝ)| ≤ ∑ _k : Fin d, δ :=
            Finset.sum_le_sum (fun k _ => le_of_lt (hqclose k))
        _ = (d : ℝ) * δ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    unfold cvmProcessRel
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [abs_mul]
    calc |(n:ℝ)⁻¹.sqrt| * |(n:ℝ) * (cornerCdf c (fun k => (pt k : ℝ))
          - cornerCdf c (fun k => ((ratPoint q hq) k : ℝ)))|
        = (n:ℝ)⁻¹.sqrt * ((n:ℝ) * |cornerCdf c (fun k => (pt k : ℝ))
          - cornerCdf c (fun k => ((ratPoint q hq) k : ℝ))|) := by
          rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      _ ≤ (n:ℝ)⁻¹.sqrt * ((n:ℝ) * ((d:ℝ) * δ)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          apply mul_le_mul_of_nonneg_left hcdf_bound (Nat.cast_nonneg n)
      _ = (n:ℝ).sqrt * (d:ℝ) * δ := by
          rcases Nat.eq_zero_or_pos n with hn0 | hn0
          · simp [hn0]
          · have hnR : (0:ℝ) < n := by exact_mod_cast hn0
            have hkey : (n:ℝ)⁻¹.sqrt * (n:ℝ) = (n:ℝ).sqrt := by
              rw [Real.sqrt_inv, inv_mul_eq_div, eq_comm,
                eq_div_iff (ne_of_gt (Real.sqrt_pos.mpr hnR))]
              exact Real.mul_self_sqrt hnR.le
            calc (n:ℝ)⁻¹.sqrt * ((n:ℝ) * ((d:ℝ) * δ))
                = (n:ℝ)⁻¹.sqrt * (n:ℝ) * ((d:ℝ) * δ) := by ring
              _ = (n:ℝ).sqrt * ((d:ℝ) * δ) := by rw [hkey]
              _ = (n:ℝ).sqrt * (d:ℝ) * δ := by ring
  · refine (cvmDist_le_sqrt_sum_of_same_corner (⟨c, ratPoint q hq⟩ : CvMIndex d) ⟨c, pt⟩ rfl).trans ?_
    apply Real.sqrt_le_sqrt
    have hbound : ∀ k : Fin d,
        |CvMIndex.pt ((c, ratPoint q hq) : CvMIndex d) k
          - CvMIndex.pt ((c, pt) : CvMIndex d) k| ≤ δ := by
      intro k
      unfold CvMIndex.pt
      simp only
      rw [abs_sub_comm]
      exact le_of_lt (hqclose k)
    calc ∑ k : Fin d, |CvMIndex.pt ((c, ratPoint q hq) : CvMIndex d) k
          - CvMIndex.pt ((c, pt) : CvMIndex d) k|
        ≤ ∑ _k : Fin d, δ := Finset.sum_le_sum (fun k _ => hbound k)
      _ = (d:ℝ) * δ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-- **The exact upper bound.** For any `δ ≥ 0` with `δ > 0` needed only in the nonempty
branch (see proof), the continuum modulus at scale `δ` is at most the rational-corner pair
sup at the *same* scale `δ`.

**Proof.** For any continuum pair `(j, j')` with `cvmDist j j' < δ` and any `ε > 0`,
rationalize each slot (via `exists_ratPoint_cvmProcessRel_dist_approx`, using the same
approximation quality `η` for both) to get `r₁ = (j.1, ratPoint q₁)`, `r₂ = (j'.1,
ratPoint q₂)` with:
- `cvmDist r₁ r₂ < δ` — via the `cvmDist` triangle inequality
  `cvmDist r₁ r₂ ≤ cvmDist r₁ j + cvmDist j j' + cvmDist j' r₂`, with the outer two terms
  `≤ √(d·η)` each (same-corner Lipschitz, `cvmDist_le_sqrt_sum_of_same_corner`) — this only
  needs *same*-corner control on each slot, never a cross-corner bound, since the corners
  of `j`/`j'` are preserved exactly by the rational lift;
- `|X_j - X_{r₁}| ≤ √n·d·η` and `|X_{j'} - X_{r₂}| ≤ √n·d·η` — the process-value cushion.

Choosing `η` small enough (as a function of `ε` and the *pair's own* slack
`δ - cvmDist j j' > 0`) makes `cvmDist r₁ r₂ < δ` (so `(r₁,r₂)` is a valid competitor for
`cvmRatPairSup l0 δ`) and `2·√n·d·η ≤ ε`, giving `|X_j - X_{j'}| ≤ cvmRatPairSup l0 δ ω + ε`.
Since this holds for every `ε > 0`, `|X_j - X_{j'}| ≤ cvmRatPairSup l0 δ ω`, and taking the
`sSup` over all such pairs gives the claim.

**Honest scope:** this theorem requires `hω` (the sample-values-in-`[0,1]` hypothesis),
which the lower bound `cvmRatPairSup_le_cvmOscillationModulus` does not. The `hω`
hypothesis is the standard assumption for the CvM process on the unit cube, inherited
from `cvmProcessRel_continuumSup_eq_ratSup_full`. -/
theorem cvmOscillationModulus_le_cvmRatPairSup
    {d n : ℕ} (l0 : CvMIndex d) (δ : ℝ) (hδ : 0 ≤ δ)
    (ω : Fin n → (Fin d → ℝ)) (hω : ∀ i k, ω i k ∈ Set.Icc (0:ℝ) 1) :
    cvmOscillationModulus l0 δ hδ ω ≤ cvmRatPairSup l0 δ hδ ω := by
  set M := cvmRatPairSup l0 δ hδ ω with hMdef
  have hMnonneg : 0 ≤ M := by
    rw [hMdef]; unfold cvmRatPairSup
    apply Real.sSup_nonneg
    rintro x ⟨p, rfl⟩
    exact abs_nonneg _
  unfold cvmOscillationModulus
  by_cases hSne : {x : ℝ | ∃ j j' : CvMIndex d, ∃ _hj : cvmDist j j' < δ,
      x = |cvmProcessRel l0 n j ω - cvmProcessRel l0 n j' ω|}.Nonempty
  · apply csSup_le hSne
    rintro x ⟨j, j', hjj', rfl⟩
    apply le_of_forall_pos_le_add
    intro ε hε
    set gap := δ - cvmDist j j' with hgapdef
    have hgap_pos : 0 < gap := by rw [hgapdef]; linarith [hjj']
    set η := min (ε / (2 * ((n:ℝ).sqrt * d + 1))) ((gap/2)^2 / ((d:ℝ)+1)) with hηdef
    have hη_pos : 0 < η := by
      rw [hηdef]; apply lt_min
      · positivity
      · positivity
    obtain ⟨q1, hq1, hproc1, hdist1⟩ :=
      exists_ratPoint_cvmProcessRel_dist_approx l0 j.1 j.2 ω hω η hη_pos
    obtain ⟨q2, hq2, hproc2, hdist2⟩ :=
      exists_ratPoint_cvmProcessRel_dist_approx l0 j'.1 j'.2 ω hω η hη_pos
    set r1 : RatCvMIndex d := (j.1, ⟨q1, hq1⟩) with hr1def
    set r2 : RatCvMIndex d := (j'.1, ⟨q2, hq2⟩) with hr2def
    have hcvmRatPoint1 : cvmRatPoint r1 = (j.1, ratPoint q1 hq1) := rfl
    have hcvmRatPoint2 : cvmRatPoint r2 = (j'.1, ratPoint q2 hq2) := rfl
    have hj_eq : (j.1, j.2) = j := rfl
    have hj'_eq : (j'.1, j'.2) = j' := rfl
    have hsqrt_bound : Real.sqrt ((d:ℝ) * η) < gap / 2 := by
      have hdη_lt : (d:ℝ) * η ≤ (d:ℝ) * ((gap/2)^2 / ((d:ℝ)+1)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
        rw [hηdef]; exact min_le_right _ _
      have hfrac_lt : (d:ℝ) * ((gap/2)^2 / ((d:ℝ)+1)) < (gap/2)^2 := by
        rw [mul_div_assoc']
        rw [div_lt_iff₀ (by positivity : (0:ℝ) < (d:ℝ)+1)]
        nlinarith [sq_nonneg (gap/2), hgap_pos]
      have hlt : (d:ℝ) * η < (gap/2)^2 := lt_of_le_of_lt hdη_lt hfrac_lt
      calc Real.sqrt ((d:ℝ) * η) < Real.sqrt ((gap/2)^2) :=
            Real.sqrt_lt_sqrt (by positivity) hlt
        _ = gap / 2 := Real.sqrt_sq (by linarith)
    have hdistr1r2 : cvmDist (cvmRatPoint r1) (cvmRatPoint r2) < δ := by
      rw [hcvmRatPoint1, hcvmRatPoint2]
      have htri1 : cvmDist (j.1, ratPoint q1 hq1) (j'.1, ratPoint q2 hq2)
          ≤ cvmDist (j.1, ratPoint q1 hq1) j + cvmDist j (j'.1, ratPoint q2 hq2) :=
        cvmDist_triangle _ j _
      have htri2 :
          cvmDist j (j'.1, ratPoint q2 hq2) ≤ cvmDist j j' + cvmDist j' (j'.1, ratPoint q2 hq2) :=
        cvmDist_triangle j j' _
      have hd1 : cvmDist (j.1, ratPoint q1 hq1) j ≤ Real.sqrt ((d:ℝ) * η) := by
        rw [← hj_eq]; exact hdist1
      have hd2 : cvmDist j' (j'.1, ratPoint q2 hq2) ≤ Real.sqrt ((d:ℝ) * η) := by
        rw [show cvmDist j' (j'.1, ratPoint q2 hq2) = cvmDist (j'.1, ratPoint q2 hq2) j' from
          cvmDist_comm j' (j'.1, ratPoint q2 hq2)]
        conv_lhs => rw [← hj'_eq]
        exact hdist2
      have hsum : cvmDist (j.1, ratPoint q1 hq1) (j'.1, ratPoint q2 hq2)
          ≤ Real.sqrt ((d:ℝ) * η) + cvmDist j j' + Real.sqrt ((d:ℝ) * η) := by
        calc cvmDist (j.1, ratPoint q1 hq1) (j'.1, ratPoint q2 hq2)
            ≤ cvmDist (j.1, ratPoint q1 hq1) j + cvmDist j (j'.1, ratPoint q2 hq2) := htri1
          _ ≤ cvmDist (j.1, ratPoint q1 hq1) j + (cvmDist j j' + cvmDist j' (j'.1, ratPoint q2 hq2)) := by
              gcongr
          _ ≤ Real.sqrt ((d:ℝ)*η) + (cvmDist j j' + Real.sqrt ((d:ℝ)*η)) := by
              gcongr
          _ = Real.sqrt ((d:ℝ) * η) + cvmDist j j' + Real.sqrt ((d:ℝ) * η) := by ring
      linarith [hsqrt_bound]
    have hle_M :
        |cvmProcessRel l0 n (cvmRatPoint r1) ω - cvmProcessRel l0 n (cvmRatPoint r2) ω| ≤ M := by
      rw [hMdef]; unfold cvmRatPairSup
      exact le_ciSup (cvmRatPairSup_bddAbove l0 δ hδ ω) ⟨(r1, r2), hdistr1r2⟩
    have habs1 :
        |cvmProcessRel l0 n j ω - cvmProcessRel l0 n (cvmRatPoint r1) ω| ≤ (n:ℝ).sqrt * d * η := by
      rw [hcvmRatPoint1, ← hj_eq, abs_sub_comm]; exact hproc1
    have habs2 :
        |cvmProcessRel l0 n j' ω - cvmProcessRel l0 n (cvmRatPoint r2) ω| ≤ (n:ℝ).sqrt * d * η := by
      rw [hcvmRatPoint2, ← hj'_eq, abs_sub_comm]; exact hproc2
    have htri_final : |cvmProcessRel l0 n j ω - cvmProcessRel l0 n j' ω|
        ≤ |cvmProcessRel l0 n j ω - cvmProcessRel l0 n (cvmRatPoint r1) ω|
          + |cvmProcessRel l0 n (cvmRatPoint r1) ω - cvmProcessRel l0 n (cvmRatPoint r2) ω|
          + |cvmProcessRel l0 n (cvmRatPoint r2) ω - cvmProcessRel l0 n j' ω| := by
      calc |cvmProcessRel l0 n j ω - cvmProcessRel l0 n j' ω|
          ≤ |cvmProcessRel l0 n j ω - cvmProcessRel l0 n (cvmRatPoint r1) ω|
            + |cvmProcessRel l0 n (cvmRatPoint r1) ω - cvmProcessRel l0 n j' ω| := abs_sub_le _ _ _
        _ ≤ |cvmProcessRel l0 n j ω - cvmProcessRel l0 n (cvmRatPoint r1) ω|
            + (|cvmProcessRel l0 n (cvmRatPoint r1) ω - cvmProcessRel l0 n (cvmRatPoint r2) ω|
              + |cvmProcessRel l0 n (cvmRatPoint r2) ω - cvmProcessRel l0 n j' ω|) := by
            gcongr; exact abs_sub_le _ _ _
        _ = _ := by ring
    have habs2' :
        |cvmProcessRel l0 n (cvmRatPoint r2) ω - cvmProcessRel l0 n j' ω| ≤ (n:ℝ).sqrt * d * η := by
      rw [abs_sub_comm]; exact habs2
    have hη_final : 2 * ((n:ℝ).sqrt * d) * η ≤ ε := by
      have hηle : η ≤ ε / (2 * ((n:ℝ).sqrt * d + 1)) := by rw [hηdef]; exact min_le_left _ _
      have hpos : (0:ℝ) < 2 * ((n:ℝ).sqrt * d + 1) := by positivity
      rw [le_div_iff₀ hpos] at hηle
      nlinarith [Real.sqrt_nonneg (n:ℝ), hηle]
    linarith [htri_final, hle_M, habs1, habs2', hη_final]
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    rw [hSne, Real.sSup_empty]
    exact hMnonneg

/-- **`cvmOscillationModulus` equals `cvmRatPairSup` at the same `δ`.** The two directions
are `cvmOscillationModulus_le_cvmRatPairSup` (above) and the already-proved trivial lower
bound `cvmRatPairSup_le_cvmOscillationModulus`. -/
theorem cvmOscillationModulus_eq_cvmRatPairSup
    {d n : ℕ} (l0 : CvMIndex d) (δ : ℝ) (hδ : 0 ≤ δ)
    (ω : Fin n → (Fin d → ℝ)) (hω : ∀ i k, ω i k ∈ Set.Icc (0:ℝ) 1) :
    cvmOscillationModulus l0 δ hδ ω = cvmRatPairSup l0 δ hδ ω :=
  le_antisymm (cvmOscillationModulus_le_cvmRatPairSup l0 δ hδ ω hω)
    (cvmRatPairSup_le_cvmOscillationModulus l0 δ hδ ω)

/-- **`cvmRatPairSup` is monotone in the radius `δ`.** A bigger ball admits more (or the
same) rational-corner competitor pairs, so the sup can only grow. -/
theorem cvmRatPairSup_mono {d n : ℕ} (l0 : CvMIndex d) (δ δ' : ℝ) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (hle : δ ≤ δ') (ω : Fin n → (Fin d → ℝ)) :
    cvmRatPairSup l0 δ hδ ω ≤ cvmRatPairSup l0 δ' hδ' ω := by
  unfold cvmRatPairSup
  by_cases hne : (∃ p : RatCvMIndex d × RatCvMIndex d,
      cvmDist (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).1)
        (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).2) < δ)
  · obtain ⟨p, hp⟩ := hne
    haveI : Nonempty {p : RatCvMIndex d × RatCvMIndex d //
        cvmDist (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).1)
          (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).2) < δ} := ⟨⟨p, hp⟩⟩
    apply ciSup_le
    intro q
    apply le_ciSup (cvmRatPairSup_bddAbove l0 δ' hδ' ω)
      (⟨(q : RatCvMIndex d × RatCvMIndex d), lt_of_lt_of_le q.2 hle⟩ :
        {p : RatCvMIndex d × RatCvMIndex d //
          cvmDist (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).1)
            (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).2) < δ'})
  · have hI : IsEmpty {p : RatCvMIndex d × RatCvMIndex d //
        cvmDist (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).1)
          (cvmRatPoint (p : RatCvMIndex d × RatCvMIndex d).2) < δ} :=
      ⟨fun p => absurd ⟨p.1, p.2⟩ hne⟩
    rw [Real.iSup_of_isEmpty]
    apply Real.sSup_nonneg
    rintro x ⟨p, rfl⟩
    exact abs_nonneg _

/-- **The enlarged-radius upper bound, as a corollary.** Kept for backward reference: the
same-`δ` equality above is strictly stronger, but this is the form the original design
notes anticipated needing. -/
theorem cvmOscillationModulus_le_cvmRatPairSup_enlarged
    {d n : ℕ} (l0 : CvMIndex d) (δ δ' : ℝ) (hδ : 0 ≤ δ) (hδ' : 0 < δ') (hδδ' : δ < δ')
    (ω : Fin n → (Fin d → ℝ)) (hω : ∀ i k, ω i k ∈ Set.Icc (0:ℝ) 1) :
    cvmOscillationModulus l0 δ hδ ω ≤ cvmRatPairSup l0 δ' hδ'.le ω :=
  (cvmOscillationModulus_le_cvmRatPairSup l0 δ hδ ω hω).trans
    (cvmRatPairSup_mono l0 δ δ' hδ hδ'.le hδδ'.le ω)

/-- **`cvmSampleMeasure` gives full mass to the unit cube.** The codebase's canonical
iid-`cvmP d` sample measure (`CvMBernsteinIncrement.lean`) is a.e. supported on
`[0,1]^d`-valued samples, since each `cvmP d` factor is `volume.restrict (unitCube d)`. -/
theorem cvmSampleMeasure_ae_mem_cube {d n : ℕ} :
    ∀ᵐ ω ∂(cvmSampleMeasure d n), ∀ i k, ω i k ∈ Set.Icc (0:ℝ) 1 := by
  have hcubemeas : MeasurableSet (unitCube d) :=
    MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_Icc)
  have h1 : ∀ᵐ x ∂(cvmP d), x ∈ unitCube d := ae_restrict_mem hcubemeas
  unfold cvmSampleMeasure
  rw [ae_all_iff]
  intro i
  have hpres := MeasureTheory.measurePreserving_eval (fun _ : Fin n => cvmP d) i
  have h2 : ∀ᵐ ω ∂(Measure.pi (fun _ : Fin n => cvmP d)), ω i ∈ unitCube d :=
    Measure.QuasiMeasurePreserving.ae hpres.quasiMeasurePreserving h1
  filter_upwards [h2] with ω hω
  intro k
  exact hω k (Set.mem_univ k)

/-- **`AEMeasurable` of the continuum oscillation modulus**, w.r.t. the codebase's canonical
iid sample measure `cvmSampleMeasure d n`.

Follows from `cvmOscillationModulus_eq_cvmRatPairSup`: `cvmSampleMeasure`-a.e. `ω` is
cube-valued (`cvmSampleMeasure_ae_mem_cube`), and on any such `ω`, `cvmOscillationModulus
l0 δ hδ ω = cvmRatPairSup l0 δ hδ ω` — a genuinely `Measurable` function of `ω`
(`cvmRatPairSup_measurable`). `AEMeasurable.congr` transports measurability across an a.e.
equality, giving the result with no `hω` hypothesis at all.

**Honest scope:** this is deliberately `AEMeasurable`, not unconditional `Measurable` — the
underlying equality genuinely needs `ω` to be cube-valued (via `hω` in
`cvmOscillationModulus_le_cvmRatPairSup`), which cannot hold for *every*
`ω : Fin n → (Fin d → ℝ)` (any out-of-cube `ω`, e.g. `ω i k = 2`, is a counterexample to a
blanket hypothesis quantified that way — the scoping trap an earlier pass through this file
fell into). `AEMeasurable` w.r.t. `cvmSampleMeasure` is what `E[modulus] → 0` actually needs
for integration, and matches how this directory already uses `AEMeasurable` pervasively. -/
theorem cvmOscillationModulus_aemeasurable
    {d n : ℕ} (l0 : CvMIndex d) (δ : ℝ) (hδ : 0 ≤ δ) :
    AEMeasurable (fun ω : Fin n → (Fin d → ℝ) => cvmOscillationModulus l0 δ hδ ω)
      (cvmSampleMeasure d n) := by
  apply AEMeasurable.congr (cvmRatPairSup_measurable l0 δ hδ).aemeasurable
  filter_upwards [cvmSampleMeasure_ae_mem_cube (d := d) (n := n)] with ω hω
  exact (cvmOscillationModulus_eq_cvmRatPairSup l0 δ hδ ω hω).symm

end SteinGate
