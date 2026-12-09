/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# d=2 regression against Zimmerman (1993) (paper #11, Part VI)

**Purpose.** Check whether the general-d framework's construction, specialized
to `d = 2`, actually matches Zimmerman's (1993) own bivariate origin-invariant
Cramér–von Mises statistic — the specific result this whole project
generalizes. This is a literature-verification-then-formalization task, not a
pure algebra assembly like Parts III–V.

**Literature verification (2026-07-16).** Zimmerman, Dale L. (1993), "A
bivariate Cramér–von Mises type of test for spatial randomness", *Journal of
the Royal Statistical Society Series C (Applied Statistics)* 42(1):43–54, DOI
10.2307/2347408. Source PDF OCR'd/transcribed to
`preprints/11_multivariate_cvm_csr/ocr/zimmerman_1993.txt`. His single-corner
statistic (his eq. 2, p.45, restated for the uniform-marginals rescaling
`u=x/a, v=y/b`, matching this project's `unitCube`):

  `ω² = (1/n) ΣᵢΣⱼ {1-max(uᵢ,uⱼ)}{1-max(vᵢ,vⱼ)} - (1/2)Σᵢ(1-uᵢ²)(1-vᵢ²) + n/9`

and his origin-invariant statistic ω̄² (his eq. 3, p.47) is *defined* (p.46)
as the average of `n`-scaled ω² over 4 alternate origins/corners — the same
`zimmermanAvg`-style construction `omegaBarSqD` generalizes.

**A genuine finding, not a false match.** Zimmerman's `dF`-weighted integral
and this project's `dx`-weighted (`cvmAtCorner`) integral coincide for the
uniform CSR null tested here (density 1, so `dF = dx` after rescaling) — no
discrepancy there. But transcribing his four corner empirical-CDF formulas
`F̂*ₙ,₁…₄` directly off the source page images (not from memory) shows his
4-corner average is over the **rotation group C4** (his corners 2 and 4 swap
the roles of `u` and `v` — 90°/270° rotations of the square), **not** the
independent-axis-reflection group `(ℤ/2)²` that `Corner d`/`zimmermanAvg`
average over in this project. These groups share exactly 2 of their 4
elements (the identity and the "reflect both axes" corner) and differ on the
other 2 (his rotations vs. this project's single-axis reflections) — **for a
fixed finite sample, `omegaBarSqD` at `d=2` and Zimmerman's ω̄² are genuinely
different statistics**, not equal, with no clean scalar correction between
the mismatched pair. (Reassuringly, Zimmerman's own d=3 remark, p.53,
describes averaging over "the eight... corners of the unit cube" — the 2³
axis-flip corners, matching this project's `Corner d` convention exactly for
`d ≥ 3`. The rotation quirk is specific to how he happened to label his own
d=2 formula, not evidence that the general-d construction generalizes the
wrong way.)

**What this file actually proves, honestly scoped.** Not a full ω̄² regression
theorem (that would be false, given the finding above). Instead: the two
corners that *do* coincide between the two constructions — the identity
corner `c0` and the "reflect both axes" corner `cBoth` — are shown to exactly
match Zimmerman's single-corner eq. 2 formula (applied directly, and applied
to the reflected sample `1-uᵢ, 1-vᵢ` respectively), via pure algebra from
`cvmAtCorner_computing_formula` (`GeneralDCvMGeneralCorner.lean`).

**Main results.**

* `cvmAtCorner_id_matches_zimmerman_eq2` — the identity corner exactly
  matches Zimmerman's eq. 2.
* `cvmAtCorner_reflectBoth_matches_zimmerman_eq2` — the "reflect both axes"
  corner exactly matches eq. 2 applied to the reflected sample.

**Open for a future session:** either (a) prove the two corners that don't
match (this project's single-axis-reflection corners vs. Zimmerman's
rotation corners) are genuinely inequivalent as statistics (a negative
result, but a rigorous one), or (b) formalize Zimmerman's *actual* rotation-
averaged ω̄² as a separate construction and prove *that* matches this
project's specialization at `d=2` — deciding which of these the paper should
report is a scoping decision for the author, not something to resolve
silently in Lean. -/
import Mathlib
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.GeneralDCvMComputingFormula
import SteinGate.CvM.GeneralDCvMGeneralCorner

open MeasureTheory intervalIntegral SteinGate

namespace SteinGate

/-- The "reflect both coordinates" corner, i.e. `fun _ => true`. -/
def cBoth (d : ℕ) : Corner d := fun _ => true

/-- The identity corner's per-corner CvM functional (scaled by `n`) exactly
    matches Zimmerman's (1993) eq. 2 single-corner statistic. -/
theorem cvmAtCorner_id_matches_zimmerman_eq2 {n : ℕ} (X : Fin n → Fin 2 → ℝ)
    (hX : InCube X) :
    (n:ℝ) * cvmAtCorner (c0 2) X =
      (1/(n:ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
        (1 - max (X i 0) (X j 0)) * (1 - max (X i 1) (X j 1))
      - (1/2) * ∑ i : Fin n, (1 - (X i 0)^2) * (1 - (X i 1)^2)
      + (n:ℝ)/9 := by
  have hcf := cvmAtCorner_computing_formula (c0 2) X hX
  have hpf : ∀ a b : Fin 2 → ℝ, pairFactorGen (c0 2) a b
      = (1 - max (a 0) (b 0)) * (1 - max (a 1) (b 1)) := by
    intro a b
    unfold pairFactorGen reflectCoord c0
    simp [Fin.prod_univ_two]
  have hcrf : ∀ a : Fin 2 → ℝ, crossFactorGen (c0 2) a
      = (1 - (a 0)^2) * (1 - (a 1)^2) / 4 := by
    intro a
    unfold crossFactorGen reflectCoord c0
    simp [Fin.prod_univ_two]
    ring
  have hsum1 : ∑ i : Fin n, crossFactorGen (c0 2) (X i)
      = (∑ i : Fin n, (1 - (X i 0)^2) * (1 - (X i 1)^2)) / 4 := by
    simp_rw [hcrf]; rw [Finset.sum_div]
  rw [hcf]
  simp_rw [hpf]
  rw [hsum1]
  have h9 : ((1:ℝ)/3)^2 = 1/9 := by norm_num
  rw [h9]
  by_cases hn : n = 0
  · subst hn; simp
  · have hnR : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp
    ring

/-- The "reflect both axes" corner's per-corner CvM functional (scaled by
    `n`) exactly matches Zimmerman's (1993) eq. 2 applied to the reflected
    sample `(1-uᵢ, 1-vᵢ)`, expressed directly in the unreflected coordinates
    via `min`/quadratic-in-`Xᵢ` rewrites. -/
theorem cvmAtCorner_reflectBoth_matches_zimmerman_eq2 {n : ℕ} (X : Fin n → Fin 2 → ℝ)
    (hX : InCube X) :
    (n:ℝ) * cvmAtCorner (cBoth 2) X =
      (1/(n:ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
        (min (X i 0) (X j 0)) * (min (X i 1) (X j 1))
      - (1/2) * ∑ i : Fin n, (2*(X i 0) - (X i 0)^2) * (2*(X i 1) - (X i 1)^2)
      + (n:ℝ)/9 := by
  have hcf := cvmAtCorner_computing_formula (cBoth 2) X hX
  have hmaxmin : ∀ x y : ℝ, 1 - max (1 - x) (1 - y) = min x y := by
    intro x y
    rcases le_total x y with h | h
    · rw [min_eq_left h]
      rw [show max (1-x) (1-y) = 1 - x from by
        rw [max_eq_left]; linarith]
      ring
    · rw [min_eq_right h]
      rw [show max (1-x) (1-y) = 1 - y from by
        rw [max_eq_right]; linarith]
      ring
  have hpf : ∀ a b : Fin 2 → ℝ, pairFactorGen (cBoth 2) a b
      = (min (a 0) (b 0)) * (min (a 1) (b 1)) := by
    intro a b
    unfold pairFactorGen reflectCoord cBoth
    simp only [ite_true]
    rw [Fin.prod_univ_two]
    rw [hmaxmin (a 0) (b 0), hmaxmin (a 1) (b 1)]
  have hcrf : ∀ a : Fin 2 → ℝ, crossFactorGen (cBoth 2) a
      = (2*(a 0) - (a 0)^2) * (2*(a 1) - (a 1)^2) / 4 := by
    intro a
    unfold crossFactorGen reflectCoord cBoth
    simp only [ite_true]
    rw [Fin.prod_univ_two]
    ring
  have hsum1 : ∑ i : Fin n, crossFactorGen (cBoth 2) (X i)
      = (∑ i : Fin n, (2*(X i 0) - (X i 0)^2) * (2*(X i 1) - (X i 1)^2)) / 4 := by
    simp_rw [hcrf]; rw [Finset.sum_div]
  rw [hcf]
  simp_rw [hpf]
  rw [hsum1]
  have h9 : ((1:ℝ)/3)^2 = 1/9 := by norm_num
  rw [h9]
  by_cases hn : n = 0
  · subst hn; simp
  · have hnR : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp
    ring

end SteinGate
