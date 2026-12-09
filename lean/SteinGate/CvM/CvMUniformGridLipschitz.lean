/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The uniform grid's rounding is coarsely Lipschitz

Scoping the δ-ball oscillation-modulus assembly (`OPEN_OBLIGATIONS.md` Obligation #11) surfaced
a precisely-located gap: bounding `cvmRatPairSup`'s δ-ball sup via chaining needs the two
independently-constructed `K`-th chain refinements of two nearby points `j, j'` to stay close to
each other, and the selection function underlying `cornerLe_and_cornerCdf_grid` (built via
`Classical.choice`) has no stated consistency property that would guarantee this.

The population-side half of that selection (`cornerCdf_grid`, via `exists_uniform_grid_point`)
is *not* opaque choice, though — it's the explicit, deterministic floor-rounding `m :=
⌊t/δ⌋₊`. This file closes the "coarse Lipschitz" fact for exactly that piece:
`uniformGridIndex_close` shows nearby inputs give bucket indices differing by at most `1`
(a discrete floor-function fact, `|⌊x⌋ - ⌊y⌋| ≤ |x-y|/δ + 1` specialized to `|x-y| ≤ δ`), and
`uniformGridPoint_close` upgrades this to the rounded *values* themselves staying within `δ`.

**Honest scope.** This closes only the 1-D, single-coordinate, population-side piece. Lifting it
through `cornerCdf_grid`'s `d`-coordinate product construction, handling the empirical-side
selection (`cornerLe_uIcc_grid`'s `quantile_bucket`-based ceiling, a different and not-yet
-checked construction), and combining both into a consistency fact for
`cornerLe_and_cornerCdf_grid`'s actual combined selection are further, larger steps — not
attempted here.
-/
import SteinGate.CvM.CvMCornerCdfGrid

open Set

/-- **Nearby inputs to `exists_uniform_grid_point` give nearby bucket indices**: if `|t - t'| ≤
δ`, the two floor-indices `m := ⌊t/δ⌋₊`, `m' := ⌊t'/δ⌋₊` differ by at most `1`. This is the
raw ingredient for a "coarse Lipschitz" fact about the population-side grid selection: nearby
points round to the same or adjacent bucket, never further apart. -/
theorem uniformGridIndex_close {δ : ℝ} (hδ : 0 < δ) (t t' : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (hclose : |t - t'| ≤ δ) :
    (⌊t / δ⌋₊ : ℤ) - (⌊t' / δ⌋₊ : ℤ) ≤ 1 ∧ (⌊t' / δ⌋₊ : ℤ) - (⌊t / δ⌋₊ : ℤ) ≤ 1 := by
  have hnn : 0 ≤ t / δ := div_nonneg ht.1 hδ.le
  have hnn' : 0 ≤ t' / δ := div_nonneg ht'.1 hδ.le
  have hdiv : |t / δ - t' / δ| ≤ 1 := by
    rw [div_sub_div_same, abs_div, abs_of_pos hδ, div_le_one hδ]
    exact hclose
  have h1 : (⌊t / δ⌋₊ : ℝ) ≤ t / δ := Nat.floor_le hnn
  have h2 : (⌊t' / δ⌋₊ : ℝ) ≤ t' / δ := Nat.floor_le hnn'
  have h3 : t / δ < (⌊t / δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h4 : t' / δ < (⌊t' / δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have habs := abs_le.mp hdiv
  constructor
  · have hlt2 : ((⌊t / δ⌋₊ : ℝ) : ℝ) - (⌊t' / δ⌋₊ : ℝ) < 2 := by
      have := habs.2; nlinarith [h1, h4]
    have hlt2' : (⌊t / δ⌋₊ : ℤ) - (⌊t' / δ⌋₊ : ℤ) < 2 := by exact_mod_cast hlt2
    omega
  · have hlt2 : ((⌊t' / δ⌋₊ : ℝ) : ℝ) - (⌊t / δ⌋₊ : ℝ) < 2 := by
      have := habs.1; nlinarith [h2, h3]
    have hlt2' : (⌊t' / δ⌋₊ : ℤ) - (⌊t / δ⌋₊ : ℤ) < 2 := by exact_mod_cast hlt2
    omega

/-- **The rounded values themselves stay within `δ`**: `|m·δ - m'·δ| ≤ δ` whenever the raw
inputs are within `δ`. Combined with each rounded value's own `< δ` residual to the original
point, this gives the population-side "coarse Lipschitz" bound needed to compare two
independently-rounded nearby points. -/
theorem uniformGridPoint_close {δ : ℝ} (hδ : 0 < δ) (t t' : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (hclose : |t - t'| ≤ δ) :
    |(⌊t / δ⌋₊ : ℝ) * δ - (⌊t' / δ⌋₊ : ℝ) * δ| ≤ δ := by
  obtain ⟨h1, h2⟩ := uniformGridIndex_close hδ t t' ht ht' hclose
  rw [← sub_mul, abs_mul, abs_of_pos hδ]
  have hbound : |(⌊t / δ⌋₊ : ℝ) - (⌊t' / δ⌋₊ : ℝ)| ≤ 1 := by
    rw [abs_le]
    have h1' : ((⌊t / δ⌋₊ : ℤ) : ℝ) - ((⌊t' / δ⌋₊ : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h1
    have h2' : ((⌊t' / δ⌋₊ : ℤ) : ℝ) - ((⌊t / δ⌋₊ : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h2
    push_cast at h1' h2'
    constructor <;> linarith
  calc |(⌊t / δ⌋₊ : ℝ) - (⌊t' / δ⌋₊ : ℝ)| * δ ≤ 1 * δ := by gcongr
    _ = δ := one_mul δ
