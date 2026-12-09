/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Corner-symmetrization partition identities (paper #11, Part I)

**Purpose.** The origin-invariant d-dimensional CvM statistic omega-bar^2_d
for paper #11 (Zimmerman 1993 generalization) is defined as the full (Z/2)^d
orbit average of the ordinary d-variate CvM integral over the 2^d corners of
[0,1]^d. Chiu and Liu (2009, CSDA 53:3817-3834, DOI 10.1016/j.csda.2009.04.004,
OCR text in preprints/11_multivariate_cvm_csr/ocr/chiu_liu_2009_tesseract.txt)
define an alternative symmetrization D_2^(S) ("SD") as the *even-parity* corner
average (coordinate sum even, 2^(d-1) of the 2^d corners). This file formalizes
the algebraic relationship between the two symmetrizations.

**Main results.**

* sum_all_eq_sum_even_add_sum_odd - the full-orbit sum is the disjoint union
  of the even-parity sum and the odd-parity sum (Finset.sum_filter_add_sum_filter_not,
  closed in 1 tactic step). This is the load-bearing identity for the manuscript's
  "Chiu-Liu SD vs. Zimmerman omega-bar^2_d" literature-review claim: the
  full-orbit average equals the average of the even-subgroup average and the
  odd-subgroup average, by the partition-of-unity identity.

* card_even_corners / card_odd_corners - the even- and odd-parity corners
  each have cardinality 2^(d-1) (genuine math, proved via a coordinate-flip
  involution rather than induction on d: flipping any one coordinate toggles
  parity, giving an explicit bijection between even- and odd-parity corners,
  so the two halves are equinumerous and each is 2^d / 2). This is the count
  needed to express each subgroup average as a mean of 2^(d-1) terms,
  matching Chiu and Liu's normalization of D_2^(S).

* zimmermanAvg_eq_avg_chiuLiu - the main averaging relation: Zimmerman's
  full-orbit average equals the arithmetic mean of Chiu-Liu's even-parity
  average and the symmetric odd-parity average, for d >= 1. This assembles
  the partition identity and the two cardinality counts into the literature-
  review claim in closed form.

**Source.** Chiu, S.N. and Liu, K.I. (2009), Section 3 (eq. 5 - the symmetric
discrepancy D_2^(S) is the average over even-parity corners), cross-checked
against Zimmerman (1993, JRSS-C 42(1):43-54, eq. 2-3 - the full 2^d-corner
average). DOIs to be re-verified at drafting time (iron-rule citation gate).
-/
import Mathlib

namespace SteinGate

/-- The corners of [0,1]^d, encoded as functions Fin d -> Bool. -/
abbrev Corner (d : ℕ) : Type := Fin d → Bool

/-- A corner has *even parity* iff the number of true coordinates is even. -/
def IsEvenCorner {d : ℕ} (c : Corner d) : Prop :=
  Even (∑ i : Fin d, if c i then 1 else 0 : ℕ)

/-- The Decidable instance Lean needs to use IsEvenCorner as a Finset.filter
    predicate. The composition is decidable because Even is. -/
instance isEvenCornerDecidable {d : ℕ} (c : Corner d) : Decidable (IsEvenCorner c) :=
  decidable_of_iff (Even (∑ i : Fin d, if c i then 1 else 0 : ℕ)) (Iff.rfl)

/-- Partition identity: the sum of any function over all 2^d corners
    equals the sum over even-parity corners plus the sum over odd-parity corners.

    This is the algebraic content of "the full (Z/2)^d orbit is the
    disjoint union of the even-parity subgroup orbit and the odd-parity
    coset." Closes in one tactic call against Finset.sum_filter_add_sum_filter_not. -/
lemma sum_all_eq_sum_even_add_sum_odd
    {d : ℕ} (f : Corner d → ℝ) :
    ∑ c : Corner d, f c =
      ∑ c : Corner d with IsEvenCorner c, f c +
      ∑ c : Corner d with ¬ IsEvenCorner c, f c := by
  exact Eq.symm (Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Corner d)))
    (p := IsEvenCorner (d := d)) f)

/-- The set of even-parity corners of [0,1]^d, as a Finset. -/
def EvenCorners (d : ℕ) : Finset (Fin d → Bool) :=
  (Finset.univ : Finset (Fin d → Bool)) |>.filter (IsEvenCorner (d := d))

/-- Flip the `i0` coordinate of a corner. An involution: applying it twice
    is the identity. -/
def flipAt {d : ℕ} (i0 : Fin d) (c : Corner d) : Corner d :=
  Function.update c i0 (! c i0)

lemma flipAt_involutive {d : ℕ} (i0 : Fin d) : Function.Involutive (flipAt i0) := by
  intro c
  funext j
  unfold flipAt
  by_cases h : j = i0
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- Flipping any one coordinate toggles parity: it maps even corners to odd
    corners and vice versa. This is the combinatorial heart of the
    cardinality count below — no induction on `d` is needed once this
    involution is in hand. -/
lemma flipAt_flips_parity {d : ℕ} (i0 : Fin d) (c : Corner d) :
    IsEvenCorner (flipAt i0 c) ↔ ¬ IsEvenCorner c := by
  have key : ∀ (g : Corner d),
      ∑ i : Fin d, (if g i then (1:ℕ) else 0)
        = (if g i0 then 1 else 0) + ∑ i ∈ Finset.univ.erase i0, (if g i then 1 else 0) := by
    intro g
    exact (Finset.add_sum_erase _ (fun i => if g i then (1:ℕ) else 0) (Finset.mem_univ i0)).symm
  have hrest : ∑ i ∈ Finset.univ.erase i0, (if (flipAt i0 c) i then (1:ℕ) else 0)
      = ∑ i ∈ Finset.univ.erase i0, (if c i then (1:ℕ) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
    unfold flipAt
    rw [Function.update_of_ne hne]
  unfold IsEvenCorner
  rw [key (flipAt i0 c), key c, hrest]
  unfold flipAt
  simp only [Function.update_self]
  by_cases hc : c i0 <;> simp [hc, Nat.even_iff] <;> omega

/-- The even-parity corners and odd-parity corners have equal cardinality,
    via the coordinate-flip involution as an explicit bijection between the
    two filtered sets (`Finset.card_bij`). -/
lemma card_even_eq_card_odd {d : ℕ} (i0 : Fin d) :
    (Finset.univ.filter (IsEvenCorner (d := d))).card
      = (Finset.univ.filter (fun c => ¬ IsEvenCorner (d := d) c)).card := by
  apply Finset.card_bij (fun c _ => flipAt i0 c)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rw [flipAt_flips_parity]
    exact not_not.mpr hc
  · intro c1 hc1 c2 hc2 heq
    exact flipAt_involutive i0 |>.injective heq
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨flipAt i0 c, ?_, flipAt_involutive i0 c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (flipAt_flips_parity i0 c).mpr hc

/-- Cardinality of the even-parity corners: #E = 2^(d-1) for d >= 1.
    Proved via the flip involution above: even and odd corners are
    equinumerous (`card_even_eq_card_odd`), and together they partition
    all `2^d` corners (`Finset.card_filter_add_card_filter_not`), so
    `2 * #even = 2^d`, i.e. `#even = 2^(d-1)`. No induction on `d` needed. -/
lemma card_even_corners (d : ℕ) (hd : 1 ≤ d) :
    (EvenCorners d).card = 2^(d-1) := by
  obtain ⟨i0⟩ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have heq := card_even_eq_card_odd (d := d) i0
  have hpart : (Finset.univ.filter (IsEvenCorner (d := d))).card
      + (Finset.univ.filter (fun c => ¬ IsEvenCorner (d := d) c)).card
      = (Finset.univ : Finset (Corner d)).card :=
    Finset.card_filter_add_card_filter_not _
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hpart
  unfold EvenCorners
  rw [← heq] at hpart
  have h2 : 2 * (Finset.univ.filter (IsEvenCorner (d := d))).card = 2 ^ d := by omega
  have hd' : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hd'] at h2
  omega

/-- The set of odd-parity corners of [0,1]^d, as a Finset. -/
def OddCorners (d : ℕ) : Finset (Fin d → Bool) :=
  (Finset.univ : Finset (Fin d → Bool)) |>.filter (fun c => ¬ IsEvenCorner (d := d) c)

/-- The odd-parity corners also have cardinality 2^(d-1) for d ≥ 1
    (immediate from card_even_corners + card_even_eq_card_odd). -/
lemma card_odd_corners (d : ℕ) (hd : 1 ≤ d) :
    (OddCorners d).card = 2^(d-1) := by
  obtain ⟨i0⟩ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  unfold OddCorners
  rw [← card_even_eq_card_odd (d := d) i0]
  exact card_even_corners d hd

/-- Zimmerman's (1993) full (ℤ/2)^d-orbit average: the mean of `f` over all
    `2^d` corners. -/
noncomputable def zimmermanAvg {d : ℕ} (f : Corner d → ℝ) : ℝ :=
  (∑ c : Corner d, f c) / 2 ^ d

/-- Chiu and Liu's (2009) symmetric-discrepancy average: the mean of `f` over
    only the even-parity corners. -/
noncomputable def chiuLiuEvenAvg {d : ℕ} (f : Corner d → ℝ) : ℝ :=
  (∑ c ∈ EvenCorners d, f c) / 2 ^ (d - 1)

/-- The symmetric odd-parity counterpart average. -/
noncomputable def chiuLiuOddAvg {d : ℕ} (f : Corner d → ℝ) : ℝ :=
  (∑ c ∈ OddCorners d, f c) / 2 ^ (d - 1)

/-- **Main averaging relation.** Zimmerman's full-orbit average is exactly
    the arithmetic mean of Chiu–Liu's even-parity average and the symmetric
    odd-parity average, for d ≥ 1. This is the formal content of "the full
    (ℤ/2)^d-orbit average is the average of the even-subgroup average and the
    odd-subgroup coset average" — the closed-form version of the literature-
    review claim this file was created to formalize. -/
theorem zimmermanAvg_eq_avg_chiuLiu (d : ℕ) (hd : 1 ≤ d) (f : Corner d → ℝ) :
    zimmermanAvg f = (chiuLiuEvenAvg f + chiuLiuOddAvg f) / 2 := by
  unfold zimmermanAvg chiuLiuEvenAvg chiuLiuOddAvg
  rw [sum_all_eq_sum_even_add_sum_odd]
  have hEC : EvenCorners d = Finset.univ.filter (IsEvenCorner (d := d)) := rfl
  have hOC : OddCorners d = Finset.univ.filter (fun c => ¬ IsEvenCorner (d := d) c) := rfl
  rw [← hEC, ← hOC]
  have hpow : (2:ℝ) ^ d = 2 * 2 ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpow]
  ring

end SteinGate
