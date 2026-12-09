/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Both-fixed cylinders: the unconditional threshold `a_both(L) < a_c*`

`LeeYangFixedEndBothFinal` proves the both-fixed non-vanishing theorem

`Qboth_ne_zero_all : a_c* ≤ a → a ≤ 1 → Qboth a (I*y) L ≠ 0`

and deduces `SigmaBoth L ⊆ (-∞, a_c*)` and `a_both(L) = sSup (SigmaBoth L) ≤ a_c*`.  What is left
there is *strictness*: it is equivalent to the last imaginary-axis crossing being attained
(`aFBoth_lt_of_mem`), i.e. to `SigmaBoth L` being closed, and the earlier report proposed to get it
from a uniform bound on `t = y²` (a lower bound from `A_a(0) = 1`, an upper bound from the Cauchy
bound on `QbothP_natDegree`).

This file closes the passage by a shorter route that uses no coefficient bounds at all: the
kernel-checked cover already gives the uniform bound, for free.  For `a ≥ gridLoB` the cover
`Qboth_ne_zero_cover` states that an imaginary-axis zero must lie in the excluded tile
`E = [gridLoB, gridLoB + 10⁻¹²] × [1 - 10⁻¹², 1 + 10⁻¹²]`, hence

`1 - 10⁻¹² ≤ |y| ≤ 1 + 10⁻¹²`

— a compact interval *independent of `L` and of `a`*.  (A zero with `y < 0` is turned into one with
`|y|` by the conjugation symmetry `Qboth_neg_y`.)  Consequently:

* `Qboth_continuous`, `Qboth_real_continuous` — joint continuity of `(a,z) ↦ Qboth a z L`;
* `mem_SigmaBoth_of_tendsto` — `SigmaBoth L` is sequentially closed above `gridLoB`: a limit below
  `1` of crossing couplings `≥ gridLoB` is again a crossing coupling (pass to a convergent
  subsequence of the `|y|`'s and use continuity);
* `sSup_SigmaBoth_mem` — if `SigmaBoth L` has points above `gridLoB`, its supremum is attained;
* `aFBoth_lt` — **`a_both(L) < a_c*` for every `L`**, unconditionally;
* `both_threshold` — the threshold form of `thm:both`.

The third clause of `thm:both` (every zero of `Qboth_L` has `Re ζ < 0` when `a ≥ a_c*`) is a
statement about the open right half-plane rather than the imaginary axis; it is **not** addressed in
this file and is not claimed here.

No `sorry`, no `native_decide`, no new axiom.
-/
import SteinGate.LeeYang.LeeYangFixedEndBothFinal
import SteinGate.LeeYang.LeeYangFixedEndLastCrossingBasic

set_option maxHeartbeats 4000000

namespace SteinGate
namespace FixedEndCylinder

open Complex Filter Topology
open scoped Matrix

/-! ### The critical coupling is strictly above the cover's lower end -/

/-- `gridLoB = 863785056687024/10¹⁵ > 0`. -/
theorem gridLoB_pos : (0 : ℝ) < gridLoB := by
  rw [gridLoB_cast]; norm_num

/-- **`a_c* > gridLoB` (strict).**  `gridLoB_le_astar` gives `gridLoB ≤ a_c*`; equality is
impossible because `octic (gridLoB²) < 0` while `octic (a_c*²) = 0`. -/
theorem gridLoB_lt_astar {a0 : ℝ} (hcrit : IsACritical a0) : (gridLoB : ℝ) < a0 := by
  rcases lt_or_eq_of_le (LocalB.gridLoB_le_astar hcrit) with h | h
  · exact h
  · exfalso
    have ho : octic (a0 ^ 2) = 0 := hcrit.2.2
    rw [← h] at ho
    have hneg : octic ((gridLoB : ℝ) ^ 2) < 0 := by
      rw [gridLoB_cast]; unfold octic; norm_num
    linarith

/-! ### Continuity of `(a, z) ↦ Qboth a z L` -/

/-- Joint continuity of `(a, z) ↦ Qboth a z L` (the both-fixed analogue of
`LastCrossingAux.Qleft_continuous`, from the same generic `cont_aux`). -/
theorem Qboth_continuous (L : ℕ) : Continuous fun p : ℂ × ℂ => Qboth p.1 p.2 L := by
  have hv : ∀ i : Fin 4, Continuous fun p : ℂ × ℂ =>
      (Matrix.diagonal (colWeight p.1 p.2) *ᵥ Pi.single 0 (1 : ℂ)) i := by
    intro i
    simp only [Matrix.mulVec_diagonal]
    exact (LastCrossingAux.colWeight_continuous i).mul continuous_const
  simp only [Qboth]
  exact LastCrossingAux.cont_aux (L - 1) _ hv 0

/-- Continuity of `(a, y) ↦ Qboth a (I*y) L` on the real plane. -/
theorem Qboth_real_continuous (L : ℕ) :
    Continuous fun p : ℝ × ℝ => Qboth ((p.1 : ℝ) : ℂ) (I * ((p.2 : ℝ) : ℂ)) L :=
  Continuous.comp (g := fun p : ℂ × ℂ => Qboth p.1 p.2 L)
    (f := fun p : ℝ × ℝ => (((p.1 : ℝ) : ℂ), I * ((p.2 : ℝ) : ℂ)))
    (Qboth_continuous L) (by fun_prop)

/-! ### Closedness of the crossing set above `gridLoB` -/

/-- `Qboth_L(·, 0) = 1`, so width `0` has no imaginary-axis crossing. -/
theorem SigmaBoth_zero : Criterion.SigmaBoth 0 = ∅ := by
  ext a
  simp only [Criterion.SigmaBoth, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, -, z, -, hz⟩
  rw [Qboth_L_zero] at hz
  exact one_ne_zero hz

/-- **`SigmaBoth L` is closed above `gridLoB`.**  If `u n → A` with `u n ≥ gridLoB` and each `u n` a
crossing coupling of width `L ≥ 1`, and `A < 1`, then `A` is a crossing coupling as well.

Indeed, each crossing has a purely imaginary zero `I*(y n)`; replacing `y n` by `|y n|` (conjugation)
and applying the cover outside the excluded tile, the cover forces
`|y n| ∈ [1 - 10⁻¹², 1 + 10⁻¹²]`.  A convergent subsequence of the `|y n|` combined with the
continuity of `Qboth` gives a zero at `A`. -/
theorem mem_SigmaBoth_of_tendsto {L : ℕ} (hL : 1 ≤ L) {u : ℕ → ℝ} {A : ℝ}
    (hu : ∀ n, u n ∈ Criterion.SigmaBoth L) (huge : ∀ n, (gridLoB : ℝ) ≤ u n)
    (ht : Tendsto u atTop (𝓝 A)) (hA1 : A < 1) :
    A ∈ Criterion.SigmaBoth L := by
  -- a nonnegative imaginary coordinate of a zero
  have hex : ∀ n, ∃ y : ℝ, 0 ≤ y ∧ Qboth ((u n : ℝ) : ℂ) (I * (y : ℂ)) L = 0 := by
    intro n
    obtain ⟨-, -, z, hzre, hz⟩ := hu n
    have hz' : z = I * (z.im : ℂ) := by apply Complex.ext <;> simp [hzre]
    rw [hz'] at hz
    rcases le_or_gt 0 z.im with h | h
    · exact ⟨z.im, h, hz⟩
    · refine ⟨-z.im, by linarith, ?_⟩
      rw [Qboth_neg_y, hz, map_zero]
  choose y hy0 hyz using hex
  -- the cover confines every zero to the excluded tile, hence bounds `|y|` uniformly
  have hE : ∀ n, InEB (u n) (y n) := by
    intro n
    by_contra hcon
    exact (Qboth_ne_zero_cover (huge n) (le_of_lt (hu n).2.1) (hy0 n) hcon L hL) (hyz n)
  have hyb : ∀ n, y n ∈ Set.Icc (1 - (gridRhoB : ℝ)) (1 + (gridRhoB : ℝ)) := by
    intro n
    obtain ⟨-, -, h1, h2⟩ := hE n
    exact ⟨h1, h2⟩
  -- extract a convergent subsequence of the `y`'s
  obtain ⟨ystar, -, φ, hφ, hφlim⟩ := isCompact_Icc.tendsto_subseq (x := y) hyb
  have hylim : Tendsto (fun n => y (φ n)) atTop (𝓝 ystar) := hφlim
  have hulim : Tendsto (fun n => u (φ n)) atTop (𝓝 A) := ht.comp hφ.tendsto_atTop
  have hpair : Tendsto (fun n => (u (φ n), y (φ n))) atTop (𝓝 (A, ystar)) :=
    hulim.prodMk_nhds hylim
  have hcont : Tendsto (fun n => Qboth ((u (φ n) : ℝ) : ℂ) (I * ((y (φ n) : ℝ) : ℂ)) L)
      atTop (𝓝 (Qboth ((A : ℝ) : ℂ) (I * ((ystar : ℝ) : ℂ)) L)) :=
    Tendsto.comp (g := fun p : ℝ × ℝ => Qboth ((p.1 : ℝ) : ℂ) (I * ((p.2 : ℝ) : ℂ)) L)
      (f := fun n => (u (φ n), y (φ n)))
      ((Qboth_real_continuous L).tendsto (A, ystar)) hpair
  have hzerofun : (fun n => Qboth ((u (φ n) : ℝ) : ℂ) (I * ((y (φ n) : ℝ) : ℂ)) L) = fun _ => 0 := by
    funext n
    exact hyz (φ n)
  have hlimit : Tendsto (fun n => Qboth ((u (φ n) : ℝ) : ℂ) (I * ((y (φ n) : ℝ) : ℂ)) L)
      atTop (𝓝 0) := by
    rw [hzerofun]
    exact tendsto_const_nhds
  have hzero : Qboth ((A : ℝ) : ℂ) (I * ((ystar : ℝ) : ℂ)) L = 0 :=
    tendsto_nhds_unique hcont hlimit
  refine ⟨?_, hA1, I * ((ystar : ℝ) : ℂ), by simp, hzero⟩
  exact lt_of_lt_of_le gridLoB_pos (ge_of_tendsto' ht huge)

/-! ### Attainment of the last crossing -/

/-- **The last crossing is attained above `gridLoB`.**  If `SigmaBoth L` has a point `≥ gridLoB`,
then `a_both(L)` itself is a crossing coupling. -/
theorem sSup_SigmaBoth_mem {a0 : ℝ} (hcrit : IsACritical a0) {L : ℕ} (hL : 1 ≤ L)
    (hne : (Criterion.SigmaBoth L ∩ Set.Ici (gridLoB : ℝ)).Nonempty) :
    Criterion.aFBoth L ∈ Criterion.SigmaBoth L := by
  have hsub : ∀ a ∈ Criterion.SigmaBoth L, a ≤ a0 :=
    fun a ha => (SigmaBoth_subset_lt hcrit L ha).le
  have hbddS : BddAbove (Criterion.SigmaBoth L) := ⟨a0, hsub⟩
  have hbddT : BddAbove (Criterion.SigmaBoth L ∩ Set.Ici (gridLoB : ℝ)) :=
    ⟨a0, fun a ha => hsub a ha.1⟩
  -- a sequence in the upper part converging up to its supremum
  have hex : ∀ n : ℕ, ∃ a ∈ Criterion.SigmaBoth L ∩ Set.Ici (gridLoB : ℝ),
      sSup (Criterion.SigmaBoth L ∩ Set.Ici (gridLoB : ℝ)) - 1 / ((n : ℝ) + 1) < a := by
    intro n
    refine exists_lt_of_lt_csSup hne ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose a ha hagt using hex
  have hmem : ∀ n, a n ∈ Criterion.SigmaBoth L := fun n => (ha n).1
  have hge : ∀ n, (gridLoB : ℝ) ≤ a n := fun n => (ha n).2
  have hle : ∀ n, a n ≤ sSup (Criterion.SigmaBoth L ∩ Set.Ici (gridLoB : ℝ)) :=
    fun n => le_csSup hbddT (ha n)
  have htend : Tendsto a atTop (𝓝 (sSup (Criterion.SigmaBoth L ∩ Set.Ici (gridLoB : ℝ)))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds (fun n => (hagt n).le) hle
    have h1 : Tendsto (fun n : ℕ => sSup (Criterion.SigmaBoth L ∩ Set.Ici (gridLoB : ℝ))
        - 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (sSup (Criterion.SigmaBoth L ∩ Set.Ici (gridLoB : ℝ)) - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h1
  have hsup_le : sSup (Criterion.SigmaBoth L ∩ Set.Ici (gridLoB : ℝ)) ≤ a0 :=
    csSup_le hne (fun b hb => hsub b hb.1)
  have hTmem : sSup (Criterion.SigmaBoth L ∩ Set.Ici (gridLoB : ℝ)) ∈ Criterion.SigmaBoth L :=
    mem_SigmaBoth_of_tendsto hL hmem hge htend (lt_of_le_of_lt hsup_le hcrit.2.1)
  -- the two suprema coincide
  have hgeT : (gridLoB : ℝ) ≤ sSup (Criterion.SigmaBoth L ∩ Set.Ici (gridLoB : ℝ)) := by
    obtain ⟨b, hb⟩ := hne
    exact le_trans hb.2 (le_csSup hbddT hb)
  have h1 : sSup (Criterion.SigmaBoth L) ≤ sSup (Criterion.SigmaBoth L ∩ Set.Ici (gridLoB : ℝ)) := by
    refine csSup_le ⟨_, hTmem⟩ (fun b hb => ?_)
    by_cases h : (gridLoB : ℝ) ≤ b
    · exact le_csSup hbddT ⟨hb, h⟩
    · exact le_trans (le_of_lt (not_le.mp h)) hgeT
  have h2 : sSup (Criterion.SigmaBoth L ∩ Set.Ici (gridLoB : ℝ)) ≤ sSup (Criterion.SigmaBoth L) :=
    csSup_le hne (fun b hb => le_csSup hbddS hb.1)
  have heq : sSup (Criterion.SigmaBoth L) = sSup (Criterion.SigmaBoth L ∩ Set.Ici (gridLoB : ℝ)) :=
    le_antisymm h1 h2
  unfold Criterion.aFBoth
  rw [heq]
  exact hTmem

/-! ### The unconditional threshold -/

/-- **`a_both(L) < a_c*` for every width `L`, unconditionally.**  If the crossing set has no point
above `gridLoB` then `a_both(L) ≤ gridLoB < a_c*`; otherwise the supremum is an attained crossing
(`sSup_SigmaBoth_mem`) and `SigmaBoth_subset_lt` gives strictness. -/
theorem aFBoth_lt {a0 : ℝ} (hcrit : IsACritical a0) (L : ℕ) : Criterion.aFBoth L < a0 := by
  rcases Nat.eq_zero_or_pos L with h0 | hL
  · subst h0
    unfold Criterion.aFBoth
    rw [SigmaBoth_zero, Real.sSup_empty]
    exact hcrit.1
  · rcases (Criterion.SigmaBoth L ∩ Set.Ici (gridLoB : ℝ)).eq_empty_or_nonempty with hT | hne
    · have hle : Criterion.aFBoth L ≤ (gridLoB : ℝ) := by
        unfold Criterion.aFBoth
        rcases (Criterion.SigmaBoth L).eq_empty_or_nonempty with hS | hS
        · rw [hS, Real.sSup_empty]
          exact gridLoB_pos.le
        · refine csSup_le hS (fun b hb => ?_)
          by_contra hcon
          have hmem : b ∈ Criterion.SigmaBoth L ∩ Set.Ici (gridLoB : ℝ) :=
            ⟨hb, le_of_lt (not_le.mp hcon)⟩
          rw [hT] at hmem
          exact hmem
      exact lt_of_le_of_lt hle (gridLoB_lt_astar hcrit)
    · unfold Criterion.aFBoth
      exact SigmaBoth_subset_lt hcrit L (sSup_SigmaBoth_mem hcrit hL hne)

/-- **`thm:both`, both-fixed ends: the threshold form, unconditional.**  For every critical
coupling `a0`, (i) `Qboth_L(iy) ≠ 0` for every `a ∈ [a0,1]`, real `y` and `L ≥ 1`, and
(ii) `a_both(L) < a0` for every `L`. -/
theorem both_threshold {a0 : ℝ} (hcrit : IsACritical a0) :
    (∀ (a y : ℝ) (L : ℕ), a0 ≤ a → a ≤ 1 → 1 ≤ L → Qboth (a : ℂ) (I * y) L ≠ 0) ∧
      (∀ L : ℕ, Criterion.aFBoth L < a0) :=
  ⟨fun _a _y _L ha ha1 hL => Qboth_ne_zero_all hcrit ha ha1 hL, fun L => aFBoth_lt hcrit L⟩

end FixedEndCylinder
end SteinGate
