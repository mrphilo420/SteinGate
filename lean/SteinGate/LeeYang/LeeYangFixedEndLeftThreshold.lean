/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Left-fixed cylinders: the unconditional strict threshold `a_f(L) < a_c*`

The left-fixed cover `coverAll : Cover m2Iface` (`LeeYangFixedEndCoverAll.lean`) proves that,
for `a ≥ gridLo = 863785/10⁶`, every imaginary-axis zero of `Qleft_L` lies in the excluded tile

`E = [gridLo, gridLo + 10⁻⁶] × [1 - 10⁻⁶, 1 + 10⁻⁶]`,

hence satisfies `1 - 10⁻⁶ ≤ |y| ≤ 1 + 10⁻⁶` — a compact interval independent of `L` and `a`.
The non-vanishing theorem `Qleft_ne_zero_left_ge_astar_all` then gives
`SigmaLeft L ⊆ (-∞, a_c*)` and `a_f(L) ≤ a_c*`.  What was missing (and is closed here) is
*strictness*: `a_f(L) < a_c*` for every width.

The argument is the left-fixed mirror of `LeeYangFixedEndBothThreshold.lean`:

* `Qleft_real_continuous` — joint continuity of `(a,y) ↦ Qleft a (I*y) L`;
* `SigmaLeft_subset_lt` — every crossing coupling is below `a_c*`;
* `mem_SigmaLeft_of_tendsto` — `SigmaLeft L` is sequentially closed above `gridLo`
  (conjugation `Qleft_neg_y` handles `y < 0`; a convergent subsequence of the `|y|`'s plus
  continuity gives the limit zero);
* `sSup_SigmaLeft_mem` — if `SigmaLeft L` has a point `≥ gridLo`, its supremum is attained;
* `aFLeft_lt` — **`a_f(L) < a_c*` for every `L ≥ 1`**, unconditionally;
* `left_threshold` — the threshold form of `thm:kappa` / `cor:kappa`.

No `sorry`, no `native_decide`, no new axiom.
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverAll
import SteinGate.LeeYang.LeeYangFixedEndCriterion
import SteinGate.LeeYang.LeeYangFixedEndBothThreshold

set_option maxHeartbeats 4000000

namespace SteinGate
namespace FixedEndCylinder

open Complex Filter Topology

/-! ### The cover's lower end is strictly below the critical coupling -/

/-- `gridLo = 863785/10⁶ > 0`. -/
theorem gridLo_pos : (0 : ℝ) < (gridLo : ℝ) := by
  norm_num [gridLo]

/-- **`a_c* > gridLo` (strict).**  The left cover starts at `gridLo = 0.863785`, well below
`gridLoB = 0.863785056687024`, and `gridLoB < a_c*` (`gridLoB_lt_astar`). -/
theorem gridLo_lt_astar {a0 : ℝ} (hcrit : IsACritical a0) : (gridLo : ℝ) < a0 := by
  have h1 : (gridLo : ℝ) < (gridLoB : ℝ) := by
    norm_num [gridLo, gridLoB]
  exact lt_trans h1 (gridLoB_lt_astar hcrit)

/-! ### Continuity of `(a, y) ↦ Qleft a (I*y) L` -/

/-- Continuity of `(a, y) ↦ Qleft a (I*y) L` on the real plane. -/
theorem Qleft_real_continuous (L : ℕ) :
    Continuous fun p : ℝ × ℝ => Qleft ((p.1 : ℝ) : ℂ) (I * ((p.2 : ℝ) : ℂ)) L :=
  Continuous.comp (g := fun p : ℂ × ℂ => Qleft p.1 p.2 L)
    (f := fun p : ℝ × ℝ => (((p.1 : ℝ) : ℂ), I * ((p.2 : ℝ) : ℂ)))
    (LastCrossingAux.Qleft_continuous L) (by fun_prop)

/-! ### Every crossing coupling lies below `a_c*` -/

/-- **`SigmaLeft L ⊆ (-∞, a_c*)`.**  If `Qleft_L` has a purely imaginary zero at coupling
`a ∈ (0,1)`, then `a < a0` for every critical coupling `a0`. -/
theorem SigmaLeft_subset_lt {a0 : ℝ} (hcrit : IsACritical a0) {L : ℕ} (hL : 1 ≤ L) :
    Criterion.SigmaLeft L ⊆ {a : ℝ | a < a0} := by
  intro a ha
  obtain ⟨h0, h1, z, hzre, hz⟩ := ha
  by_contra hcon
  have hcon' : a0 ≤ a := le_of_not_gt hcon
  have hz' : z = I * (z.im : ℂ) := by
    apply Complex.ext <;> simp [hzre]
  rw [hz'] at hz
  exact Qleft_ne_zero_left_ge_astar_all hcrit hcon' (le_of_lt h1) z.im hL hz

/-! ### Closedness of the crossing set above `gridLo` -/

/-- **`SigmaLeft L` is closed above `gridLo`.**  If `u n → A` with `u n ≥ gridLo` and each
`u n` a crossing coupling of width `L ≥ 1`, and `A < 1`, then `A` is a crossing coupling.

Each crossing has a purely imaginary zero `I*(y n)`; replacing `y n` by `|y n|` (conjugation)
and applying the cover outside the excluded tile forces `|y n| ∈ [1 - 10⁻⁶, 1 + 10⁻⁶]`.  A
convergent subsequence of the `|y n|` combined with continuity of `Qleft` gives a zero at `A`. -/
theorem mem_SigmaLeft_of_tendsto {L : ℕ} (hL : 1 ≤ L) {u : ℕ → ℝ} {A : ℝ}
    (hu : ∀ n, u n ∈ Criterion.SigmaLeft L) (huge : ∀ n, (gridLo : ℝ) ≤ u n)
    (ht : Tendsto u atTop (𝓝 A)) (hA1 : A < 1) :
    A ∈ Criterion.SigmaLeft L := by
  -- a nonnegative imaginary coordinate of a zero
  have hex : ∀ n, ∃ y : ℝ, 0 ≤ y ∧ Qleft ((u n : ℝ) : ℂ) (I * (y : ℂ)) L = 0 := by
    intro n
    obtain ⟨-, -, z, hzre, hz⟩ := hu n
    have hz' : z = I * (z.im : ℂ) := by
      apply Complex.ext <;> simp [hzre]
    rw [hz'] at hz
    rcases le_or_gt 0 z.im with h | h
    · exact ⟨z.im, h, hz⟩
    · refine ⟨-z.im, by linarith, ?_⟩
      rw [Qleft_neg_y (u n) z.im hL, hz, map_zero]
  choose y hy0 hyz using hex
  -- the cover confines every zero to the excluded tile, hence bounds `|y|` uniformly
  have hE : ∀ n, InE (u n) (y n) := by
    intro n
    by_contra hcon
    exact (Cover.ne_zero coverAll (huge n) (le_of_lt (hu n).2.1) (hy0 n) hcon L hL) (hyz n)
  have hyb : ∀ n, y n ∈ Set.Icc (1 - (gridRho : ℝ)) (1 + (gridRho : ℝ)) := by
    intro n
    obtain ⟨-, -, h1, h2⟩ := hE n
    exact ⟨h1, h2⟩
  -- extract a convergent subsequence of the `y`'s
  obtain ⟨ystar, -, φ, hφ, hφlim⟩ := isCompact_Icc.tendsto_subseq (x := y) hyb
  have hylim : Tendsto (fun n => y (φ n)) atTop (𝓝 ystar) := hφlim
  have hulim : Tendsto (fun n => u (φ n)) atTop (𝓝 A) := ht.comp hφ.tendsto_atTop
  have hpair : Tendsto (fun n => (u (φ n), y (φ n))) atTop (𝓝 (A, ystar)) :=
    hulim.prodMk_nhds hylim
  have hcont : Tendsto (fun n => Qleft ((u (φ n) : ℝ) : ℂ) (I * ((y (φ n) : ℝ) : ℂ)) L)
      atTop (𝓝 (Qleft ((A : ℝ) : ℂ) (I * ((ystar : ℝ) : ℂ)) L)) :=
    Tendsto.comp (g := fun p : ℝ × ℝ => Qleft ((p.1 : ℝ) : ℂ) (I * ((p.2 : ℝ) : ℂ)) L)
      (f := fun n => (u (φ n), y (φ n)))
      ((Qleft_real_continuous L).tendsto (A, ystar)) hpair
  have hzerofun : (fun n => Qleft ((u (φ n) : ℝ) : ℂ) (I * ((y (φ n) : ℝ) : ℂ)) L) = fun _ => 0 := by
    funext n
    exact hyz (φ n)
  have hlimit : Tendsto (fun n => Qleft ((u (φ n) : ℝ) : ℂ) (I * ((y (φ n) : ℝ) : ℂ)) L)
      atTop (𝓝 0) := by
    rw [hzerofun]
    exact tendsto_const_nhds
  have hzero : Qleft ((A : ℝ) : ℂ) (I * ((ystar : ℝ) : ℂ)) L = 0 :=
    tendsto_nhds_unique hcont hlimit
  refine ⟨?_, hA1, I * ((ystar : ℝ) : ℂ), by simp, hzero⟩
  exact lt_of_lt_of_le gridLo_pos (ge_of_tendsto' ht huge)

/-! ### Attainment of the last crossing -/

/-- **The last crossing is attained above `gridLo`.**  If `SigmaLeft L` has a point
`≥ gridLo`, then `a_f(L)` itself is a crossing coupling. -/
theorem sSup_SigmaLeft_mem {a0 : ℝ} (hcrit : IsACritical a0) {L : ℕ} (hL : 1 ≤ L)
    (hne : (Criterion.SigmaLeft L ∩ Set.Ici (gridLo : ℝ)).Nonempty) :
    Criterion.aFLeft L ∈ Criterion.SigmaLeft L := by
  have hsub : ∀ a ∈ Criterion.SigmaLeft L, a ≤ a0 :=
    fun a ha => (SigmaLeft_subset_lt hcrit hL ha).le
  have hbddS : BddAbove (Criterion.SigmaLeft L) := ⟨a0, hsub⟩
  have hbddT : BddAbove (Criterion.SigmaLeft L ∩ Set.Ici (gridLo : ℝ)) :=
    ⟨a0, fun a ha => hsub a ha.1⟩
  -- a sequence in the upper part converging up to its supremum
  have hex : ∀ n : ℕ, ∃ a ∈ Criterion.SigmaLeft L ∩ Set.Ici (gridLo : ℝ),
      sSup (Criterion.SigmaLeft L ∩ Set.Ici (gridLo : ℝ)) - 1 / ((n : ℝ) + 1) < a := by
    intro n
    refine exists_lt_of_lt_csSup hne ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose a ha hagt using hex
  have hmem : ∀ n, a n ∈ Criterion.SigmaLeft L := fun n => (ha n).1
  have hge : ∀ n, (gridLo : ℝ) ≤ a n := fun n => (ha n).2
  have hle : ∀ n, a n ≤ sSup (Criterion.SigmaLeft L ∩ Set.Ici (gridLo : ℝ)) :=
    fun n => le_csSup hbddT (ha n)
  have htend : Tendsto a atTop (𝓝 (sSup (Criterion.SigmaLeft L ∩ Set.Ici (gridLo : ℝ)))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds (fun n => (hagt n).le) hle
    have h1 : Tendsto (fun n : ℕ => sSup (Criterion.SigmaLeft L ∩ Set.Ici (gridLo : ℝ))
        - 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (sSup (Criterion.SigmaLeft L ∩ Set.Ici (gridLo : ℝ)) - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h1
  have hsup_le : sSup (Criterion.SigmaLeft L ∩ Set.Ici (gridLo : ℝ)) ≤ a0 :=
    csSup_le hne (fun b hb => hsub b hb.1)
  have hTmem : sSup (Criterion.SigmaLeft L ∩ Set.Ici (gridLo : ℝ)) ∈ Criterion.SigmaLeft L :=
    mem_SigmaLeft_of_tendsto hL hmem hge htend (lt_of_le_of_lt hsup_le hcrit.2.1)
  -- the two suprema coincide
  have hgeT : (gridLo : ℝ) ≤ sSup (Criterion.SigmaLeft L ∩ Set.Ici (gridLo : ℝ)) := by
    obtain ⟨b, hb⟩ := hne
    exact le_trans hb.2 (le_csSup hbddT hb)
  have h1 : sSup (Criterion.SigmaLeft L) ≤ sSup (Criterion.SigmaLeft L ∩ Set.Ici (gridLo : ℝ)) := by
    refine csSup_le ⟨_, hTmem⟩ (fun b hb => ?_)
    by_cases h : (gridLo : ℝ) ≤ b
    · exact le_csSup hbddT ⟨hb, h⟩
    · exact le_trans (le_of_lt (not_le.mp h)) hgeT
  have h2 : sSup (Criterion.SigmaLeft L ∩ Set.Ici (gridLo : ℝ)) ≤ sSup (Criterion.SigmaLeft L) :=
    csSup_le hne (fun b hb => le_csSup hbddS hb.1)
  have heq : sSup (Criterion.SigmaLeft L) = sSup (Criterion.SigmaLeft L ∩ Set.Ici (gridLo : ℝ)) :=
    le_antisymm h1 h2
  unfold Criterion.aFLeft
  rw [heq]
  exact hTmem

/-! ### The unconditional threshold -/

/-- **`a_f(L) < a_c*` for every width `L ≥ 1`, unconditionally.**  If the crossing set has no
point above `gridLo` then `a_f(L) ≤ gridLo < a_c*`; otherwise the supremum is an attained
crossing (`sSup_SigmaLeft_mem`) and `SigmaLeft_subset_lt` gives strictness. -/
theorem aFLeft_lt {a0 : ℝ} (hcrit : IsACritical a0) {L : ℕ} (hL : 1 ≤ L) :
    Criterion.aFLeft L < a0 := by
  rcases (Criterion.SigmaLeft L ∩ Set.Ici (gridLo : ℝ)).eq_empty_or_nonempty with hT | hne
  · have hle : Criterion.aFLeft L ≤ (gridLo : ℝ) := by
      unfold Criterion.aFLeft
      rcases (Criterion.SigmaLeft L).eq_empty_or_nonempty with hS | hS
      · rw [hS, Real.sSup_empty]
        exact gridLo_pos.le
      · refine csSup_le hS (fun b hb => ?_)
        by_contra hcon
        have hmem : b ∈ Criterion.SigmaLeft L ∩ Set.Ici (gridLo : ℝ) :=
          ⟨hb, le_of_lt (not_le.mp hcon)⟩
        rw [hT] at hmem
        exact hmem
    exact lt_of_le_of_lt hle (gridLo_lt_astar hcrit)
  · exact SigmaLeft_subset_lt hcrit hL (sSup_SigmaLeft_mem hcrit hL hne)

/-- **`thm:kappa` / `cor:kappa`, left-fixed ends: the threshold form, unconditional.**  For
every critical coupling `a0`, (i) `Qleft_L(iy) ≠ 0` for every `a ∈ [a0,1]`, real `y` and
`L ≥ 1`, and (ii) `a_f(L) < a0` for every `L ≥ 1`. -/
theorem left_threshold {a0 : ℝ} (hcrit : IsACritical a0) :
    (∀ (a y : ℝ) (L : ℕ), a0 ≤ a → a ≤ 1 → 1 ≤ L → Qleft (a : ℂ) (I * y) L ≠ 0) ∧
      (∀ L : ℕ, 1 ≤ L → Criterion.aFLeft L < a0) :=
  ⟨fun _a _y _L ha ha1 hL => Qleft_ne_zero_left_ge_astar_all hcrit ha ha1 _y hL,
    fun _L hL => aFLeft_lt hcrit hL⟩

end FixedEndCylinder
end SteinGate
