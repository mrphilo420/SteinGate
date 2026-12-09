/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Both-fixed ends: coverage framework for the certified cover of `{(a,y)}`

Formalizes the *tiling* half of the global cover for the both-fixed theorem
(`Qboth a (I*y) L ≠ 0`), the analogue of `LeeYangFixedEndCoverTree` for `Qleft`.

* `BCell` : a rational box tagged with its method: `m1` (`M1DataB`, coordinates `(a,y)`),
  `sc` (`M1ScaledDataB`, coordinates `(a,v)`, `v = 1/y`) or `m2` (`M2DataB`, coordinates `(a,y)`);
  the checkers and their soundness are those of `LeeYangFixedEndBothChecker`.
* `BTree` : a bisection tree (splits in `a` or in the second coordinate at a rational `m`),
  `BTree.check` verifies by *rational comparisons only* that the leaves tile the root box exactly
  and that every leaf cell passes its checker.  `BTree.sound` : any real point of the root box lies
  in a leaf whose checker passed.
* `BTree.check_splitA` / `BTree.check_splitP` : gluing lemmas for subtree-wise kernel checks.
* The initial grid (`gen_cover.py`), `gridTilesB`, and `grid_coverB` : the grid tiles cover
  `R = [lo,1] × [0,∞)` minus the exclusion box `E` (`y ≤ 4` in `(a,y)`, `y > 4` in `(a,v)`),
  with `lo = 863785056687024/10^15` and `rho = 1/10^12`.
* `BCover` : a list of `BRoot`s (one tree per grid tile) with two Boolean certificates
  (`roots.all BRoot.check`, `gridCoveredB roots`), both kernel-decidable;
  `BCover.ne_zero` : `Qboth a (I*y) L ≠ 0` on `R \ E`.

The grid constants differ from the left-fixed cover (`gridLo = 863785/10^6`, `rho = 10^-6`), so
the grid definitions are duplicated here with a `B` suffix.  The glue lemmas `pairs_exists` and the
box type `Box` are reused from `LeeYangFixedEndCoverTree`.
-/
import SteinGate.LeeYang.LeeYangFixedEndBothChecker
import SteinGate.LeeYang.LeeYangFixedEndCoverTree

namespace SteinGate
namespace FixedEndCylinder
open Complex

/-! ### Cells -/

/-- A both-fixed cell tagged with its method. -/
inductive BCell where
  | m1 (d : M1DataB)
  | sc (d : M1ScaledDataB)
  | m2 (d : M2DataB)

namespace BCell

/-- `true` iff the second coordinate is `v = 1/y`. -/
def large : BCell → Bool
  | .sc _ => true
  | _ => false

/-- The rational box of a cell, in its own coordinates. -/
def box : BCell → Box
  | .m1 d => ⟨d.alo, d.ahi, d.ylo, d.yhi⟩
  | .sc d => ⟨d.alo, d.ahi, d.vlo, d.vhi⟩
  | .m2 d => ⟨d.base.box.alo, d.base.box.ahi, d.base.box.ylo, d.base.box.yhi⟩

/-- The Boolean acceptance test of a cell. -/
def check : BCell → Bool
  | .m1 d => d.check
  | .sc d => d.check
  | .m2 d => d.check

/-- The point `(a,y)` lies in the cell (in the cell's own coordinates). -/
def Contains (c : BCell) (a y : ℝ) : Prop :=
  (c.box).alo ≤ a ∧ a ≤ (c.box).ahi ∧
  (c.large = false → (c.box).plo ≤ y ∧ y ≤ (c.box).phi) ∧
  (c.large = true → 0 < y ∧ (c.box).plo ≤ y⁻¹ ∧ y⁻¹ ≤ (c.box).phi)

theorem sound (c : BCell) (h : c.check = true) {a y : ℝ}
    (hc : c.Contains a y) : ∀ L : ℕ, 1 ≤ L → Qboth (a : ℂ) (Complex.I * y) L ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  cases c with
  | m1 d =>
    obtain ⟨h5, h6⟩ := h3 rfl
    exact M1DataB.check_sound d h a y ⟨h1, h2⟩ ⟨h5, h6⟩
  | sc d =>
    obtain ⟨hy, h5, h6⟩ := h4 rfl
    exact M1ScaledDataB.check_sound d h a y hy ⟨h1, h2⟩ ⟨h5, h6⟩
  | m2 d =>
    obtain ⟨h5, h6⟩ := h3 rfl
    exact M2DataB.check_sound d h a y ⟨⟨h1, h2⟩, ⟨h5, h6⟩⟩

end BCell

/-! ### Bisection trees -/

/-- Bisection tree whose leaves are both-fixed cells. -/
inductive BTree where
  | leaf (c : BCell)
  | splitA (m : ℚ) (l r : BTree)
  | splitP (m : ℚ) (l r : BTree)

namespace BTree

/-- `t.check co bx`: the leaves of `t` tile `bx` exactly (splits at rational `m` inside the
box), each leaf has exactly its sub-box, coordinate mode `co`, and passes its checker. -/
def check : BTree → Bool → Box → Bool
  | .leaf c, co, bx => (c.large == co) && decide (c.box = bx) && c.check
  | .splitA m l r, co, bx =>
      decide (bx.alo ≤ m ∧ m ≤ bx.ahi) && l.check co { bx with ahi := m } &&
        r.check co { bx with alo := m }
  | .splitP m l r, co, bx =>
      decide (bx.plo ≤ m ∧ m ≤ bx.phi) && l.check co { bx with phi := m } &&
        r.check co { bx with plo := m }

theorem sound (t : BTree) :
    ∀ (co : Bool) (bx : Box), t.check co bx = true → ∀ a p : ℝ, (bx.alo : ℝ) ≤ a → a ≤ bx.ahi →
      (bx.plo : ℝ) ≤ p → p ≤ bx.phi →
      ∃ c : BCell, c.large = co ∧ c.check = true ∧ ((c.box).alo : ℝ) ≤ a ∧
        a ≤ (c.box).ahi ∧ ((c.box).plo : ℝ) ≤ p ∧ p ≤ (c.box).phi := by
  induction t with
  | leaf c =>
    intro co bx h a p h1 h2 h3 h4
    simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hb⟩, hc⟩ := h
    subst hb
    exact ⟨c, hl, hc, h1, h2, h3, h4⟩
  | splitA m l r ihl ihr =>
    intro co bx h a p h1 h2 h3 h4
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hm1, hm2⟩, hl⟩, hr⟩ := h
    rcases le_total a (m : ℝ) with ha | ha
    · exact ihl co _ hl a p h1 ha h3 h4
    · exact ihr co _ hr a p ha h2 h3 h4
  | splitP m l r ihl ihr =>
    intro co bx h a p h1 h2 h3 h4
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hm1, hm2⟩, hl⟩, hr⟩ := h
    rcases le_total p (m : ℝ) with hp | hp
    · exact ihl co _ hl a p h1 h2 h3 hp
    · exact ihr co _ hr a p h1 h2 hp h4

/-- Gluing lemma: a split in `a` passes as soon as the split point is inside the box and both
children pass on their sub-boxes.  Used to check large bisection trees as many small
`decide +kernel` obligations (one per subtree module). -/
theorem check_splitA {co : Bool} {bx : Box} {m : ℚ} {l r : BTree}
    (h : decide (bx.alo ≤ m ∧ m ≤ bx.ahi) = true)
    (hl : l.check co { bx with ahi := m } = true)
    (hr : r.check co { bx with alo := m } = true) :
    (BTree.splitA m l r).check co bx = true := by
  simp only [check, Bool.and_eq_true]
  exact ⟨⟨h, hl⟩, hr⟩

/-- Gluing lemma: a split in the second coordinate. -/
theorem check_splitP {co : Bool} {bx : Box} {m : ℚ} {l r : BTree}
    (h : decide (bx.plo ≤ m ∧ m ≤ bx.phi) = true)
    (hl : l.check co { bx with phi := m } = true)
    (hr : r.check co { bx with plo := m } = true) :
    (BTree.splitP m l r).check co bx = true := by
  simp only [check, Bool.and_eq_true]
  exact ⟨⟨h, hl⟩, hr⟩

end BTree

/-- A root: one tree for one initial grid tile `bx` in coordinate mode `co`. -/
structure BRoot where
  co : Bool
  bx : Box
  t : BTree

/-- The Boolean acceptance test of a root. -/
def BRoot.check (r : BRoot) : Bool := r.t.check r.co r.bx

/-! ### The initial grid of `gen_cover.py` (both-fixed constants)

`lo = 863785056687024/10^15 < a_c* < lo + 10^-16`, `rho = 10^-12`; the exclusion box is
`[lo, lo+rho] × [1-rho, 1+rho]`.  Everything below is a rational transcription of the grid used by
`gen_cover.py` / `check_tiling.py`. -/

/-- Lower end of the `a`-range: `lo ≤ a0` for every critical `a0`. -/
def gridLoB : ℚ := 863785056687024 / 1000000000000000
/-- Half-width of the exclusion box. -/
def gridRhoB : ℚ := 1 / 1000000000000
def gridAHB : ℚ := gridLoB + gridRhoB

/-- `a`-grid after `gridLoB`: `AH, AH+(1-AH)k/8 (k=1..8)`. -/
def aTailB : List ℚ :=
  gridAHB :: (List.range 8).map (fun k => gridAHB + (1 - gridAHB) * ((k + 1 : ℕ) : ℚ) / 8)
/-- `y`-grid after `0`: `(1-ρ)k/8 (k=1..8)`, then `1+ρ+(4-1-ρ)k/8 (k=0..8)`. -/
def yTailB : List ℚ := (List.range 8).map (fun k => (1 - gridRhoB) * ((k + 1 : ℕ) : ℚ) / 8) ++
  (List.range 9).map (fun k => 1 + gridRhoB + (4 - 1 - gridRhoB) * (k : ℚ) / 8)
/-- `v`-grid after `0`: `k/32`, `k=1..8` (so `v ∈ [0,1/4]`). -/
def vTailB : List ℚ := (List.range 8).map (fun k => ((k + 1 : ℕ) : ℚ) / 32)

theorem aTailB_ne : aTailB ≠ [] := by decide
theorem yTailB_ne : yTailB ≠ [] := by decide
theorem vTailB_ne : vTailB ≠ [] := by decide
theorem aTailB_last : lastL gridLoB aTailB = 1 := by decide +kernel
theorem yTailB_last : lastL 0 yTailB = 4 := by decide +kernel
theorem vTailB_last : lastL 0 vTailB = 1 / 4 := by decide +kernel

/-- The excluded tile `[lo, lo+ρ] × [1-ρ, 1+ρ]`. -/
def isExclB (b : Box) : Bool :=
  decide (b.alo = gridLoB ∧ b.ahi = gridAHB ∧ b.plo = 1 - gridRhoB ∧ b.phi = 1 + gridRhoB)

def midTilesB : List Box :=
  ((pairs gridLoB aTailB).flatMap fun u => (pairs 0 yTailB).map fun w => (⟨u.1, u.2, w.1, w.2⟩ : Box)).filter
    (fun b => !isExclB b)

def largeTilesB : List Box :=
  (pairs gridLoB aTailB).flatMap fun u => (pairs 0 vTailB).map fun w => (⟨u.1, u.2, w.1, w.2⟩ : Box)

/-- All initial grid tiles with their coordinate mode (`false` = `(a,y)`, `true` = `(a,v)`). -/
def gridTilesB : List (Bool × Box) :=
  midTilesB.map (fun b => (false, b)) ++ largeTilesB.map (fun b => (true, b))

/-- Boolean certificate: every grid tile is a root. -/
def gridCoveredB (roots : List BRoot) : Bool :=
  gridTilesB.all fun t => roots.any fun r => (r.co == t.1) && decide (r.bx = t.2)

/-- The exclusion box `E = [lo, lo+ρ] × [1-ρ, 1+ρ]`. -/
def InEB (a y : ℝ) : Prop :=
  (gridLoB : ℝ) ≤ a ∧ a ≤ gridLoB + gridRhoB ∧ 1 - (gridRhoB : ℝ) ≤ y ∧ y ≤ 1 + gridRhoB

/-- Grid coverage: every point of `[lo,1] × [0,∞)` outside the exclusion box lies in a grid tile
(in the tile's own coordinates). -/
theorem grid_coverB (a y : ℝ) (ha : (gridLoB : ℝ) ≤ a) (ha1 : a ≤ 1) (hy : 0 ≤ y)
    (hE : ¬ InEB a y) :
    ∃ t ∈ gridTilesB, (t.2.alo : ℝ) ≤ a ∧ a ≤ t.2.ahi ∧
      (t.1 = false → (t.2.plo : ℝ) ≤ y ∧ y ≤ t.2.phi) ∧
      (t.1 = true → 0 < y ∧ (t.2.plo : ℝ) ≤ y⁻¹ ∧ y⁻¹ ≤ t.2.phi) := by
  obtain ⟨u, hu, hu1, hu2⟩ := pairs_exists aTailB_ne ha (by rw [aTailB_last]; simpa using ha1)
  rcases le_or_gt y 4 with hy4 | hy4
  · obtain ⟨w, hw, hw1, hw2⟩ := pairs_exists yTailB_ne (p := 0) (by simpa using hy)
      (by rw [yTailB_last]; simpa using hy4)
    set b : Box := ⟨u.1, u.2, w.1, w.2⟩ with hb
    have hbmem : b ∈ (pairs gridLoB aTailB).flatMap fun u => (pairs 0 yTailB).map fun w => (⟨u.1, u.2, w.1, w.2⟩ : Box) := by
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨u, hu, w, hw, rfl⟩
    by_cases hex : isExclB b = true
    · exfalso
      apply hE
      simp only [isExclB, decide_eq_true_eq] at hex
      obtain ⟨e1, e2, e3, e4⟩ := hex
      simp only [hb] at e1 e2 e3 e4
      have h1' : (u.1 : ℝ) = gridLoB := by rw [e1]
      have h2' : (u.2 : ℝ) = gridAHB := by rw [e2]
      have e3' : (w.1 : ℝ) = 1 - gridRhoB := by rw [e3]; push_cast; rfl
      have e4' : (w.2 : ℝ) = 1 + gridRhoB := by rw [e4]; push_cast; rfl
      refine ⟨by linarith, ?_, by linarith, by linarith⟩
      have hge : (gridAHB : ℝ) = gridLoB + gridRhoB := by simp [gridAHB]
      linarith
    · refine ⟨(false, b), ?_, hu1, hu2, fun _ => ⟨hw1, hw2⟩, fun h => by simp at h⟩
      simp only [gridTilesB, List.mem_append, List.mem_map]
      left
      exact ⟨b, List.mem_filter.2 ⟨hbmem, by simpa using hex⟩, rfl⟩
  · have hy0 : 0 < y := by linarith
    have hv0 : 0 < y⁻¹ := inv_pos.2 hy0
    have hv1 : y⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ hy0 (by norm_num)]; norm_num; linarith
    obtain ⟨w, hw, hw1, hw2⟩ := pairs_exists vTailB_ne (p := 0) (x := y⁻¹) (by simpa using hv0.le)
      (by rw [vTailB_last]; simpa using hv1)
    set b : Box := ⟨u.1, u.2, w.1, w.2⟩ with hb
    refine ⟨(true, b), ?_, hu1, hu2, fun h => by simp at h, fun _ => ⟨hy0, hw1, hw2⟩⟩
    simp only [gridTilesB, List.mem_append, List.mem_map]
    right
    refine ⟨b, ?_, rfl⟩
    simp only [largeTilesB, List.mem_flatMap, List.mem_map]
    exact ⟨u, hu, w, hw, rfl⟩

/-- A cover: one tree per grid tile, both certificates Boolean. -/
structure BCover where
  roots : List BRoot
  ok : roots.all BRoot.check = true
  grid : gridCoveredB roots = true

/-- **Coverage lemma (both-fixed).**  If a cover exists then `Qboth a (I*y) L ≠ 0` for all `L ≥ 1`
and every `(a,y)` with `lo ≤ a ≤ 1`, `y ≥ 0`, `(a,y) ∉ E`. -/
theorem BCover.ne_zero (cv : BCover) {a y : ℝ}
    (ha : (gridLoB : ℝ) ≤ a) (ha1 : a ≤ 1) (hy : 0 ≤ y) (hE : ¬ InEB a y) :
    ∀ L : ℕ, 1 ≤ L → Qboth (a : ℂ) (Complex.I * y) L ≠ 0 := by
  obtain ⟨t, ht, h1, h2, h3, h4⟩ := grid_coverB a y ha ha1 hy hE
  have hg := List.all_eq_true.mp cv.grid t ht
  obtain ⟨r, hr, hr2⟩ := List.any_eq_true.mp hg
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr2
  obtain ⟨hco, hbx⟩ := hr2
  have hrc : r.t.check r.co r.bx = true := List.all_eq_true.mp cv.ok r hr
  have hco' : r.co = t.1 := by simpa using hco
  have e1 : (r.bx.alo : ℝ) ≤ a := by rw [hbx]; exact h1
  have e2 : a ≤ r.bx.ahi := by rw [hbx]; exact h2
  cases hc : t.1 with
  | false =>
    rw [hc] at hco'
    obtain ⟨hp1, hp2⟩ := h3 hc
    have hk : r.t.check false r.bx = true := by have h' := hrc; rw [hco'] at h'; exact h'
    obtain ⟨c, hcl, hcc, k1, k2, k3, k4⟩ := BTree.sound r.t false r.bx hk a y e1 e2
      (by rw [hbx]; exact hp1) (by rw [hbx]; exact hp2)
    exact BCell.sound c hcc ⟨k1, k2, fun _ => ⟨k3, k4⟩, fun h => by simp [hcl] at h⟩
  | true =>
    rw [hc] at hco'
    obtain ⟨hy0, hp1, hp2⟩ := h4 hc
    have hk : r.t.check true r.bx = true := by have h' := hrc; rw [hco'] at h'; exact h'
    obtain ⟨c, hcl, hcc, k1, k2, k3, k4⟩ := BTree.sound r.t true r.bx hk a y⁻¹ e1 e2
      (by rw [hbx]; exact hp1) (by rw [hbx]; exact hp2)
    exact BCell.sound c hcc ⟨k1, k2, fun h => by simp [hcl] at h, fun _ => ⟨hy0, k3, k4⟩⟩

theorem gridLoB_cast : ((gridLoB : ℚ) : ℝ) = 863785056687024 / 1000000000000000 := by
  simp [gridLoB]
theorem gridRhoB_cast : ((gridRhoB : ℚ) : ℝ) = 1 / 1000000000000 := by
  simp [gridRhoB]

end FixedEndCylinder
end SteinGate
