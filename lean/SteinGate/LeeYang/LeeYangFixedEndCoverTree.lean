/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Coverage framework for the computer-assisted cover of `{(a,y)}`

Formalizes the *tiling* half of the global cover of paper 19, Section 7.2.

* `Cell D` : a rational box tagged with its method: `m1` (`M1Data`, coordinates `(a,y)`),
  `sc` (`M1ScaledData`, coordinates `(a,v)`, `v = 1/y`) or `m2` (an abstract M2 datum, see
  `M2Iface`, whose soundness is a *hypothesis*; the concrete checker is written elsewhere).
* `Tree D` : a bisection tree (splits in `a` or in the second coordinate at a rational `m`),
  `Tree.check` verifies by *rational comparisons only* that the leaves tile the root box exactly
  and that every leaf cell passes its checker.  `Tree.sound` : any real point of the root box lies
  in a leaf whose checker passed.
* The initial grid of `run_global.py` (`initial_tiles(10^6, 4)`), `gridTiles`, and
  `grid_cover` : the grid tiles cover `R = [lo,1] × [0,∞)` minus the exclusion box `E`
  (`y ≤ 4` in `(a,y)`, `y > 4` in `(a,v)`).
* `Cover` : a list of `Root`s (one tree per grid tile) with two Boolean certificates
  (`roots.all Root.check`, `gridCovered roots`), both kernel-decidable;
  `Cover.ne_zero` : `Qleft a (I*y) L ≠ 0` on `R \ E`.
-/
import SteinGate.LeeYang.LeeYangFixedEndInvariantScaled

namespace SteinGate
namespace FixedEndCylinder
open Complex

/-- Rational box `[alo,ahi] × [plo,phi]`; `p` is `y` (mode `mid`) or `v = 1/y` (mode `large`). -/
structure Box where
  alo : ℚ
  ahi : ℚ
  plo : ℚ
  phi : ℚ
  deriving DecidableEq

/-- Interface for the (separately written) M2 cone checker: boxes, a Boolean check, and
soundness as a hypothesis. -/
structure M2Iface (D : Type) where
  box : D → Box
  check : D → Bool
  sound : ∀ d, check d = true → ∀ a y : ℝ, (box d).alo ≤ a → a ≤ (box d).ahi →
    (box d).plo ≤ y → y ≤ (box d).phi → ∀ L : ℕ, 1 ≤ L → Qleft (a : ℂ) (I * y) L ≠ 0

/-- Trivial interface with no M2 cells. -/
def M2Iface.none : M2Iface Empty where
  box e := nomatch e
  check e := nomatch e
  sound e := nomatch e

/-- A cell tagged with its method. -/
inductive Cell (D : Type) where
  | m1 (d : M1Data)
  | sc (d : M1ScaledData)
  | m2 (d : D)

namespace Cell
variable {D : Type}

/-- `true` iff the second coordinate is `v = 1/y`. -/
def large : Cell D → Bool
  | .sc _ => true
  | _ => false

def box (I : M2Iface D) : Cell D → Box
  | .m1 d => ⟨d.alo, d.ahi, d.ylo, d.yhi⟩
  | .sc d => ⟨d.alo, d.ahi, d.vlo, d.vhi⟩
  | .m2 d => I.box d

def check (I : M2Iface D) : Cell D → Bool
  | .m1 d => d.check
  | .sc d => d.check
  | .m2 d => I.check d

/-- The point `(a,y)` lies in the cell (in the cell's own coordinates). -/
def Contains (I : M2Iface D) (c : Cell D) (a y : ℝ) : Prop :=
  (c.box I).alo ≤ a ∧ a ≤ (c.box I).ahi ∧
  (c.large = false → (c.box I).plo ≤ y ∧ y ≤ (c.box I).phi) ∧
  (c.large = true → 0 < y ∧ (c.box I).plo ≤ y⁻¹ ∧ y⁻¹ ≤ (c.box I).phi)

theorem sound (I : M2Iface D) (c : Cell D) (h : c.check I = true) {a y : ℝ}
    (hc : c.Contains I a y) : ∀ L : ℕ, 1 ≤ L → Qleft (a : ℂ) (Complex.I * y) L ≠ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  cases c with
  | m1 d =>
    obtain ⟨h5, h6⟩ := h3 rfl
    exact M1Data.check_sound d h a y ⟨h1, h2⟩ ⟨h5, h6⟩
  | sc d =>
    obtain ⟨hy, h5, h6⟩ := h4 rfl
    exact M1ScaledData.check_sound d h a y hy ⟨h1, h2⟩ ⟨h5, h6⟩
  | m2 d =>
    obtain ⟨h5, h6⟩ := h3 rfl
    exact I.sound d h a y h1 h2 h5 h6

end Cell

/-- Bisection tree whose leaves are cells. -/
inductive Tree (D : Type) where
  | leaf (c : Cell D)
  | splitA (m : ℚ) (l r : Tree D)
  | splitP (m : ℚ) (l r : Tree D)

namespace Tree
variable {D : Type}

/-- `t.check I co bx`: the leaves of `t` tile `bx` exactly (splits at rational `m` inside the
box), each leaf has exactly its sub-box, coordinate mode `co`, and passes its checker. -/
def check (I : M2Iface D) (co : Bool) : Tree D → Box → Bool
  | .leaf c, bx => (c.large == co) && decide (c.box I = bx) && c.check I
  | .splitA m l r, bx =>
      decide (bx.alo ≤ m ∧ m ≤ bx.ahi) && l.check I co { bx with ahi := m } &&
        r.check I co { bx with alo := m }
  | .splitP m l r, bx =>
      decide (bx.plo ≤ m ∧ m ≤ bx.phi) && l.check I co { bx with phi := m } &&
        r.check I co { bx with plo := m }

theorem sound (I : M2Iface D) (co : Bool) (t : Tree D) :
    ∀ (bx : Box), t.check I co bx = true → ∀ a p : ℝ, (bx.alo : ℝ) ≤ a → a ≤ bx.ahi →
      (bx.plo : ℝ) ≤ p → p ≤ bx.phi →
      ∃ c : Cell D, c.large = co ∧ c.check I = true ∧ ((c.box I).alo : ℝ) ≤ a ∧
        a ≤ (c.box I).ahi ∧ ((c.box I).plo : ℝ) ≤ p ∧ p ≤ (c.box I).phi := by
  induction t with
  | leaf c =>
    intro bx h a p h1 h2 h3 h4
    simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hb⟩, hc⟩ := h
    subst hb
    exact ⟨c, hl, hc, h1, h2, h3, h4⟩
  | splitA m l r ihl ihr =>
    intro bx h a p h1 h2 h3 h4
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hm1, hm2⟩, hl⟩, hr⟩ := h
    rcases le_total a (m : ℝ) with ha | ha
    · exact ihl _ hl a p h1 ha h3 h4
    · exact ihr _ hr a p ha h2 h3 h4
  | splitP m l r ihl ihr =>
    intro bx h a p h1 h2 h3 h4
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hm1, hm2⟩, hl⟩, hr⟩ := h
    rcases le_total p (m : ℝ) with hp | hp
    · exact ihl _ hl a p h1 h2 h3 hp
    · exact ihr _ hr a p h1 h2 hp h4

end Tree

/-- A root: one tree for one initial grid tile `bx` in coordinate mode `co`. -/
structure Root (D : Type) where
  co : Bool
  bx : Box
  t : Tree D

def Root.check {D : Type} (I : M2Iface D) (r : Root D) : Bool := r.t.check I r.co r.bx

/-! ### The initial grid of `run_global.py` -/

/-- Lower end of the `a`-range: `lo ≤ a0` for every critical `a0`. -/
def gridLo : ℚ := 863785 / 1000000
/-- Half-width of the exclusion box. -/
def gridRho : ℚ := 1 / 1000000
def gridAH : ℚ := gridLo + gridRho

/-- Consecutive pairs of `p :: qs`. -/
def pairs : ℚ → List ℚ → List (ℚ × ℚ)
  | _, [] => []
  | p, q :: qs => (p, q) :: pairs q qs

/-- Last element of `p :: qs`. -/
def lastL : ℚ → List ℚ → ℚ
  | p, [] => p
  | _, q :: qs => lastL q qs

/-- `a`-grid after `gridLo`: `AH, AH+(1-AH)k/8 (k=1..8)`. -/
def aTail : List ℚ := gridAH :: (List.range 8).map (fun k => gridAH + (1 - gridAH) * ((k + 1 : ℕ) : ℚ) / 8)
/-- `y`-grid after `0`: `(1-ρ)k/8 (k=1..8)`, then `1+ρ+(4-1-ρ)k/8 (k=0..8)`. -/
def yTail : List ℚ := (List.range 8).map (fun k => (1 - gridRho) * ((k + 1 : ℕ) : ℚ) / 8) ++
  (List.range 9).map (fun k => 1 + gridRho + (4 - 1 - gridRho) * (k : ℚ) / 8)
/-- `v`-grid after `0`: `k/32`, `k=1..8` (so `v ∈ [0,1/4]`). -/
def vTail : List ℚ := (List.range 8).map (fun k => ((k + 1 : ℕ) : ℚ) / 32)

theorem aTail_ne : aTail ≠ [] := by decide
theorem yTail_ne : yTail ≠ [] := by decide
theorem vTail_ne : vTail ≠ [] := by decide
theorem aTail_last : lastL gridLo aTail = 1 := by decide +kernel
theorem yTail_last : lastL 0 yTail = 4 := by decide +kernel
theorem vTail_last : lastL 0 vTail = 1 / 4 := by decide +kernel

/-- The excluded tile `[lo, lo+ρ] × [1-ρ, 1+ρ]`. -/
def isExcl (b : Box) : Bool :=
  decide (b.alo = gridLo ∧ b.ahi = gridAH ∧ b.plo = 1 - gridRho ∧ b.phi = 1 + gridRho)

def midTiles : List Box :=
  ((pairs gridLo aTail).flatMap fun u => (pairs 0 yTail).map fun w => (⟨u.1, u.2, w.1, w.2⟩ : Box)).filter
    (fun b => !isExcl b)

def largeTiles : List Box :=
  (pairs gridLo aTail).flatMap fun u => (pairs 0 vTail).map fun w => (⟨u.1, u.2, w.1, w.2⟩ : Box)

/-- All initial grid tiles with their coordinate mode (`false` = `(a,y)`, `true` = `(a,v)`). -/
def gridTiles : List (Bool × Box) :=
  midTiles.map (fun b => (false, b)) ++ largeTiles.map (fun b => (true, b))

/-- Boolean certificate: every grid tile is a root. -/
def gridCovered {D : Type} (roots : List (Root D)) : Bool :=
  gridTiles.all fun t => roots.any fun r => (r.co == t.1) && decide (r.bx = t.2)

/-- The exclusion box `E = [lo, lo+ρ] × [1-ρ, 1+ρ]`. -/
def InE (a y : ℝ) : Prop :=
  (gridLo : ℝ) ≤ a ∧ a ≤ gridLo + gridRho ∧ 1 - (gridRho : ℝ) ≤ y ∧ y ≤ 1 + gridRho

theorem pairs_exists {qs : List ℚ} {p : ℚ} {x : ℝ} (hne : qs ≠ []) (h1 : (p : ℝ) ≤ x)
    (h2 : x ≤ (lastL p qs : ℝ)) : ∃ u ∈ pairs p qs, (u.1 : ℝ) ≤ x ∧ x ≤ u.2 := by
  induction qs generalizing p with
  | nil => exact absurd rfl hne
  | cons q rest ih =>
    by_cases hx : x ≤ (q : ℝ)
    · exact ⟨(p, q), by simp [pairs], h1, hx⟩
    · rw [not_le] at hx
      have hr : rest ≠ [] := by
        rintro rfl
        simp [lastL] at h2
        linarith
      obtain ⟨u, hu, hu1, hu2⟩ := ih hr hx.le (by simpa [lastL] using h2)
      exact ⟨u, by simp [pairs, hu], hu1, hu2⟩

theorem grid_cover (a y : ℝ) (ha : (gridLo : ℝ) ≤ a) (ha1 : a ≤ 1) (hy : 0 ≤ y)
    (hE : ¬ InE a y) :
    ∃ t ∈ gridTiles, (t.2.alo : ℝ) ≤ a ∧ a ≤ t.2.ahi ∧
      (t.1 = false → (t.2.plo : ℝ) ≤ y ∧ y ≤ t.2.phi) ∧
      (t.1 = true → 0 < y ∧ (t.2.plo : ℝ) ≤ y⁻¹ ∧ y⁻¹ ≤ t.2.phi) := by
  obtain ⟨u, hu, hu1, hu2⟩ := pairs_exists aTail_ne ha (by rw [aTail_last]; simpa using ha1)
  rcases le_or_gt y 4 with hy4 | hy4
  · obtain ⟨w, hw, hw1, hw2⟩ := pairs_exists yTail_ne (p := 0) (by simpa using hy)
      (by rw [yTail_last]; simpa using hy4)
    set b : Box := ⟨u.1, u.2, w.1, w.2⟩ with hb
    have hbmem : b ∈ (pairs gridLo aTail).flatMap fun u => (pairs 0 yTail).map fun w => (⟨u.1, u.2, w.1, w.2⟩ : Box) := by
      simp only [List.mem_flatMap, List.mem_map]
      exact ⟨u, hu, w, hw, rfl⟩
    by_cases hex : isExcl b = true
    · exfalso
      apply hE
      simp only [isExcl, decide_eq_true_eq] at hex
      obtain ⟨e1, e2, e3, e4⟩ := hex
      simp only [hb] at e1 e2 e3 e4
      have : (u.1 : ℝ) = gridLo := by rw [e1]
      have h2' : (u.2 : ℝ) = gridAH := by rw [e2]
      have e3' : (w.1 : ℝ) = 1 - gridRho := by rw [e3]; push_cast; rfl
      have e4' : (w.2 : ℝ) = 1 + gridRho := by rw [e4]; push_cast; rfl
      refine ⟨by linarith, ?_, by linarith, by linarith⟩
      have : (gridAH : ℝ) = gridLo + gridRho := by simp [gridAH]
      linarith
    · refine ⟨(false, b), ?_, hu1, hu2, fun _ => ⟨hw1, hw2⟩, fun h => by simp at h⟩
      simp only [gridTiles, List.mem_append, List.mem_map]
      left
      exact ⟨b, List.mem_filter.2 ⟨hbmem, by simpa using hex⟩, rfl⟩
  · have hy0 : 0 < y := by linarith
    have hv0 : 0 < y⁻¹ := inv_pos.2 hy0
    have hv1 : y⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ hy0 (by norm_num)]; norm_num; linarith
    obtain ⟨w, hw, hw1, hw2⟩ := pairs_exists vTail_ne (p := 0) (x := y⁻¹) (by simpa using hv0.le)
      (by rw [vTail_last]; simpa using hv1)
    set b : Box := ⟨u.1, u.2, w.1, w.2⟩ with hb
    refine ⟨(true, b), ?_, hu1, hu2, fun h => by simp at h, fun _ => ⟨hy0, hw1, hw2⟩⟩
    simp only [gridTiles, List.mem_append, List.mem_map]
    right
    refine ⟨b, ?_, rfl⟩
    simp only [largeTiles, List.mem_flatMap, List.mem_map]
    exact ⟨u, hu, w, hw, rfl⟩

/-- A cover: one tree per grid tile, both certificates Boolean. -/
structure Cover {D : Type} (I : M2Iface D) where
  roots : List (Root D)
  ok : roots.all (Root.check I) = true
  grid : gridCovered roots = true

/-- **Coverage lemma.**  If a cover exists then `Qleft a (I*y) L ≠ 0` for all `L ≥ 1` and every
`(a,y)` with `lo ≤ a ≤ 1`, `y ≥ 0`, `(a,y) ∉ E`. -/
theorem Cover.ne_zero {D : Type} {I : M2Iface D} (cv : Cover I) {a y : ℝ}
    (ha : (gridLo : ℝ) ≤ a) (ha1 : a ≤ 1) (hy : 0 ≤ y) (hE : ¬ InE a y) :
    ∀ L : ℕ, 1 ≤ L → Qleft (a : ℂ) (Complex.I * y) L ≠ 0 := by
  obtain ⟨t, ht, h1, h2, h3, h4⟩ := grid_cover a y ha ha1 hy hE
  have hg := List.all_eq_true.mp cv.grid t ht
  obtain ⟨r, hr, hr2⟩ := List.any_eq_true.mp hg
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr2
  obtain ⟨hco, hbx⟩ := hr2
  have hrc : r.t.check I r.co r.bx = true := List.all_eq_true.mp cv.ok r hr
  have hco' : r.co = t.1 := by simpa using hco
  have e1 : (r.bx.alo : ℝ) ≤ a := by rw [hbx]; exact h1
  have e2 : a ≤ r.bx.ahi := by rw [hbx]; exact h2
  cases hc : t.1 with
  | false =>
    rw [hc] at hco'
    obtain ⟨hp1, hp2⟩ := h3 hc
    have hk : r.t.check I false r.bx = true := by have h' := hrc; rw [hco'] at h'; exact h'
    obtain ⟨c, hcl, hcc, k1, k2, k3, k4⟩ := Tree.sound I false r.t r.bx hk a y e1 e2
      (by rw [hbx]; exact hp1) (by rw [hbx]; exact hp2)
    exact Cell.sound I c hcc ⟨k1, k2, fun _ => ⟨k3, k4⟩, fun h => by simp [hcl] at h⟩
  | true =>
    rw [hc] at hco'
    obtain ⟨hy0, hp1, hp2⟩ := h4 hc
    have hk : r.t.check I true r.bx = true := by have h' := hrc; rw [hco'] at h'; exact h'
    obtain ⟨c, hcl, hcc, k1, k2, k3, k4⟩ := Tree.sound I true r.t r.bx hk a y⁻¹ e1 e2
      (by rw [hbx]; exact hp1) (by rw [hbx]; exact hp2)
    exact Cell.sound I c hcc ⟨k1, k2, fun h => by simp [hcl] at h, fun _ => ⟨hy0, k3, k4⟩⟩

end FixedEndCylinder
end SteinGate
