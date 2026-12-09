/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Gluing lemmas for subtree-wise kernel checks

`Tree.check_splitA` / `Tree.check_splitP` : a split node passes `Tree.check` as soon as the
split point lies in the box and both children pass on their sub-boxes.  Used to check very large
bisection trees as many small `decide +kernel` obligations (one per subtree file) and then glue
them with cheap term-mode proofs.
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverTree

namespace SteinGate
namespace FixedEndCylinder

theorem Tree.check_splitA {D : Type} {I : M2Iface D} {co : Bool} {bx : Box} {m : ℚ}
    {l r : Tree D} (h : decide (bx.alo ≤ m ∧ m ≤ bx.ahi) = true)
    (hl : l.check I co { bx with ahi := m } = true)
    (hr : r.check I co { bx with alo := m } = true) :
    (Tree.splitA m l r).check I co bx = true := by
  simp only [Tree.check, Bool.and_eq_true]
  exact ⟨⟨h, hl⟩, hr⟩

theorem Tree.check_splitP {D : Type} {I : M2Iface D} {co : Bool} {bx : Box} {m : ℚ}
    {l r : Tree D} (h : decide (bx.plo ≤ m ∧ m ≤ bx.phi) = true)
    (hl : l.check I co { bx with phi := m } = true)
    (hr : r.check I co { bx with plo := m } = true) :
    (Tree.splitP m l r).check I co bx = true := by
  simp only [Tree.check, Bool.and_eq_true]
  exact ⟨⟨h, hl⟩, hr⟩

end FixedEndCylinder
end SteinGate
