/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# The complete concrete cover for paper 19, Theorem 7.2

This file glues the concrete data:

* `CoverLargeM2.largeRootsM` — the 72 large-`y` tiles (the `CoverLarge` trees re-typed over `M2Data`) (`v = 1/y`);
* `CoverMid00.midRoots00` … `CoverMid18.midRoots18` — the 152 mid tiles, eight per chunk;
* `CoverM2Iface.m2Iface` — the verified M2 checker as the `M2Iface`.

It then proves the two Boolean certificates of `Cover` and instantiates
`CoverFinal.Qleft_ne_zero_left_ge_astar` unconditionally.
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverFinal
import SteinGate.LeeYang.LeeYangFixedEndCoverM2Iface
import SteinGate.LeeYang.LeeYangFixedEndCoverLargeM2
import SteinGate.LeeYang.LeeYangFixedEndCoverMid00a
import SteinGate.LeeYang.LeeYangFixedEndCoverMid00b
import SteinGate.LeeYang.LeeYangFixedEndCoverMid00c
import SteinGate.LeeYang.LeeYangFixedEndCoverMid00d
import SteinGate.LeeYang.LeeYangFixedEndCoverMid00e
import SteinGate.LeeYang.LeeYangFixedEndCoverMid00f
import SteinGate.LeeYang.LeeYangFixedEndCoverMid00g
import SteinGate.LeeYang.LeeYangFixedEndCoverMid00h
import SteinGate.LeeYang.LeeYangFixedEndCoverMid01a
import SteinGate.LeeYang.LeeYangFixedEndCoverMid01b
import SteinGate.LeeYang.LeeYangFixedEndCoverMid01c
import SteinGate.LeeYang.LeeYangFixedEndCoverMid01d
import SteinGate.LeeYang.LeeYangFixedEndCoverMid01e
import SteinGate.LeeYang.LeeYangFixedEndCoverMid01f
import SteinGate.LeeYang.LeeYangFixedEndCoverMid01g
import SteinGate.LeeYang.LeeYangFixedEndCoverMid01h
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02a
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02b
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02c
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02d
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02e
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02f
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02g
import SteinGate.LeeYang.LeeYangFixedEndCoverMid02h
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03a
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03b
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03c
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03d
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03e
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03f
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03g
import SteinGate.LeeYang.LeeYangFixedEndCoverMid03h
import SteinGate.LeeYang.LeeYangFixedEndCoverMid04
import SteinGate.LeeYang.LeeYangFixedEndCoverMid05a
import SteinGate.LeeYang.LeeYangFixedEndCoverMid05b
import SteinGate.LeeYang.LeeYangFixedEndCoverMid05c
import SteinGate.LeeYang.LeeYangFixedEndCoverMid05d
import SteinGate.LeeYang.LeeYangFixedEndCoverMid05e
import SteinGate.LeeYang.LeeYangFixedEndCoverMid05f
import SteinGate.LeeYang.LeeYangFixedEndCoverMid05g
import SteinGate.LeeYang.LeeYangFixedEndCoverMid05h
import SteinGate.LeeYang.LeeYangFixedEndCoverMid06
import SteinGate.LeeYang.LeeYangFixedEndCoverMid07
import SteinGate.LeeYang.LeeYangFixedEndCoverMid08
import SteinGate.LeeYang.LeeYangFixedEndCoverMid09
import SteinGate.LeeYang.LeeYangFixedEndCoverMid10
import SteinGate.LeeYang.LeeYangFixedEndCoverMid11
import SteinGate.LeeYang.LeeYangFixedEndCoverMid12
import SteinGate.LeeYang.LeeYangFixedEndCoverMid13
import SteinGate.LeeYang.LeeYangFixedEndCoverMid14
import SteinGate.LeeYang.LeeYangFixedEndCoverMid15
import SteinGate.LeeYang.LeeYangFixedEndCoverMid16
import SteinGate.LeeYang.LeeYangFixedEndCoverMid17
import SteinGate.LeeYang.LeeYangFixedEndCoverMid18

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000

/-- The 152 mid-`y` roots, in nineteen eight-box chunks. -/
def midRoots : List (Root M2Data) :=
  midRoots00a ++
  midRoots00b ++
  midRoots00c ++
  midRoots00d ++
  midRoots00e ++
  midRoots00f ++
  midRoots00g ++
  midRoots00h ++
  midRoots01a ++
  midRoots01b ++
  midRoots01c ++
  midRoots01d ++
  midRoots01e ++
  midRoots01f ++
  midRoots01g ++
  midRoots01h ++
  midRoots02a ++
  midRoots02b ++
  midRoots02c ++
  midRoots02d ++
  midRoots02e ++
  midRoots02f ++
  midRoots02g ++
  midRoots02h ++
  midRoots03a ++
  midRoots03b ++
  midRoots03c ++
  midRoots03d ++
  midRoots03e ++
  midRoots03f ++
  midRoots03g ++
  midRoots03h ++
  midRoots04 ++
  midRoots05a ++
  midRoots05b ++
  midRoots05c ++
  midRoots05d ++
  midRoots05e ++
  midRoots05f ++
  midRoots05g ++
  midRoots05h ++
  midRoots06 ++
  midRoots07 ++
  midRoots08 ++
  midRoots09 ++
  midRoots10 ++
  midRoots11 ++
  midRoots12 ++
  midRoots13 ++
  midRoots14 ++
  midRoots15 ++
  midRoots16 ++
  midRoots17 ++
  midRoots18

/-- All concrete cover roots: mid-`y` plus large-`y`. -/
def coverRoots : List (Root M2Data) := midRoots ++ largeRootsM

theorem midRoots_ok : midRoots.all (Root.check m2Iface) = true := by
  simp only [midRoots, List.all_append, midRoots00a_ok, midRoots00b_ok, midRoots00c_ok, midRoots00d_ok, midRoots00e_ok, midRoots00f_ok, midRoots00g_ok, midRoots00h_ok, midRoots01a_ok, midRoots01b_ok, midRoots01c_ok, midRoots01d_ok, midRoots01e_ok, midRoots01f_ok, midRoots01g_ok, midRoots01h_ok, midRoots02a_ok, midRoots02b_ok, midRoots02c_ok, midRoots02d_ok, midRoots02e_ok, midRoots02f_ok, midRoots02g_ok, midRoots02h_ok, midRoots03a_ok, midRoots03b_ok, midRoots03c_ok, midRoots03d_ok, midRoots03e_ok, midRoots03f_ok, midRoots03g_ok, midRoots03h_ok, midRoots04_ok, midRoots05a_ok, midRoots05b_ok, midRoots05c_ok, midRoots05d_ok, midRoots05e_ok, midRoots05f_ok, midRoots05g_ok, midRoots05h_ok, midRoots06_ok, midRoots07_ok, midRoots08_ok, midRoots09_ok, midRoots10_ok, midRoots11_ok, midRoots12_ok, midRoots13_ok, midRoots14_ok, midRoots15_ok, midRoots16_ok, midRoots17_ok, midRoots18_ok, Bool.and_self]

theorem coverRoots_ok : coverRoots.all (Root.check m2Iface) = true := by
  simp [coverRoots, midRoots_ok, largeRootsM_ok]

theorem coverRoots_grid : gridCovered coverRoots = true := by
  decide +kernel

/-- The complete concrete cover. -/
def coverAll : Cover m2Iface :=
  ⟨coverRoots, coverRoots_ok, coverRoots_grid⟩

/-- **Theorem 7.2, unconditional.** For every critical coupling `a0`, every
`a ∈ [a0,1]`, every real `y`, and every width `L ≥ 1`,
`Qleft a (I*y) L ≠ 0`. -/
theorem Qleft_ne_zero_left_ge_astar_all {a0 : ℝ} (hcrit : IsACritical a0) {a : ℝ}
    (ha : a0 ≤ a) (ha1 : a ≤ 1) (y : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    Qleft (a : ℂ) (I * y) L ≠ 0 :=
  Qleft_ne_zero_left_ge_astar coverAll hcrit ha ha1 y hL

end FixedEndCylinder
end SteinGate
