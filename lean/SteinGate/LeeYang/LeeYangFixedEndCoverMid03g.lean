/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 03g (kernel-checked)

One initial `(a,y)` tile's bisection tree; data dumped by `docs/notes_lean_cover/dump_cover.py`.
Every leaf is re-checked by the Lean kernel (`decide +kernel`).
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverM2Iface

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots03g : List (Root M2Data) := [
⟨false, ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (23000003 / 8000000 : ℚ), (13000001 / 4000000 : ℚ)⟩, .splitP (9800001 / 3200000 : ℚ) (.splitP (95000011 / 32000000 : ℚ) (.leaf (.m1 ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (23000003 / 8000000 : ℚ), (95000011 / 32000000 : ℚ), (-2178726437645175 / 281474976710656 : ℚ), (3723286778086405 / 1125899906842624 : ℚ), (2835917466849 / 1000000000000 : ℚ), (1242161859398203823101 / 147573952589676412928 : ℚ), (1513734189539 / 250000000000 : ℚ), (166077804873 / 500000000000 : ℚ), (423197161343 / 1000000000000 : ℚ)⟩)) (.leaf (.m1 ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (95000011 / 32000000 : ℚ), (9800001 / 3200000 : ℚ), (-72985777519113 / 8796093022208 : ℚ), (3848369577943345 / 1125899906842624 : ℚ), (1494616214831 / 500000000000 : ℚ), (5297287919416542916179 / 590295810358705651712 : ℚ), (205926573469 / 31250000000 : ℚ), (22789195929 / 62500000000 : ℚ), (432641193063 / 1000000000000 : ℚ)⟩))) (.leaf (.m1 ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (9800001 / 3200000 : ℚ), (13000001 / 4000000 : ℚ), (-5160049043548061 / 562949953421312 : ℚ), (2017823127818271 / 562949953421312 : ℚ), (4394985409577 / 1000000000000 : ℚ), (5809689839026948074317 / 590295810358705651712 : ℚ), (7755383783787 / 1000000000000 : ℚ), (13618233133 / 31250000000 : ℚ), (154410404801 / 200000000000 : ℚ)⟩))⟩
]

theorem midRoots03g_ok : midRoots03g.all (Root.check m2Iface) = true := by decide +kernel

end FixedEndCylinder
end SteinGate
