/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 02c (kernel-checked)

One initial `(a,y)` tile's bisection tree; data dumped by `docs/notes_lean_cover/dump_cover.py`.
Every leaf is re-checked by the Lean kernel (`decide +kernel`).
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverM2Iface

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots02c : List (Root M2Data) := [
⟨false, ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (999999 / 4000000 : ℚ), (2999997 / 8000000 : ℚ)⟩, .splitP (999999 / 3200000 : ℚ) (.leaf (.m1 ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (999999 / 4000000 : ℚ), (999999 / 3200000 : ℚ), (2110295934112225 / 2251799813685248 : ℚ), (2889160743358707 / 9007199254740992 : ℚ), (116211836107 / 500000000000 : ℚ), (1169415192422015877475 / 1180591620717411303424 : ℚ), (72581842311 / 1000000000000 : ℚ), (193704329 / 500000000000 : ℚ), (18100988977 / 250000000000 : ℚ)⟩)) (.leaf (.m1 ⟨(431893 / 500000 : ℚ), (3523251 / 4000000 : ℚ), (999999 / 3200000 : ℚ), (2999997 / 8000000 : ℚ), (4079447197940733 / 4503599627370496 : ℚ), (3503526905598421 / 9007199254740992 : ℚ), (264094904987 / 1000000000000 : ℚ), (1163829750398366883983 / 1180591620717411303424 : ℚ), (91985767941 / 1000000000000 : ℚ), (669442161 / 1000000000000 : ℚ), (15987748509 / 200000000000 : ℚ)⟩))⟩
]

theorem midRoots02c_ok : midRoots02c.all (Root.check m2Iface) = true := by decide +kernel

end FixedEndCylinder
end SteinGate
