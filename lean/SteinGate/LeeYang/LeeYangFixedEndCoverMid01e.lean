/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 01e (kernel-checked)

One initial `(a,y)` tile's bisection tree; data dumped by `docs/notes_lean_cover/dump_cover.py`.
Every leaf is re-checked by the Lean kernel (`decide +kernel`).
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverM2Iface

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots01e : List (Root M2Data) := [
⟨false, ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (5000001 / 2000000 : ℚ), (23000003 / 8000000 : ℚ)⟩, .splitP (43000007 / 16000000 : ℚ) (.splitP (16600003 / 6400000 : ℚ) (.leaf (.m1 ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (5000001 / 2000000 : ℚ), (16600003 / 6400000 : ℚ), (-3215006342729775 / 562949953421312 : ℚ), (6174191919589337 / 2251799813685248 : ℚ), (70383298529 / 31250000000 : ℚ), (7479164459589182876077 / 1180591620717411303424 : ℚ), (4100361675419 / 1000000000000 : ℚ), (26629876539 / 125000000000 : ℚ), (70714610729 / 250000000000 : ℚ)⟩)) (.leaf (.m1 ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (16600003 / 6400000 : ℚ), (43000007 / 16000000 : ℚ), (-1744568868836275 / 281474976710656 : ℚ), (6417489373348471 / 2251799813685248 : ℚ), (2386059347471 / 1000000000000 : ℚ), (1006718042902971042047 / 147573952589676412928 : ℚ), (4504046864081 / 1000000000000 : ℚ), (59246159289 / 250000000000 : ℚ), (145149275487 / 500000000000 : ℚ)⟩))) (.leaf (.m1 ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (43000007 / 16000000 : ℚ), (23000003 / 8000000 : ℚ), (-122462938271579 / 17592186044416 : ℚ), (6781251394790395 / 2251799813685248 : ℚ), (1563117749613 / 500000000000 : ℚ), (8954418866738794999871 / 1180591620717411303424 : ℚ), (5392791086813 / 1000000000000 : ℚ), (14506354411 / 50000000000 : ℚ), (30378278151 / 50000000000 : ℚ)⟩))⟩
]

theorem midRoots01e_ok : midRoots01e.all (Root.check m2Iface) = true := by decide +kernel

end FixedEndCylinder
end SteinGate
