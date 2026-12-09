/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 01f (kernel-checked)

One initial `(a,y)` tile's bisection tree; data dumped by `docs/notes_lean_cover/dump_cover.py`.
Every leaf is re-checked by the Lean kernel (`decide +kernel`).
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverM2Iface

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots01f : List (Root M2Data) := [
⟨false, ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (23000003 / 8000000 : ℚ), (13000001 / 4000000 : ℚ)⟩, .splitP (9800001 / 3200000 : ℚ) (.leaf (.m1 ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (23000003 / 8000000 : ℚ), (9800001 / 3200000 : ℚ), (-2263120032732761 / 281474976710656 : ℚ), (3632210274070857 / 1125899906842624 : ℚ), (655172181209 / 200000000000 : ℚ), (10227801273598398350593 / 1180591620717411303424 : ℚ), (6396270830719 / 1000000000000 : ℚ), (43834191479 / 125000000000 : ℚ), (638210162403 / 1000000000000 : ℚ)⟩)) (.leaf (.m1 ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (9800001 / 3200000 : ℚ), (13000001 / 4000000 : ℚ), (-5173152824779491 / 562949953421312 : ℚ), (1936468001694471 / 562949953421312 : ℚ), (446730823899 / 125000000000 : ℚ), (11584068264271584953391 / 1180591620717411303424 : ℚ), (7521976772751 / 1000000000000 : ℚ), (419106836849 / 1000000000000 : ℚ), (669333819529 / 1000000000000 : ℚ)⟩))⟩
]

theorem midRoots01f_ok : midRoots01f.all (Root.check m2Iface) = true := by decide +kernel

end FixedEndCylinder
end SteinGate
