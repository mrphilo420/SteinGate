/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Mid part of the cover, chunk 00f (kernel-checked)

One initial `(a,y)` tile's bisection tree; data dumped by `docs/notes_lean_cover/dump_cover.py`.
Every leaf is re-checked by the Lean kernel (`decide +kernel`).
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverM2Iface

namespace SteinGate
namespace FixedEndCylinder
open Complex

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def midRoots00f : List (Root M2Data) := [
⟨false, ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (999999 / 1600000 : ℚ), (2999997 / 4000000 : ℚ)⟩, .splitP (10999989 / 16000000 : ℚ) (.leaf (.m1 ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (999999 / 1600000 : ℚ), (10999989 / 16000000 : ℚ), (2959080076249791 / 4503599627370496 : ℚ), (5906266656027267 / 9007199254740992 : ℚ), (312827262223 / 1000000000000 : ℚ), (17123607776257498421 / 18446744073709551616 : ℚ), (224052312229 / 1000000000000 : ℚ), (1983633213 / 500000000000 : ℚ), (17549430263 / 200000000000 : ℚ)⟩)) (.splitP (22999977 / 32000000 : ℚ) (.leaf (.m1 ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (10999989 / 16000000 : ℚ), (22999977 / 32000000 : ℚ), (84882327028729 / 140737488355328 : ℚ), (6197695425945211 / 9007199254740992 : ℚ), (392426477 / 1600000000 : ℚ), (1080236448470002532909 / 1180591620717411303424 : ℚ), (9599965397 / 40000000000 : ℚ), (226661019 / 50000000000 : ℚ), (9175775077 / 200000000000 : ℚ)⟩)) (.leaf (.m1 ⟨(172757 / 200000 : ℚ), (431893 / 500000 : ℚ), (22999977 / 32000000 : ℚ), (2999997 / 4000000 : ℚ), (1270773182616763 / 2251799813685248 : ℚ), (3185782434397439 / 4503599627370496 : ℚ), (133592374579 / 500000000000 : ℚ), (1068334661944286137789 / 1180591620717411303424 : ℚ), (32329889519 / 125000000000 : ℚ), (2575295411 / 500000000000 : ℚ), (47365959701 / 1000000000000 : ℚ)⟩)))⟩
]

theorem midRoots00f_ok : midRoots00f.all (Root.check m2Iface) = true := by decide +kernel

end FixedEndCylinder
end SteinGate
