/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# The `M2Iface` built from the verified M2 checker

`m2Iface : M2Iface M2Data` : the interface of the coverage framework instantiated with
`M2Data.check` and its soundness `M2Data.check_sound`.
-/
import SteinGate.LeeYang.LeeYangFixedEndCoverTree
import SteinGate.LeeYang.LeeYangFixedEndInvariantM2Checker

namespace SteinGate
namespace FixedEndCylinder
open Complex

def m2Iface : M2Iface M2Data where
  box d := ⟨d.box.alo, d.box.ahi, d.box.ylo, d.box.yhi⟩
  check d := d.check
  sound d h a y h1 h2 h3 h4 L hL := M2Data.check_sound d h a y ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ L hL

end FixedEndCylinder
end SteinGate
