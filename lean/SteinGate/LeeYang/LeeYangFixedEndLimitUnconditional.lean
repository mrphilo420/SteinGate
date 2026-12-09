/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Paper 19, Theorem A: the left-fixed limit `a_f(L) → a_c*`, unconditionally

`LeeYangFixedEndLimitAssembly.tendsto_afl` proves the limit from two hypotheses:
`LastCrossing` and `TwoModeWindow a0 δ`.  Both are now theorems:

* `LastCrossing` is `LeeYangFixedEndLastCrossing.lastCrossing`;
* `TwoModeWindow a0 δ` is `LeeYangFixedEndTwoModeWindow.twoModeWindow`.

This file instantiates them and records the unconditional statement.

No `sorry`, no `native_decide`, no new axioms.
-/
import SteinGate.LeeYang.LeeYangFixedEndLastCrossing
import SteinGate.LeeYang.LeeYangFixedEndTwoModeWindow

namespace SteinGate
namespace FixedEndCylinder

open Filter Topology

/-- **Theorem A (paper 19), unconditional.**  For every critical coupling `a0` (a real root in
`(0,1)` of the octic in `a0²`), the left-fixed thresholds converge to `a0`. -/
theorem tendsto_afl_unconditional {a0 : ℝ} (h : IsACritical a0) :
    Tendsto afl atTop (𝓝 a0) := by
  obtain ⟨δ, hδ, hwin⟩ := twoModeWindow h
  exact tendsto_afl h hδ lastCrossing hwin

end FixedEndCylinder
end SteinGate
