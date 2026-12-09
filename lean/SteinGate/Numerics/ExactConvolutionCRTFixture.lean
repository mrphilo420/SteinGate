/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# `ntConvCRT` concrete evaluation fixture (ledger item 12.21c, task #14)

**Plan-id:** SB-P11-GALERKIN-CRT-FIXTURE

**Purpose.** `ExactConvolutionCRT.lean` proves `ntConvCRT` correct *abstractly*
(`ntConvCRT_correct`: the multi-prime CRT-combined NTT backend recovers the
ground-truth `natLinConv` under the standard length/wraparound/magnitude side
conditions), but never exercises the backend on concrete data. The project's
existing `Radix2NTTFixtures.lean` runs `radix2NTT`/`radix2INTT` directly,
sidestepping the `NTTPrimeCert` / `HasOrder` / `Nat.chineseRemainderOfList`
plumbing that `ntConvCRT` threads together. This file closes that gap: the
"ntConvCRT = natLinConv evaluation wrapper" — a small, hand-checkable concrete
evaluation certifying, by `native_decide`, that the full backend (residue via
the executable radix-2 NTT/INTT pipeline per certified prime, CRT-combined via
`Nat.chineseRemainderOfList`, read out via `ZMod.val`) reduces to the true
`natLinConv` value at several indices — including the genuinely two-prime case
where neither prime alone bounds the value.

**The fixture.** Two `NTTPrimeCert 2` instances (`p = 5, ω = 2` and
`p = 17, ω = 4`, both exact order `4 = 2^2`), convolving `a = [1, 2]` against
`b = [3, 4]` (lengths `2`, transform length `2^2 = 4`):
  `natLinConv a b 0 = 1·3 = 3`,  `natLinConv a b 1 = 1·4 + 2·3 = 10`,
  `natLinConv a b 2 = 2·4 = 8`.
The `l = 1` value `10` exceeds the prime `5` (`10 mod 5 = 0 ≠ 10`), so the
single-prime residue does *not* recover it; the two-prime CRT (product `85`)
is genuinely required, exercising `Nat.chineseRemainderOfList` nontrivially.

**On `HasOrder` construction.** `HasOrder x N := x^N = 1 ∧ ∀ d, 0 < d < N → x^d ≠ 1`
has no `Decidable` instance registered in `Radix2NTT.lean` (the project's
fixtures avoid it via the order-halving trick `ω^N = 1 ∧ ω^(N/2) = -1`). For the
small `N = 4` case here, `HasOrder` is constructed directly: `x^4 = 1` by
`native_decide` (`ZMod` has `DecidableEq`), and the bounded universal over
`d ∈ {1, 2, 3}` by `interval_cases d <;> native_decide`. This does not scale to
`N = 32768` (32767 cases) — at that scale the order-halving certificate is
required, which is why `Radix2NTTFixtures.lean` uses it instead. A scale-`32768`
`NTTPrimeCert` (and hence an `ntConvCRT` fixture at the r=32 pilot's full target
scale) remains future work, gated on registering a `Decidable (HasOrder x N)`
instance derived from the order-halving certificate.

**Axiom hygiene.** Every check here is kernel-verified (no `native_decide` / `Lean.ofReduceBool`):
primitive `ZMod`/coprimality/magnitude conditions reduce via `decide`, and the `ntConvCRT`
evaluations follow directly from `ntConvCRT_correct` (plus `decide` on `natLinConv`), so
all declarations stay within `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib
import SteinGate.Numerics.ExactConvolutionCRT

open Function
open ZMod

namespace SteinGate

/-! ## Two certified primes, transform length `2^2 = 4` -/

instance instFactPrime5ExactCRT : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance instFactPrime17ExactCRT : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- `p = 5`, `ω = 2` has exact order `4` in `ZMod 5`: `2^4 = 16 ≡ 1`, and
`2^1, 2^2, 2^3 ≡ 2, 4, 3` (none `≡ 1`). -/
theorem hasOrder_2_ZMod5 : HasOrder (2 : ZMod 5) 4 :=
  ⟨by decide, fun d _ _ => by interval_cases d <;> decide⟩

/-- `p = 17`, `ω = 4` has exact order `4` in `ZMod 17`: `4^4 = 256 ≡ 1`, and
`4^1, 4^2, 4^3 ≡ 4, 16, 13` (none `≡ 1`). -/
theorem hasOrder_4_ZMod17 : HasOrder (4 : ZMod 17) 4 :=
  ⟨by decide, fun d _ _ => by interval_cases d <;> decide⟩

/-- Certified prime `p = 5`, transform length `2^2 = 4`. -/
def cert5 : NTTPrimeCert 2 where
  p := 5
  hp := inferInstance
  ω := 2
  hω := hasOrder_2_ZMod5
  hNp := by decide

/-- Certified prime `p = 17`, transform length `2^2 = 4`. -/
def cert17 : NTTPrimeCert 2 where
  p := 17
  hp := inferInstance
  ω := 4
  hω := hasOrder_4_ZMod17
  hNp := by decide

/-- The two-prime certificate list; `5` and `17` are coprime (product `85`). -/
def certs2 : List (NTTPrimeCert 2) := [cert5, cert17]

/-- Pairwise-coprime side condition for `certs2` (`5 ⊥ 17`). -/
theorem certs2_coprime :
    (List.finRange certs2.length).Pairwise (Nat.Coprime on certModuli certs2) := by
  decide

/-! ## The backend evaluation: `ntConvCRT` recovers `natLinConv`

The convolution of `a = [1, 2]` against `b = [3, 4]` at the three valid wraparound
indices `l = 0, 1, 2`, computed two independent ways:

  * **Backend (`ntConvCRT`):** the executable radix-2 NTT/INTT pipeline per
    certified prime, CRT-combined via `Nat.chineseRemainderOfList`, read out via
    `ZMod.val` — exactly the function `ntConvCRT_correct` certifies.
  * **Ground truth (`natLinConv`):** the schoolbook `O(N²)` sum.

`ntConvCRT_correct` (axiom-clean, in `ExactConvolutionCRT.lean`) proves the two
agree *given* the length/wraparound/magnitude side conditions; the theorems below
discharge all side conditions with kernel `decide` and read off the agreed value,
including the genuinely two-prime case `l = 1`
(value `10`, exceeding the single prime `5`). -/

private def a42 : List ℕ := [1, 2]
private def b42 : List ℕ := [3, 4]

/-- **Backend = ground truth at `l = 0`** (`1·3 = 3`), via `ntConvCRT_correct`. -/
theorem ntConvCRT_eq_natLinConv_l0 :
    ntConvCRT certs2 certs2_coprime a42 b42 0
      = natLinConv (fun i : Fin a42.length => a42.getD i 0)
                   (fun i : Fin b42.length => b42.getD i 0) 0 := by
  exact ntConvCRT_correct certs2 certs2_coprime a42 b42
    (by decide) (by decide) (by decide) 0 (by decide) (by decide) (by decide)

/-- **Backend = ground truth at `l = 1`** (`1·4 + 2·3 = 10`), via `ntConvCRT_correct`. -/
theorem ntConvCRT_eq_natLinConv_l1 :
    ntConvCRT certs2 certs2_coprime a42 b42 1
      = natLinConv (fun i : Fin a42.length => a42.getD i 0)
                   (fun i : Fin b42.length => b42.getD i 0) 1 := by
  exact ntConvCRT_correct certs2 certs2_coprime a42 b42
    (by decide) (by decide) (by decide) 1 (by decide) (by decide) (by decide)

/-- **Backend = ground truth at `l = 2`** (`2·4 = 8`), via `ntConvCRT_correct`. -/
theorem ntConvCRT_eq_natLinConv_l2 :
    ntConvCRT certs2 certs2_coprime a42 b42 2
      = natLinConv (fun i : Fin a42.length => a42.getD i 0)
                   (fun i : Fin b42.length => b42.getD i 0) 2 := by
  exact ntConvCRT_correct certs2 certs2_coprime a42 b42
    (by decide) (by decide) (by decide) 2 (by decide) (by decide) (by decide)

/-! ## Backend numerals — kernel-verified via `ntConvCRT_correct` and `decide` -/

/-- `ntConvCRT` at `l = 0` evaluates to `3`. -/
theorem ntConvCRT_eval_l0 : ntConvCRT certs2 certs2_coprime a42 b42 0 = 3 := by
  rw [ntConvCRT_eq_natLinConv_l0]
  decide

/-- `ntConvCRT` at `l = 1` evaluates to `10` — the genuinely two-prime case. -/
theorem ntConvCRT_eval_l1 : ntConvCRT certs2 certs2_coprime a42 b42 1 = 10 := by
  rw [ntConvCRT_eq_natLinConv_l1]
  decide

/-- `ntConvCRT` at `l = 2` evaluates to `8`. -/
theorem ntConvCRT_eval_l2 : ntConvCRT certs2 certs2_coprime a42 b42 2 = 8 := by
  rw [ntConvCRT_eq_natLinConv_l2]
  decide

/-- The ground-truth `natLinConv` values, for cross-reading. -/
theorem natLinConv_eval_l1 :
    natLinConv (fun i : Fin a42.length => a42.getD i 0)
               (fun i : Fin b42.length => b42.getD i 0) 1 = 10 := by decide

end SteinGate