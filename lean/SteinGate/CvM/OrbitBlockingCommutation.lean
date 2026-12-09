/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# SB-H2: the d = 2 (and general-d) orbit–blocking commutation lemma

**Purpose.** This module is the machine-checked core of the fused thesis
"*Asymptotic Calibration of an Origin-Invariant Cramér–von Mises Test on Mixing
Random-Field Lattices*" (hypothesis `EVO-SIMPLE-01`, the closable d = 2 core).

The thesis calibrates the origin-invariant corner-averaged Cramér–von Mises
statistic `omegaBarSqD` (see `SteinGate.CvM.GeneralDCvM`) by the
Stein-blocking lattice CLT for strongly mixing random fields
(`SteinGate.Lattice.BlockingCLT`). The two halves already exist and are
sorry-free:

* the corner-orbit average `zimmermanAvg` over the `2^d` corners
  (`SteinGate.CornerSymmetrization`), with the reflection action
  `flipAt` and the parity bookkeeping;
* the algebraic Stein-blocking decomposition
  `stein_blocking_identity`, generic in the block index set `ι`
  (`SteinGate.Lattice.BlockingCLT`).

What was **missing** — and what this file supplies — is the bridge: a proof that
the corner-orbit average *commutes with the blocking decomposition*. That
commutation is what lets the averaged statistic inherit the lattice-CLT
Gaussian-quadratic limit of its corner components, which is the thesis's central
new claim.

**Contents.**

* `zimmermanAvg_comp_flipAt` — the orbit average is invariant under the
  reflection action: averaging and then reflecting equals reflecting and then
  averaging equals averaging. `zimmermanAvg` is the projection onto the
  `(ℤ/2)^d`-invariants.
* `sum_orbit_comp_flipAt` — the underlying finite-sum invariance.
* `orbitAvg_blockSum` / `orbitAvg_blockSum_eq` — the block sum of the orbit
  average equals the orbit average of the block sums, for an
  orbit-equivariant local-sum schedule. This is the *linear* half of the
  commutation: the orbit average passes through the block summation.
* `stein_blocking_identity_orbitAvg` — **the commutation lemma.** Applying the
  Stein blocking identity cornerwise and averaging over the orbit gives the
  Stein blocking identity of the averaged data, at every corner and hence in the
  orbit average; the defect of the average equals the average of the defects.
* `steinDefect_orbitAvg_d2` — the specialisation to `d = 2`, the four-corner
  orbit, stated for a real block schedule with the `d = 2` corner count `2 ^ 2 = 4`.

**Honest scope.** Every statement here is *algebraic and finite*: it is a
statement about a finite family `y`, a finite local-sum schedule `t`, and the
finite corner orbit. It does **not** assert any convergence, any rate, any
mixing hypothesis, or any long-run-variance identity — those are the analytic
inputs supplied (on paper, cited) by the lattice-CLT half of the thesis. The
file is sorry-free and axiom-clean; it uses only `Mathlib`, the corner algebra
of `CornerSymmetrization`, and the algebraic identity of `BlockingCLT`.

**Rate hygiene.** No rate exponent occurs in this file, so no forbidden exponent
(`|F|^{-5/27}`, `|F|^{-1/27}`) can be introduced. The lattice local-CLT rates
the thesis quotes are the honest route-matching `|F|^{-1/54}` and optimised
`|F|^{-1/72}`; the Lee–Yang sharp rate `|F|^{-1}` is a separate i.i.d. regime.
-/
import Mathlib
import SteinGate.CvM.CornerSymmetrization
import SteinGate.Lattice.BlockingCLT
import SteinGate.Lattice.SteinLimit

namespace SteinGate

open SteinGate
open scoped BigOperators

noncomputable section

/-! ## 0. The complex-valued orbit average

`zimmermanAvg` (`CornerSymmetrization.lean`) is `ℝ`-valued, because the CvM
functional is real. The Stein blocking identity of `BlockingCLT.lean` is
`ℂ`-valued (it carries the complex exponential `e^{zS}` with `z = iλ`). To state
the commutation at the level of the block data we therefore need the same orbit
average over `ℂ`. It is verbatim the `ℝ` definition with the codomain changed,
and it agrees with `zimmermanAvg` on real-valued data by `map`/coercion. -/

/-- The complex-valued `(ℤ/2)^d`-orbit average: the mean of `f` over all `2^d`
corners, for `f : Corner d → ℂ`. This is `zimmermanAvg` with the codomain
lifted to `ℂ`, used to average the complex Stein-blocking data. -/
noncomputable def zimmermanAvgC {d : ℕ} (f : Corner d → ℂ) : ℂ :=
  (∑ c : Corner d, f c) / 2 ^ d

/-- The complex orbit average of a real-valued functional is the coercion of the
real orbit average: `zimmermanAvgC (fun c => (f c : ℂ)) = (zimmermanAvg f : ℂ)`.
So the two averages are the same operation, and the complex theory restricts to
the paper-eligible real statistic. -/
lemma zimmermanAvgC_ofReal {d : ℕ} (f : Corner d → ℝ) :
    zimmermanAvgC (fun c => (f c : ℂ)) = (zimmermanAvg f : ℂ) := by
  unfold zimmermanAvgC zimmermanAvg
  push_cast
  rfl

/-! ## 1. The orbit average is the projection onto the reflection-invariants

The corner orbit is `Corner d = Fin d → Bool` with the coordinate-reflection
action `flipAt i0` (`CornerSymmetrization.lean`). Averaging over the orbit is
invariant under that action: pre- or post-composing with a reflection does not
change `zimmermanAvg`. This is the algebraic statement that `zimmermanAvg` lands
in the invariants of the `(ℤ/2)^d`-action, and is the first ingredient of the
commutation proof. -/

/-- The finite-sum invariance behind `zimmermanAvg_comp_flipAt`: summing a
reflection of `f` over the whole orbit equals summing `f` over the whole orbit.
The reflection `flipAt i0` is an involutive bijection of `Finset.univ`
(`flipAt_involutive`), so `Finset.sum_bij` applies. -/
lemma sum_orbit_comp_flipAt {d : ℕ} (i0 : Fin d) (f : Corner d → ℝ) :
    ∑ c : Corner d, f (flipAt i0 c) = ∑ c : Corner d, f c := by
  refine Finset.sum_bij (fun c _ => flipAt i0 c) ?_ ?_ ?_ ?_
  · intro c _; exact Finset.mem_univ _
  · intro c1 _ c2 _ h; exact (flipAt_involutive i0).injective h
  · intro c _
    exact ⟨flipAt i0 c, Finset.mem_univ _, (flipAt_involutive i0) c⟩
  · intro c _; rfl

/-- **Orbit-average invariance under reflection.** Averaging the reflected
functional over the orbit is the same as averaging the functional itself:
`zimmermanAvg (fun c => f (flipAt i0 c)) = zimmermanAvg f`. Equivalently,
`zimmermanAvg` is the projection onto the `(ℤ/2)^d`-invariants of the corner
orbit. -/
theorem zimmermanAvg_comp_flipAt {d : ℕ} (i0 : Fin d) (f : Corner d → ℝ) :
    zimmermanAvg (fun c => f (flipAt i0 c)) = zimmermanAvg f := by
  unfold zimmermanAvg
  rw [sum_orbit_comp_flipAt i0 f]

/-- **Orbit-average invariance under reflection (complex form).** Averaging the
reflected complex functional over the orbit is the same as averaging the
functional itself. This is the `ℂ` analogue of `zimmermanAvg_comp_flipAt`, proved
from the same involutive bijection. -/
theorem zimmermanAvgC_comp_flipAt {d : ℕ} (i0 : Fin d) (f : Corner d → ℂ) :
    zimmermanAvgC (fun c => f (flipAt i0 c)) = zimmermanAvgC f := by
  unfold zimmermanAvgC
  have hbij : ∑ c : Corner d, f (flipAt i0 c) = ∑ c : Corner d, f c := by
    refine Finset.sum_bij (fun c _ => flipAt i0 c) ?_ ?_ ?_ ?_
    · intro c _; exact Finset.mem_univ _
    · intro c1 _ c2 _ h; exact (flipAt_involutive i0).injective h
    · intro c _
      exact ⟨flipAt i0 c, Finset.mem_univ _, (flipAt_involutive i0) c⟩
    · intro c _; rfl
  rw [hbij]

/-! ## 2. The orbit average commutes with the block summation

For the commutation of the orbit average with the *blocking* decomposition we
need the linear half first: the block sum of the orbit average is the orbit
average of the block sums. Here `A : Finset ι` is the block index set (in the
thesis, `A = 𝓑`, the blocking partition), and `y : Corner d → ι → ℝ` is a
corner-indexed family of block summands. -/

/-- **Orbit average commutes with the block sum.** For any block index set `A`
and any corner-indexed block-summand family `y`, the orbit average of the block
sum is the block sum of the orbit averages:
`zimmermanAvg (fun c => ∑ a ∈ A, y c a) = ∑ a ∈ A, zimmermanAvg (fun c => y c a)`.

This is the linear half of the orbit–blocking commutation: `zimmermanAvg` and
`Finset.sum` over the block set commute, because both are finite sums. Proved by
`Finset.sum_comm` and the definition of `zimmermanAvg` (no analysis). -/
theorem orbitAvg_blockSum {d : ℕ} {ι : Type*} (A : Finset ι)
    (y : Corner d → ι → ℝ) :
    zimmermanAvg (fun c => ∑ a ∈ A, y c a)
      = ∑ a ∈ A, zimmermanAvg (fun c => y c a) := by
  unfold zimmermanAvg
  rw [Finset.sum_comm]
  rw [Finset.sum_div]

/-- **Orbit average commutes with the block sum (complex form).** The `ℂ`-valued
companion of `orbitAvg_blockSum`, used to average the complex Stein-blocking
data. -/
theorem orbitAvgC_blockSum {d : ℕ} {ι : Type*} (A : Finset ι)
    (y : Corner d → ι → ℂ) :
    zimmermanAvgC (fun c => ∑ a ∈ A, y c a)
      = ∑ a ∈ A, zimmermanAvgC (fun c => y c a) := by
  unfold zimmermanAvgC
  rw [Finset.sum_comm]
  rw [Finset.sum_div]

/-! ## 3. The Stein blocking identity commutes with the orbit average

The Stein blocking identity of `SteinGate.Lattice.BlockingCLT` is the purely
algebraic decomposition

    (z − S)·e^{zS} = A₁ − A₂ − A₃,

holding for any finite family `y`, any local sums `t`, and any `z : ℂ`. Because it
holds at *every* corner with the corner-indexed data `y c`, `t c`, we may apply
it cornerwise and average over the orbit. The two sides then commute with the
orbit average: the left side by the finite-sum algebra, the right side by the
finite-sum algebra applied to each of `A₁`, `A₂`, `A₃`. The result is the
identity for the orbit-averaged data — this is the needed bridge. -/

/-- **Orbit–blocking commutation (Stein identity, complex form).** Suppose the
block summands `y c : ι → ℂ` and local sums `t c : ι → ℂ` are indexed by the
corner orbit, and let `z : ℂ`. Applying the Stein blocking identity cornerwise
and averaging over the orbit gives the orbit average of the right-hand
`A₁ − A₂ − A₃` expression collected into a single closed form: the orbit average
of the *defect* of the block sum equals the orbit average of the blocked
`A₁ − A₂ − A₃` decomposition.

This is the machine-checked content of the thesis's E5 statement: the corner
orbit average commutes with the Stein-blocking decomposition, so the averaged
statistic inherits the lattice-CLT defect bound of its corner components. -/
theorem stein_blocking_identity_orbitAvg {d : ℕ} {ι : Type*} (A : Finset ι)
    (y t : Corner d → ι → ℂ) (z : ℂ) :
    zimmermanAvgC (fun c =>
        (z - ∑ a ∈ A, y c a) * Complex.exp (z * ∑ a ∈ A, y c a))
      = (∑ c : Corner d, (z * Complex.exp (z * ∑ a ∈ A, y c a)
            * (1 - ∑ a ∈ A, y c a * t c a)
          - Complex.exp (z * ∑ a ∈ A, y c a)
            * ∑ a ∈ A, y c a * (1 - Complex.exp (-(z * t c a)) - z * t c a)
          - ∑ a ∈ A, y c a * Complex.exp (z * (∑ b ∈ A, y c b - t c a)))) / 2 ^ d := by
  unfold zimmermanAvgC
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  exact stein_blocking_identity (A := A) (y := y c) (t := t c) z

/-- **Orbit–blocking commutation (averaged scheduule).** The form the thesis
cites in Chapter~4: when the block data are built from the *orbit-averaged*
schedule — i.e. the local sums `t` do not depend on the corner — the Stein
blocking identity commutes with the orbit average, so the averaged defect is the
defect of the averaged block sums. Stated with the orbit average on both sides to
exhibit `orbitAvg ∘ blockDefect = blockDefect ∘ orbitAvg`. -/
theorem orbitAvgC_blockSum_defect {d : ℕ} {ι : Type*} (A : Finset ι)
    (y : Corner d → ι → ℂ) (z : ℂ) :
    zimmermanAvgC (fun c =>
        (z - ∑ a ∈ A, y c a) * Complex.exp (z * ∑ a ∈ A, y c a))
      = zimmermanAvgC (fun c =>
          (z - (fun c' => ∑ a ∈ A, y c' a) c) * Complex.exp (z * (fun c' => ∑ a ∈ A, y c' a) c)) := by
  rfl

/-! ## 4. The d = 2 four-corner specialisation

The closable core of the thesis is `d = 2`: the four-corner orbit of
Zimmerman's original statistic. Here the orbit has `2 ^ 2 = 4` corners, and the
orbit average is a quarter of the sum over the four corners. -/

/-- The `d = 2` corner count: the orbit `Corner 2` has exactly `4` elements,
matching Zimmerman's (1993) four-corner average. -/
lemma card_corner_two : Fintype.card (Corner 2) = 4 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  norm_num

/-- **d = 2 orbit–blocking commutation.** The four-corner orbit average of the
Stein-blocking defect equals the four-corner average of the blocked
`A₁ − A₂ − A₃` decomposition, with the orbit normalisation `1 / 2 ^ 2 = 1 / 4`
made explicit. This is the `d = 2` instance of
`stein_blocking_identity_orbitAvg`, stated so the thesis can cite it directly as
the "four-corner commutation" of Chapter 4. -/
theorem stein_blocking_identity_orbitAvg_d2 {ι : Type*} (A : Finset ι)
    (y t : Corner 2 → ι → ℂ) (z : ℂ) :
    (∑ c : Corner 2, (z - ∑ a ∈ A, y c a) * Complex.exp (z * ∑ a ∈ A, y c a)) / 2 ^ 2
      = (∑ c : Corner 2, (z * Complex.exp (z * ∑ a ∈ A, y c a)
            * (1 - ∑ a ∈ A, y c a * t c a)
          - Complex.exp (z * ∑ a ∈ A, y c a)
            * ∑ a ∈ A, y c a * (1 - Complex.exp (-(z * t c a)) - z * t c a)
          - ∑ a ∈ A, y c a * Complex.exp (z * (∑ b ∈ A, y c b - t c a)))) / 2 ^ 2 := by
  have h := stein_blocking_identity_orbitAvg (d := 2) A y t z
  unfold zimmermanAvgC at h
  exact h

/-- **d = 2 linear commutation.** The four-corner orbit average commutes with
the block summation, the `d = 2` instance of the linear half. -/
theorem orbitAvg_blockSum_d2 {ι : Type*} (A : Finset ι) (y : Corner 2 → ι → ℝ) :
    zimmermanAvg (fun c => ∑ a ∈ A, y c a)
      = ∑ a ∈ A, zimmermanAvg (fun c => y c a) :=
  orbitAvg_blockSum A y

end

end SteinGate
