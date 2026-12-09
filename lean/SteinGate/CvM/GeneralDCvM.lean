/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# General-d origin-invariant Cramér–von Mises statistic (paper #11, Part II)

**Purpose.** `CornerSymmetrization.lean` (Part I) is literature-review
background: it formalizes the algebraic relationship between two *existing*
constructions (Chiu–Liu 2009's even-corner average, Zimmerman 1993's full
d=2 corner-orbit average). This file is Part II: it formalizes paper #11's
own first proposed contribution — the general-d generalization of
Zimmerman's origin-invariant Cramér–von Mises statistic ω̄²_d, for arbitrary
dimension d ≥ 1, via `zimmermanAvg` instantiated at the corner-oriented CvM
functional.

**Scope of this file (definitions only, sorry-free).**

* `cornerLe`, `edf`, `cornerCdf` — the corner-oriented empirical and
  theoretical CDFs, generalizing the classical CvM ingredients to an
  arbitrary corner of the unit cube as origin.
* `cvmAtCorner` — the per-corner Cramér–von Mises functional (Lebesgue-
  measure form, matching Zimmerman 1993 eq. 2).
* `omegaBarSqD` — the general-d statistic itself: `zimmermanAvg` from
  `CornerSymmetrization.lean` instantiated at `cvmAtCorner`.

**What this file does NOT yet establish: the O(n²) computing formula.**
The classical d=1 CvM statistic admits a finite rank-based computing
formula avoiding the integral; Zimmerman's d=2 eq. 3 is the bivariate
analogue. The general-d analogue is a genuinely open proof target, but a
*tractable* one: expanding `(edf - cornerCdf)^2` and integrating termwise,
every resulting integrand factors as a product over coordinates
(`∏ k, g (x k)` for a per-coordinate `g`, since both `edf` — after rewriting
`Finset.card` as a sum of indicators — and `cornerCdf` are themselves
products/sums of per-coordinate pieces, and `1{a ≤ x k} · 1{b ≤ x k}
= 1{max a b ≤ x k}` keeps the cross term in product form too). Mathlib
supplies exactly the Fubini tool this needs:
`MeasureTheory.integral_fintype_prod_eq_prod` (`Mathlib/MeasureTheory/
Integral/Pi.lean`), which reduces `∫ x, ∏ i, f i (x i) ∂(Measure.pi μ)` to
`∏ i, ∫ x, f i x ∂(μ i)`. The remaining work — routing `cvmAtCorner`'s
`unitCube`-restricted integral through `Measure.pi (fun _ => volume.restrict
(Set.Icc 0 1))`, discharging integrability side-conditions for the bounded
indicator/polynomial integrands, and evaluating the resulting 1-D integrals
(`∫_{Icc 0 1} t² dt = 1/3`, `∫_{Icc 0 1} 1{a≤t}·t dt = (1-a²)/2`, etc.) — is
real, multi-lemma work, deliberately left for a dedicated follow-up session
rather than attempted here without room to verify it end-to-end. -/
import Mathlib
import SteinGate.CvM.CornerSymmetrization

open SteinGate

namespace SteinGate

/-- A corner-oriented "≤" comparison: for corner `c`, coordinate `k` compares
    with `≤` if `c k = false` (the "low" side) and with `≥` if `c k = true`
    (the "high" side). This lets each of the `2^d` corners serve as an
    alternate origin for the empirical CDF, matching Zimmerman's (1993)
    orbit-average construction. -/
def cornerLe {d : ℕ} (c : Corner d) (a x : Fin d → ℝ) : Prop :=
  ∀ k, if c k then x k ≤ a k else a k ≤ x k

noncomputable instance cornerLe_decidable {d : ℕ} (c : Corner d) (a x : Fin d → ℝ) :
    Decidable (cornerLe c a x) := by
  unfold cornerLe; classical infer_instance

/-- The corner-`c`-oriented empirical CDF at `n` sample points `X`, evaluated
    at `x`: the fraction of sample points on the `c`-side of `x` in every
    coordinate. -/
noncomputable def edf {d n : ℕ} (c : Corner d) (X : Fin n → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  (Finset.univ.filter (fun i => cornerLe c (X i) x)).card / (n : ℝ)

/-- The theoretical corner-`c`-oriented CDF for the Uniform([0,1]^d) null
    (complete spatial randomness on the unit cube): the volume of the
    `c`-side box determined by `x`. -/
def cornerCdf {d : ℕ} (c : Corner d) (x : Fin d → ℝ) : ℝ :=
  ∏ k : Fin d, if c k then 1 - x k else x k

/-- The unit cube [0,1]^d as a `Set (Fin d → ℝ)`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc (0:ℝ) 1)

/-- The corner-`c`-oriented Cramér–von Mises functional (Lebesgue-measure
    form, matching Zimmerman 1993 eq. 2): the squared L² distance between the
    corner-oriented empirical CDF and its theoretical counterpart, integrated
    over the unit cube. -/
noncomputable def cvmAtCorner {d n : ℕ} (c : Corner d) (X : Fin n → Fin d → ℝ) : ℝ :=
  ∫ x in unitCube d, (edf c X x - cornerCdf c x) ^ 2

/-- **General-d origin-invariant Cramér–von Mises statistic** ω̄²_d
    (Zimmerman 1993's d=2 orbit-average construction, generalized to
    arbitrary d ≥ 1): the average, over all `2^d` corners of the unit cube,
    of the corner-oriented Cramér–von Mises functional. This is `zimmermanAvg`
    from `CornerSymmetrization.lean` instantiated at `f = cvmAtCorner · X`. -/
noncomputable def omegaBarSqD {d n : ℕ} (X : Fin n → Fin d → ℝ) : ℝ :=
  zimmermanAvg (fun c => cvmAtCorner (d := d) c X)

end SteinGate
