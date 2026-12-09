/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Non-vanishing of the torus Lee--Yang polynomial at `ζ = i` near `a = 0`

**Why this file exists.** `LeeYang2DTorusArcContinuity.lean` studies the sign of the `ζ = i`
evaluation of the `2 × (n+1)` torus partition polynomial as a function of the coupling `a`, and
proves non-vanishing on `(a_c*, 1)` via the cubic power sums. This file supplies the opposite
end of the range: the evaluation `a ↦ Q_n(i, a)` is a polynomial in `a`, so away from its
(possibly nonempty) zero set it vanishes only on a finite set. In particular it is nonzero on a
punctured neighbourhood of `a = 0`, for both parities of `n`.

The point of the punctured neighbourhood formulation is that `a = 0` itself is *not* in general
a point of non-vanishing: at `a = 0` the polynomial degenerates to `1 + X^(2(n+1))`, whose value
at `i` is `1 + (-1)^(n+1)`, which vanishes for even `n`. The finiteness argument is insensitive
to this, since `0` is only one point among the finitely many roots.

**What this closes.** `torusArcPoly`, `torusArcPoly_eval`, `torusArcPoly_ne_zero`,
`eventually_eval_ne_zero_ofReal` and the headline
`isingPolynomial_eval_I_eventually_ne_zero`.

**Roadmap.**
- ✔ `torusArcPoly` — the `ζ = i` evaluation as a polynomial in the coupling
- ✔ `torusArcPoly_eval` — its value at `a` is `Q_n(i, a)`
- ✔ `torusArcPoly_ne_zero` — the coupling polynomial is nonzero (evaluate at `a = 1`)
- ✔ `eventually_eval_ne_zero_ofReal` — a nonzero complex polynomial is nonzero off `0` on a
  punctured neighbourhood of the origin (finite root set)
- ✔ `isingPolynomial_eval_I_eventually_ne_zero` — transport back to `Q_n(i, ·)`
-/

import SteinGate.LeeYang.LeeYang2DTorusArcContinuity

namespace SteinGate

open Polynomial Filter
open scoped Topology

/-- **The `ζ = i` evaluation of the torus Lee--Yang polynomial, as a polynomial in the
coupling `a`.** The coefficient of `X^|S|` is `i^|S|`, and its exponent of `a` is the number of
edges of the torus that cross the boundary of the occupation set `S`. -/
noncomputable def torusArcPoly (n : ℕ) : Polynomial ℂ :=
  ∑ S : Finset (Fin (1 + 1) × Fin (n + 1)),
    Polynomial.C (Complex.I ^ S.card) *
      Polynomial.X ^ ((torusEdgeEndpoints 1 n).countP (fun p => decide (crosses p.1 p.2 S)))

/-- **`torusArcPoly` evaluates to `Q_n(i, a)`.** Every torus coefficient is a monomial in the
coupling, `isingCoeff (torusEdges 1 n a) S = a ^ (# crossing edges)`, so the sum over `S`
reproduces the partition function at `ζ = i`. -/
lemma torusArcPoly_eval (n : ℕ) (a : ℝ) :
    (torusArcPoly n).eval ((a : ℝ) : ℂ)
      = (isingPolynomial (torusEdges 1 n a)).eval Complex.I := by
  unfold torusArcPoly isingPolynomial
  rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    isingCoeff_torusEdges_eq_pow, Complex.ofReal_pow]
  ring

/-- **The coupling polynomial is nonzero.** At `a = 1` every torus coefficient equals `1`, and
the polynomial becomes `(1 + X)^(2(n+1))`, which is nonzero at `X = i` because `1 + i ≠ 0`. -/
lemma torusArcPoly_ne_zero (n : ℕ) : torusArcPoly n ≠ 0 := by
  intro h
  have h1 : (torusArcPoly n).eval ((1 : ℝ) : ℂ) = 0 := by
    rw [h]
    simp
  rw [torusArcPoly_eval n 1, isingPolynomial_torusEdges_one] at h1
  rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X] at h1
  have hI : (1 + Complex.I : ℂ) ≠ 0 := by
    intro hc
    have hre := congrArg Complex.re hc
    simp at hre
  exact pow_ne_zero _ hI h1

/-- **A nonzero complex polynomial does not vanish on a punctured neighbourhood of the
origin.** The root set `{z | p.eval z = 0}` is finite; its preimage under `ℝ → ℂ` is therefore a
finite set of reals, and after removing `0` its complement is an open neighbourhood of `0` on
which `p` cannot vanish away from `0` itself. -/
lemma eventually_eval_ne_zero_ofReal {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∀ᶠ a in 𝓝[≠] (0 : ℝ), p.eval ((a : ℝ) : ℂ) ≠ 0 := by
  have hZ : ({a : ℝ | p.IsRoot ((a : ℝ) : ℂ)}).Finite :=
    (Polynomial.finite_setOfPred_isRoot hp).preimage
      (f := fun a : ℝ => ((a : ℝ) : ℂ))
      (fun _ _ _ _ h => Complex.ofReal_injective h)
  have hT : ({a : ℝ | p.IsRoot ((a : ℝ) : ℂ)} \ {0}).Finite :=
    hZ.subset Set.sdiff_subset
  have hopen : IsOpen ({a : ℝ | p.IsRoot ((a : ℝ) : ℂ)} \ {0})ᶜ :=
    hT.isClosed.isOpen_compl
  have hmem : ({a : ℝ | p.IsRoot ((a : ℝ) : ℂ)} \ {0})ᶜ ∈ 𝓝 (0 : ℝ) := by
    refine hopen.mem_nhds ?_
    simp
  rw [eventually_nhdsWithin_iff]
  refine Filter.mem_of_superset hmem ?_
  intro a ha ha0 h
  exact ha ⟨h, ha0⟩

/-- **`Q_n(i, a) ≠ 0` for all `a` in a punctured neighbourhood of `0`.** For every `n`, the
`ζ = i` evaluation of the `2 × (n+1)` torus partition polynomial is a nonzero polynomial in the
coupling `a` (it is `(1+i)^(2(n+1))` at `a = 1`), hence it can vanish only at finitely many
`a`, so not on a deleted neighbourhood of `0`. -/
theorem isingPolynomial_eval_I_eventually_ne_zero (n : ℕ) :
    ∀ᶠ a in 𝓝[≠] (0 : ℝ), (isingPolynomial (torusEdges 1 n a)).eval Complex.I ≠ 0 := by
  have h := eventually_eval_ne_zero_ofReal (torusArcPoly_ne_zero n)
  simpa only [torusArcPoly_eval] using h

end SteinGate
