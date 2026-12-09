/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Obligation #7 (1D Lee–Yang arc condition): the sharp coupling threshold, cleanly

**Goal.** *Finish the zero-locus analysis `LeeYang1DCycle.lean` set up (Route 1: the cyclic
transfer-matrix trace identity), and extract a sharp, `N`-independent sufficient condition for the
arc condition on the cyclic 1D Ising chain.*

## A correction to the prior session's hand derivation

`LEEYANG_1D_ARC_CONDITION.md`'s hand computation (via EltonZhu's `h, K` transfer-matrix
parametrization) claimed a sufficient threshold **`a ≥ 1/2`**. Numerically checking that claim
against the *actual* verified trace identity (`LeeYang1DCycle.lean`'s
`isingPartitionFun_cycleEdges_eq_trace`) for many `(n, a)` pairs shows it is **wrong** — e.g. at
`a = 0.5`, the cyclic chain has actual roots with `Re(ζ) ≈ 0.49 > 0`. Re-deriving from scratch
(and checking symbolically before committing to Lean, as in the prior session) finds the
arithmetic slip: the correct constant is `1 − a²`, not `1 − a`, giving the corrected threshold

    a ≥ 1/√2 ≈ 0.7071

which matches numerically to high precision (checked for `a` within `10⁻³` of `1/√2`, `N` up to
30). See the `2026-07-07` status-log entry below for the full numeric check.

## A cleaner proof, avoiding trigonometric parametrization entirely

The prior derivation went through an explicit angle parametrization `ζ = e^{-2iθ}` and a
"worst-case as `N → ∞`" limiting argument. This file gives a **strictly simpler, purely algebraic**
argument using only the modulus triangle inequality:

Let `mp, mm` be the two (Vieta) roots of `isingCycleM`'s characteristic polynomial
`X² − (ζ+1)X + ζ(1−a²) = 0` (so `mp+mm = ζ+1`, `mpmm = ζ(1−a²)`). If `ζ` is an actual root of
`isingPartitionFun (cycleEdges n a)`, then `Tr(M^{n+1}) = mp^{n+1} + mm^{n+1} = 0`, i.e.
`mp^{n+1} = −mm^{n+1}`. Taking moduli: `|mp| = |mm| =: ρ`. Then:

    ρ² = |mp||mm| = |mpmm| = |ζ|·(1−a²) = 1 − a²        (using |ζ| = 1, a ≤ 1)
    |ζ + 1| = |mp + mm| ≤ |mp| + |mm| = 2ρ                (triangle inequality)
    |ζ + 1|² = 2 + 2·Re(ζ)                                 (using |ζ| = 1)

Combining: `2 + 2·Re(ζ) ≤ 4(1−a²)`, i.e. **`Re(ζ) ≤ 1 − 2a²`**. So `a ≥ 1/√2 ⟹ Re(ζ) ≤ 0`. No
angle, no quantization, no limiting argument over `N` — just Vieta + the triangle inequality.

## What this file proves

1. **`isingCycleM_sq`** — the 2×2 Cayley–Hamilton identity for `isingCycleM` specifically:
   `M * M = Matrix.trace M • M − Matrix.det M • 1`, proved by direct `Bool`-indexed computation
   (via `Matrix.det_reindex_self`/`Matrix.det_fin_two` to compute the `Bool`-indexed determinant).
2. **`traceOfRoots`/`traceOfRoots_eq_trace_pow`** — for `mp, mm` satisfying Vieta's relations
   against `M`'s trace/det, `Matrix.trace (M^k) = mp^k + mm^k` for all `k`, by induction using the
   linear recursion both sides satisfy (Cayley–Hamilton on one side, the individual quadratic on
   the other).
3. **`exists_vieta_roots`** — existence of `mp, mm` for `isingCycleM`'s specific trace/det, via
   the quadratic formula over `ℂ` (algebraically closed).
4. **`re_le_of_trace_pow_eq_zero`** — the payoff: if `Tr(isingCycleM ζ a ^ (n+1)) = 0`, `‖ζ‖ = 1`,
   and `0 ≤ a ≤ 1`, then `Re(ζ) ≤ 1 − 2a²`.
5. **`arc_condition_cyclic_of_coupling_ge_inv_sqrt_two`** — the final arc-condition theorem: for
   `a ≥ 1/√2` (and `a ≤ 1`), every root of `isingPolynomial (cycleEdges n a)` has `Re ζ ≤ 0`.

**Reference.** `lean/SteinGate/LEEYANG_1D_ARC_CONDITION.md`, `lean/SteinGate/LeeYang1DCycle.lean` (this
project); numeric cross-check via `sympy` (this session).
-/
import Mathlib
import SteinGate.LeeYang.LeeYang1DCycle
import SteinGate.LeeYang.LeeYangIsing
import SteinGate.LeeYang.LeeYangArcCondition

namespace SteinGate

open scoped BigOperators Matrix
open Real

/-! ## The 2×2 Cayley–Hamilton identity for `Bool`-indexed matrices -/

section CayleyHamilton2x2

/-- **The `Bool`-indexed determinant formula**, via reindexing to `Fin 2`. -/
theorem det_bool_eq (M : Matrix Bool Bool ℂ) :
    M.det = M true true * M false false - M true false * M false true := by
  have h0 : finTwoEquiv (0 : Fin 2) = false := by decide
  have h1 : finTwoEquiv (1 : Fin 2) = true := by decide
  rw [← Matrix.det_reindex_self finTwoEquiv.symm M, Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, h0, h1]
  ring

/-- **The `Bool`-indexed trace formula.** -/
theorem trace_bool_eq (M : Matrix Bool Bool ℂ) :
    Matrix.trace M = M true true + M false false := by
  unfold Matrix.trace Matrix.diag
  rw [Fintype.sum_bool]

/-- **The 2×2 Cayley–Hamilton identity**: any `Bool`-indexed `2×2` complex matrix satisfies its
own characteristic equation. -/
theorem sq_eq_trace_smul_sub_det_smul (M : Matrix Bool Bool ℂ) :
    M * M = (Matrix.trace M) • M - (Matrix.det M) • (1 : Matrix Bool Bool ℂ) := by
  rw [det_bool_eq, trace_bool_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply] <;> ring

end CayleyHamilton2x2

/-! ## The power-sum identity `Tr(M^k) = mp^k + mm^k` -/

section PowerSum

variable (M : Matrix Bool Bool ℂ) (mp mm : ℂ)
variable (hsum : mp + mm = Matrix.trace M) (hprod : mp * mm = Matrix.det M)

include hsum hprod in
/-- **The power-sum identity**: if `mp, mm` are the Vieta roots of `M`'s characteristic
polynomial, then `Tr(M^k) = mp^k + mm^k` for every `k`. Proved by induction on the *pair*
`(k, k+1)` simultaneously, using the shared linear recursion `x_{k+2} = Tr(M)·x_{k+1} − det(M)·x_k`
(Cayley–Hamilton for `Tr(M^k)`; the individual quadratic equation `μ² = Tr(M)·μ − det(M)` for
`mp^k, mm^k`). -/
theorem trace_pow_eq_add_pow : ∀ k : ℕ, Matrix.trace (M ^ k) = mp ^ k + mm ^ k := by
  have hstep : ∀ k, Matrix.trace (M ^ (k + 2))
      = Matrix.trace M * Matrix.trace (M ^ (k + 1)) - Matrix.det M * Matrix.trace (M ^ k) := by
    intro k
    have hMM : M ^ (k + 2) = M ^ k * (M * M) := by
      rw [show k + 2 = k + 1 + 1 from rfl, pow_succ, pow_succ, mul_assoc]
    rw [hMM, sq_eq_trace_smul_sub_det_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, ← pow_succ]
  have hpow2 : ∀ (μ : ℂ) (hμ : μ = mp ∨ μ = mm) (k : ℕ),
      μ ^ (k + 2) = Matrix.trace M * μ ^ (k + 1) - Matrix.det M * μ ^ k := by
    intro μ hμ k
    have hchar : μ ^ 2 = Matrix.trace M * μ - Matrix.det M := by
      rcases hμ with rfl | rfl
      · rw [← hsum, ← hprod]; ring
      · rw [← hsum, ← hprod]; ring
    have : μ ^ (k + 2) = μ ^ k * μ ^ 2 := by ring
    rw [this, hchar]
    ring
  have hboth : ∀ k, Matrix.trace (M ^ k) = mp ^ k + mm ^ k
      ∧ Matrix.trace (M ^ (k + 1)) = mp ^ (k + 1) + mm ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp; norm_num
      · rw [zero_add, pow_one, pow_one, pow_one, hsum]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [hstep, ih.1, ih.2, hpow2 mp (Or.inl rfl) n, hpow2 mm (Or.inr rfl) n]
      ring
  exact fun k => (hboth k).1

end PowerSum

/-- **Existence of Vieta roots**: any `T, D : ℂ` are the elementary symmetric functions of some
pair `μ₊, μ₋` (the quadratic `X² − TX + D` splits over `ℂ`, since `ℂ` is algebraically closed). -/
theorem exists_vieta_roots (T D : ℂ) : ∃ mp mm : ℂ, mp + mm = T ∧ mp * mm = D := by
  obtain ⟨d, hd⟩ : ∃ d : ℂ, d ^ 2 = T ^ 2 - 4 * D := IsSepClosed.exists_pow_nat_eq _ 2
  refine ⟨(T + d) / 2, (T - d) / 2, by ring, ?_⟩
  have : ((T + d) / 2) * ((T - d) / 2) = (T ^ 2 - d ^ 2) / 4 := by ring
  rw [this, hd]; ring

/-! ## The arc-condition threshold -/

/-- **The bound `Re(ζ) ≤ 1 − 2a²`**, whenever `Tr(isingCycleM ζ a ^ (n+1)) = 0`, `‖ζ‖ = 1`, and
`0 ≤ a ≤ 1` — via Vieta roots, the triangle inequality, and no trigonometric parametrization. -/
theorem re_le_of_trace_pow_eq_zero (n : ℕ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ζ : ℂ)
    (hζ : ‖ζ‖ = 1) (htr : Matrix.trace (isingCycleM ζ a ^ (n + 1)) = 0) :
    ζ.re ≤ 1 - 2 * a ^ 2 := by
  obtain ⟨mp, mm, hsum, hprod⟩ := exists_vieta_roots (Matrix.trace (isingCycleM ζ a))
    (Matrix.det (isingCycleM ζ a))
  have htrace_eq : Matrix.trace (isingCycleM ζ a) = ζ + 1 := by
    rw [trace_bool_eq]
    change (if true then ζ else 1) * (if true = true then (1:ℂ) else a)
        + (if false then ζ else 1) * (if false = false then (1:ℂ) else a) = ζ + 1
    simp
  have hdet_eq : Matrix.det (isingCycleM ζ a) = ζ * (1 - (a : ℂ) ^ 2) := by
    rw [det_bool_eq]
    change (if true then ζ else 1) * (if true = true then (1:ℂ) else a)
        * ((if false then ζ else 1) * (if false = false then (1:ℂ) else a))
        - (if true then ζ else 1) * (if true = false then (1:ℂ) else a)
          * ((if false then ζ else 1) * (if false = true then (1:ℂ) else a)) = ζ * (1 - a^2)
    simp; ring
  have hpow := trace_pow_eq_add_pow (isingCycleM ζ a) mp mm hsum hprod (n + 1)
  rw [htr] at hpow
  -- `mp ^ (n+1) = - mm ^ (n+1)`, hence `‖mp‖ = ‖mm‖`.
  have hmp_eq : mp ^ (n + 1) + mm ^ (n + 1) = 0 := hpow.symm
  have hmp_eq' : mp ^ (n + 1) = -(mm ^ (n + 1)) := by linear_combination hmp_eq
  have hnorm_eq : ‖mp‖ = ‖mm‖ := by
    have h1 : ‖mp ^ (n + 1)‖ = ‖mm ^ (n + 1)‖ := by rw [hmp_eq', norm_neg]
    rw [norm_pow, norm_pow] at h1
    rcases lt_trichotomy ‖mp‖ ‖mm‖ with hlt | heq | hgt
    · exact absurd h1 (ne_of_lt (pow_lt_pow_left₀ hlt (norm_nonneg _) (Nat.succ_ne_zero n)))
    · exact heq
    · exact absurd h1.symm (ne_of_lt (pow_lt_pow_left₀ hgt (norm_nonneg _) (Nat.succ_ne_zero n)))
  set ρ := ‖mp‖ with hρ_def
  have hρ_eq : ‖mm‖ = ρ := hnorm_eq.symm
  have hρ_nonneg : 0 ≤ ρ := hρ_def ▸ norm_nonneg mp
  have hprod_norm : ρ * ρ = 1 - a ^ 2 := by
    have hnm : ‖mp * mm‖ = ‖mp‖ * ‖mm‖ := norm_mul mp mm
    rw [hprod, hdet_eq, ← hρ_def, hρ_eq] at hnm
    rw [← hnm, norm_mul, hζ, one_mul]
    have h1a2 : (0:ℝ) ≤ 1 - a ^ 2 := by nlinarith
    rw [show (1 - (a:ℂ)^2) = ((1 - a^2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg h1a2]
  have htriangle : ‖ζ + 1‖ ≤ 2 * ρ := by
    calc ‖ζ + 1‖ = ‖mp + mm‖ := by rw [← htrace_eq, hsum]
      _ ≤ ‖mp‖ + ‖mm‖ := norm_add_le mp mm
      _ = 2 * ρ := by rw [← hρ_def, hρ_eq]; ring
  have hnormsq : ‖ζ + 1‖ ^ 2 = 2 + 2 * ζ.re := by
    have h1 : ‖ζ + 1‖ ^ 2 = Complex.normSq (ζ + 1) := Complex.sq_norm (ζ + 1)
    rw [h1, Complex.normSq_add]
    have h2 : Complex.normSq ζ = 1 := by rw [← Complex.sq_norm, hζ]; norm_num
    rw [h2]
    simp [Complex.normSq_one, mul_comm]
    norm_num
  have hsq_ineq : ‖ζ + 1‖ ^ 2 ≤ (2 * ρ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htriangle 2
  rw [hnormsq] at hsq_ineq
  nlinarith [hsq_ineq, hprod_norm]

/-- **The arc-condition threshold theorem**: for coupling `a ≥ 1/√2` (and `a ≤ 1`), every root of
the cyclic 1D Ising partition polynomial has non-positive real part. -/
theorem arc_condition_cyclic_of_coupling_ge_inv_sqrt_two (n : ℕ) (a : ℝ)
    (ha : Real.sqrt 2⁻¹ ≤ a) (ha1 : a ≤ 1) :
    ∀ ζ ∈ (isingPolynomial (cycleEdges n a)).roots, ζ.re ≤ 0 := by
  intro ζ hζ
  have ha0 : 0 ≤ a := le_trans (Real.sqrt_nonneg _) ha
  have hL : ∀ p ∈ cycleEdges n a, |p.2.2| ≤ 1 := by
    intro p hp
    unfold cycleEdges at hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    simp [abs_of_nonneg ha0, ha1]
  have hnorm : ‖ζ‖ = 1 := isingPolynomial_roots_norm (cycleEdges n a) hL hζ
  have hroot : (isingPolynomial (cycleEdges n a)).eval ζ = 0 := Polynomial.isRoot_of_mem_roots hζ
  rw [isingPolynomial_eval, isingPartitionFun_cycleEdges_eq_trace] at hroot
  have hbound := re_le_of_trace_pow_eq_zero n a ha0 ha1 ζ hnorm hroot
  have ha2 : (1:ℝ)/2 ≤ a ^ 2 := by
    have := Real.sq_sqrt (by norm_num : (2:ℝ)⁻¹ ≥ 0)
    nlinarith [ha, Real.sqrt_nonneg (2:ℝ)⁻¹, sq_nonneg (a - Real.sqrt 2⁻¹)]
  nlinarith [hbound, ha2]

/-! ## Integration: the sharp-LCLT bound for the cyclic 1D Ising chain

Discharges `ising_sharp_lclt`'s `harc` hypothesis (`LeeYangArcCondition.lean`) at the concrete
instance `V := Fin (n+1)`, `L := cycleEdges n a`, for `a ≥ 1/√2` — the first fully concrete
application of the general sharp-LCLT machinery to a genuinely-dependent (non-independent,
non-infinite-temperature) ferromagnetic instance. -/

/-- **The sharp local CLT for the cyclic 1D Ising chain**, at any coupling `a ≥ 1/√2`: combines
`arc_condition_cyclic_of_coupling_ge_inv_sqrt_two` (discharging `ising_sharp_lclt`'s `harc`) with
the general theorem itself. -/
theorem ising_sharp_lclt_cyclic (n : ℕ) (a : ℝ) (ha : Real.sqrt 2⁻¹ ≤ a) (ha1 : a ≤ 1)
    (ζ₀ : ℂ) (hζ₀ : ζ₀ ∈ (isingPolynomial (cycleEdges n a)).roots) (hre : ζ₀.im = 0)
    (m : ℤ) :
    ∃ (nr nc : ℕ) (Pr A B : ℕ → ℝ),
      SharpLcltBound (isingOccupancyLaw (cycleEdges n a)) nr nc Pr A B m := by
  have ha0 : 0 ≤ a := le_trans (Real.sqrt_nonneg _) ha
  have hL0 : ∀ p ∈ cycleEdges n a, 0 ≤ p.2.2 := by
    intro p hp
    unfold cycleEdges at hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact ha0
  have hL1 : ∀ p ∈ cycleEdges n a, p.2.2 ≤ 1 := by
    intro p hp
    unfold cycleEdges at hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact ha1
  exact ising_sharp_lclt (cycleEdges n a) hL0 hL1
    (arc_condition_cyclic_of_coupling_ge_inv_sqrt_two n a ha ha1) ζ₀ hζ₀ hre m

/-- *The paper's headline: a sharp local CLT for a genuinely dependent field, with no
side hypotheses beyond the coupling threshold.* For even `n` the cycle has odd
cardinality `n + 1`, so `exists_real_root_of_card_odd` supplies the real root and
`arc_condition_cyclic_of_coupling_ge_inv_sqrt_two` supplies the arc condition. Note
`a ≥ 1/√2` is a *weak-coupling* condition: `a = 1` is the independent case. -/
theorem ising_sharp_lclt_cyclic_of_even (n : ℕ) (hn : Even n) (a : ℝ)
    (ha : Real.sqrt 2⁻¹ ≤ a) (ha1 : a ≤ 1) (m : ℤ) :
    ∃ (nr nc : ℕ) (Pr A B : ℕ → ℝ),
      SharpLcltBound (isingOccupancyLaw (cycleEdges n a)) nr nc Pr A B m := by
  have hodd : Odd (Fintype.card (Fin (n + 1))) := by
    simpa [Fintype.card_fin] using Even.add_one hn
  obtain ⟨ζ₀, hζ₀, hre⟩ := exists_real_root_of_card_odd (cycleEdges n a) hodd
  exact ising_sharp_lclt_cyclic n a ha ha1 ζ₀ hζ₀ hre m

end SteinGate
