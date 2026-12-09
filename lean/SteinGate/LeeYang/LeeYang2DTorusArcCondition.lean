/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Obligation #7, 2D torus arc condition — explicit threshold for the 2×2 torus

The arc-condition threshold for the general (m+1)×(n+1) 2D torus is genuinely open
(see `LeeYang2DTorus.lean` lines 26–36). This file does two things:

* it proves a **concrete, rigorous threshold** for the smallest case, the 2×2 torus
  (`m = n = 1`), and
* it proves the **eigenvalue factorization** of the `2×(n+1)` torus partition function for
  *every* `n`, reducing the general arc condition to an arithmetic statement about one
  cubic and one explicit eigenvalue.

## Key result

**Threshold `a₀ := (√2 − 1)^{1/4} ≈ 0.802`.** For all `a ∈ [0,1]` satisfying `a⁴ ≥ √2 − 1`,
every Lee–Yang zero of the 2×2 torus Ising partition function satisfies `Re ζ ≤ 0`.

The proof uses the explicit closed form of the partition function as a reciprocal quartic
in `ζ`, reduces to a quadratic via `w = ζ + ζ⁻¹` (valid since all zeros lie on the unit
circle), and shows the quadratic is strictly positive for `w > 0` when `a⁴ ≥ √2 − 1`.

## What this file proves

1. `torus_2x2_partitionFun_eq` — explicit closed form of the partition function
   as a reciprocal quartic in `ζ` with coefficients in `ℚ[a]`.
2. `torus_2x2_arc_condition` — for `a⁴ ≥ √2 − 1` and `0 ≤ a ≤ 1`, every root
   of the partition function satisfies `Re ζ ≤ 0`.
3. `torusT_antisym_eigenvalue` — the exact antisymmetric eigenvalue
   `λ₄ = ζ·a²·(1 − a²)` of the 4×4 transfer matrix.
4. `torusT_sym_charPoly` — characteristic polynomial of the symmetric 3×3 block.
5. `isingPartitionFun_torusEdges_2xn_eq` — **the eigenvalue factorization for every `n`**:
   `Q_n(ζ) = Tr(torusT_sym^(n+1)) + λ₄^(n+1)`, i.e. the requested
   `Q_n = g_n + λ₄^(n+1)` with `g_n` the symmetric-sector trace.
   `charpoly_torusT_sym` identifies the cubic as `torusT_sym`'s characteristic polynomial,
   so `g_n` is the power sum of the cubic's three roots.

The numeric threshold `a_c(n)` for the arc condition is still a conjecture; the
factorization above isolates exactly what is missing (see the final docstring section).

6. `torusT_symTrace_recurrence` — `g_{k+3} = tr·g_{k+2} − s₂·g_{k+1} + det·g_k`, the cubic's
   linear recurrence; so `g_n` is the `n`-th power sum of the cubic's three roots.

**Reference.** `lean/SteinGate/LeeYang/LeeYang2DTorus.lean` (trace identity);
`lean/SteinGate/LeeYang/LeeYangArcCyclicThreshold.lean` (1D analogue).
-/
import Mathlib
import SteinGate.LeeYang.LeeYang2DTorus

namespace SteinGate

open scoped Matrix
open scoped ComplexConjugate

/-! ## Basis states for the 4 column configurations of the m=1 2D torus -/

/-- The 4 column configurations on `Fin 2` (m=1): all zeros, (1,0), (0,1), all ones. -/
def c00 : Fin 2 → Bool := fun _ => false
def c10 : Fin 2 → Bool := fun i => i = 0
def c01 : Fin 2 → Bool := fun i => i = 1
def c11 : Fin 2 → Bool := fun _ => true

@[simp] lemma c00_val_0 : c00 0 = false := rfl
@[simp] lemma c00_val_1 : c00 1 = false := rfl
@[simp] lemma c10_val_0 : c10 0 = true := rfl
@[simp] lemma c10_val_1 : c10 1 = false := rfl
@[simp] lemma c01_val_0 : c01 0 = false := rfl
@[simp] lemma c01_val_1 : c01 1 = true := rfl
@[simp] lemma c11_val_0 : c11 0 = true := rfl
@[simp] lemma c11_val_1 : c11 1 = true := rfl

/-! ## Matrix entries for the m=1 transfer matrix -/

lemma T_c00_c00 (a : ℝ) (ζ : ℂ) : torusT 1 ζ a c00 c00 = 1 := by
  unfold torusT; simp

lemma T_c00_c10 (a : ℝ) (ζ : ℂ) : torusT 1 ζ a c00 c10 = (a : ℂ) := by
  unfold torusT; simp

lemma T_c00_c01 (a : ℝ) (ζ : ℂ) : torusT 1 ζ a c00 c01 = (a : ℂ) := by
  unfold torusT; simp

lemma T_c00_c11 (a : ℝ) (ζ : ℂ) : torusT 1 ζ a c00 c11 = (a : ℂ) ^ 2 := by
  unfold torusT; simp [Fin.prod_univ_two, pow_two]

lemma T_c10_c00 (a : ℝ) (ζ : ℂ) : torusT 1 ζ a c10 c00 = ζ * (a : ℂ) ^ 3 := by
  unfold torusT; simp [Fin.prod_univ_two, c10, c00]; ring

lemma T_c10_c10 (a : ℝ) (ζ : ℂ) : torusT 1 ζ a c10 c10 = ζ * (a : ℂ) ^ 2 := by
  unfold torusT; simp [Fin.prod_univ_two, c10]; ring

lemma T_c10_c01 (a : ℝ) (ζ : ℂ) : torusT 1 ζ a c10 c01 = ζ * (a : ℂ) ^ 4 := by
  unfold torusT; simp [Fin.prod_univ_two, c10, c01]; ring

lemma T_c10_c11 (a : ℝ) (ζ : ℂ) : torusT 1 ζ a c10 c11 = ζ * (a : ℂ) ^ 3 := by
  unfold torusT; simp [Fin.prod_univ_two, c10, c11]; ring

lemma T_c01_c00 (a : ℝ) (ζ : ℂ) : torusT 1 ζ a c01 c00 = ζ * (a : ℂ) ^ 3 := by
  unfold torusT; simp [Fin.prod_univ_two, c01, c00]; ring

lemma T_c01_c10 (a : ℝ) (ζ : ℂ) : torusT 1 ζ a c01 c10 = ζ * (a : ℂ) ^ 4 := by
  unfold torusT; simp [Fin.prod_univ_two, c01, c10]; ring

lemma T_c01_c01 (a : ℝ) (ζ : ℂ) : torusT 1 ζ a c01 c01 = ζ * (a : ℂ) ^ 2 := by
  unfold torusT; simp [Fin.prod_univ_two, c01]; ring

lemma T_c01_c11 (a : ℝ) (ζ : ℂ) : torusT 1 ζ a c01 c11 = ζ * (a : ℂ) ^ 3 := by
  unfold torusT; simp [Fin.prod_univ_two, c01, c11]; ring

lemma T_c11_c00 (a : ℝ) (ζ : ℂ) : torusT 1 ζ a c11 c00 = ζ ^ 2 * (a : ℂ) ^ 2 := by
  unfold torusT; simp [c11, c00]

lemma T_c11_c10 (a : ℝ) (ζ : ℂ) : torusT 1 ζ a c11 c10 = ζ ^ 2 * (a : ℂ) := by
  unfold torusT; simp [Fin.prod_univ_two, c11, c10]

lemma T_c11_c01 (a : ℝ) (ζ : ℂ) : torusT 1 ζ a c11 c01 = ζ ^ 2 * (a : ℂ) := by
  unfold torusT; simp [Fin.prod_univ_two, c11, c01]

lemma T_c11_c11 (a : ℝ) (ζ : ℂ) : torusT 1 ζ a c11 c11 = ζ ^ 2 := by
  unfold torusT; simp [c11]

/-- Expand a Finset sum over the 4 column configurations. -/
lemma finset_sum_expand (f : (Fin 2 → Bool) → ℂ) :
    (∑ x ∈ ({c00, c10, c01, c11} : Finset (Fin 2 → Bool)), f x)
    = f c00 + f c10 + f c01 + f c11 := by
  have h01 : c00 ∉ ({c10, c01, c11} : Finset (Fin 2 → Bool)) := by decide
  have h02 : c10 ∉ ({c01, c11} : Finset (Fin 2 → Bool)) := by decide
  have h03 : c01 ∉ ({c11} : Finset (Fin 2 → Bool)) := by decide
  calc
    (∑ x ∈ ({c00, c10, c01, c11} : Finset (Fin 2 → Bool)), f x)
        = f c00 + (∑ x ∈ ({c10, c01, c11} : Finset (Fin 2 → Bool)), f x) := by
      rw [Finset.sum_insert h01]
    _ = f c00 + (f c10 + (∑ x ∈ ({c01, c11} : Finset (Fin 2 → Bool)), f x)) := by
      rw [Finset.sum_insert h02]
    _ = f c00 + (f c10 + (f c01 + (∑ x ∈ ({c11} : Finset (Fin 2 → Bool)), f x))) := by
      rw [Finset.sum_insert h03]
    _ = f c00 + (f c10 + (f c01 + f c11)) := by simp
    _ = f c00 + f c10 + f c01 + f c11 := by ring

/-- Expand a Finset sum over the 3 non-c00 column configurations. -/
lemma finset_sum_expand_rest (f : (Fin 2 → Bool) → ℂ) :
    (∑ x ∈ ({c10, c01, c11} : Finset (Fin 2 → Bool)), f x)
    = f c10 + f c01 + f c11 := by
  have h02 : c10 ∉ ({c01, c11} : Finset (Fin 2 → Bool)) := by decide
  have h03 : c01 ∉ ({c11} : Finset (Fin 2 → Bool)) := by decide
  calc
    (∑ x ∈ ({c10, c01, c11} : Finset (Fin 2 → Bool)), f x)
        = f c10 + (∑ x ∈ ({c01, c11} : Finset (Fin 2 → Bool)), f x) := by
      rw [Finset.sum_insert h02]
    _ = f c10 + (f c01 + (∑ x ∈ ({c11} : Finset (Fin 2 → Bool)), f x)) := by
      rw [Finset.sum_insert h03]
    _ = f c10 + (f c01 + f c11) := by simp
    _ = f c10 + f c01 + f c11 := by ring

/-- `Finset.univ` for `Fin 2 → Bool` consists of exactly the 4 column configurations. -/
lemma all_column_configs : (Finset.univ : Finset (Fin 2 → Bool)) = {c00, c10, c01, c11} := by
  decide

/-- Helper to compute each diagonal entry `(T²)_{b,b} = ∑_c T(b,c) * T(c,b)`. -/
lemma traceT2_entry (a : ℝ) (ζ : ℂ) (b : Fin 2 → Bool) :
    ((torusT 1 ζ a) ^ 2) b b = ∑ c : Fin 2 → Bool,
      torusT 1 ζ a b c * torusT 1 ζ a c b := by
  rw [pow_two, Matrix.mul_apply]

/-- The partition function for the 2×2 torus, as an explicit reciprocal quartic in ζ.
This is `Tr(T²)` where `T = torusT 1 ζ a`. -/
lemma torus_2x2_partitionFun_eq (a : ℝ) (ζ : ℂ) :
    isingPartitionFun (torusEdges 1 1 a) ζ
    = 1 + 4 * (a : ℂ) ^ 4 * ζ + (4 * (a : ℂ) ^ 4 + 2 * (a : ℂ) ^ 8) * ζ ^ 2
      + 4 * (a : ℂ) ^ 4 * ζ ^ 3 + ζ ^ 4 := by
  rw [isingPartitionFun_torusEdges_eq_trace (m := 1) (n := 1)]
  rw [Matrix.trace, all_column_configs]
  have h01 : c00 ∉ ({c10, c01, c11} : Finset (Fin 2 → Bool)) := by decide
  have h02 : c10 ∉ ({c01, c11} : Finset (Fin 2 → Bool)) := by decide
  have h03 : c01 ∉ ({c11} : Finset (Fin 2 → Bool)) := by decide
  rw [Finset.sum_insert h01, Finset.sum_insert h02, Finset.sum_insert h03,
    Finset.sum_singleton]
  simp [Matrix.diag, traceT2_entry, all_column_configs]
  rw [finset_sum_expand (fun x => torusT 1 ζ a c00 x * torusT 1 ζ a x c00),
    finset_sum_expand (fun x => torusT 1 ζ a c10 x * torusT 1 ζ a x c10),
    finset_sum_expand (fun x => torusT 1 ζ a c01 x * torusT 1 ζ a x c01),
    finset_sum_expand (fun x => torusT 1 ζ a c11 x * torusT 1 ζ a x c11)]
  simp [T_c00_c00, T_c00_c10, T_c00_c01, T_c00_c11,
    T_c10_c00, T_c10_c10, T_c10_c01, T_c10_c11,
    T_c01_c00, T_c01_c10, T_c01_c01, T_c01_c11,
    T_c11_c00, T_c11_c10, T_c11_c01, T_c11_c11]
  ring

/-! ## The reciprocal substitution `w = ζ + ζ⁻¹` -/

/-- For `|ζ| = 1`, we have `ζ⁻¹ = conj(ζ)`. -/
lemma inv_eq_conj_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ζ⁻¹ = conj ζ := by
  have h_mul : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
    norm_num
  rw [eq_inv_of_mul_eq_one_right h_mul]

/-- For `|ζ| = 1`, the quantity `ζ + ζ⁻¹` equals `2·Re(ζ)` and is therefore real. -/
lemma add_inv_eq_two_mul_re_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ζ + ζ⁻¹ = ((2 * ζ.re : ℝ) : ℂ) := by
  rw [inv_eq_conj_of_norm_eq_one hζ, Complex.add_conj]

/-- Reduce the reciprocal quartic `Q(ζ)/ζ²` to a quadratic in `w = ζ + ζ⁻¹`. -/
lemma recip_quartic_to_quadratic (a : ℝ) (ζ : ℂ) (hζ : ζ ≠ 0) :
    let b : ℂ := (a : ℂ) ^ 4
    let w : ℂ := ζ + ζ⁻¹
    (isingPartitionFun (torusEdges 1 1 a) ζ) * ζ⁻¹ ^ 2
    = w ^ 2 + 4 * b * w + (4 * b + 2 * b ^ 2 - 2) := by
  intro b w
  rw [torus_2x2_partitionFun_eq a ζ]
  have hcalc : (1 + 4 * ((a : ℂ) ^ 4) * ζ + (4 * ((a : ℂ) ^ 4) + 2 * ((a : ℂ) ^ 8)) * ζ ^ 2
      + 4 * ((a : ℂ) ^ 4) * ζ ^ 3 + ζ ^ 4) * ζ⁻¹ ^ 2
    = (ζ ^ 2 + ζ⁻¹ ^ 2) + 4 * ((a : ℂ) ^ 4) * (ζ + ζ⁻¹)
      + (4 * ((a : ℂ) ^ 4) + 2 * ((a : ℂ) ^ 8)) := by
    field_simp [hζ]
    ring
  rw [hcalc]
  have hwsq : (ζ + ζ⁻¹) ^ 2 = ζ ^ 2 + ζ⁻¹ ^ 2 + 2 := by
    field_simp [hζ]
    ring
  calc
    (ζ ^ 2 + ζ⁻¹ ^ 2) + 4 * ((a : ℂ) ^ 4) * (ζ + ζ⁻¹) + (4 * ((a : ℂ) ^ 4) + 2 * ((a : ℂ) ^ 8))
        = ((ζ + ζ⁻¹) ^ 2 - 2) + 4 * ((a : ℂ) ^ 4) * (ζ + ζ⁻¹)
          + (4 * ((a : ℂ) ^ 4) + 2 * (((a : ℂ) ^ 4) ^ 2)) := by
      rw [hwsq]; ring
    _ = (ζ + ζ⁻¹) ^ 2 + 4 * ((a : ℂ) ^ 4) * (ζ + ζ⁻¹)
          + (4 * ((a : ℂ) ^ 4) + 2 * (((a : ℂ) ^ 4) ^ 2) - 2) := by ring
    _ = w ^ 2 + 4 * b * w + (4 * b + 2 * b ^ 2 - 2) := by
      unfold w b; ring

/-! ## Real inequality: quadratic positivity under the threshold -/

/-- For `w > 0` and `b ≥ √2 − 1`, the quadratic `w² + 4b·w + (4b + 2b² − 2)` is positive. -/
lemma quadratic_pos_of_w_pos (w b : ℝ) (hw : 0 < w) (hb_nonneg : 0 ≤ b)
    (hb_thresh : Real.sqrt 2 - 1 ≤ b) :
    0 < w ^ 2 + 4 * b * w + (4 * b + 2 * b ^ 2 - 2) := by
  have h_sq_bound : (2 : ℝ) ≤ (b + 1) ^ 2 := by
    have hb1 : Real.sqrt 2 ≤ b + 1 := by linarith
    have h_nonneg_sqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have h_nonneg_b1 : 0 ≤ b + 1 := by nlinarith
    calc
      (2 : ℝ) = (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
      _ = (Real.sqrt 2) * (Real.sqrt 2) := by ring
      _ ≤ (Real.sqrt 2) * (b + 1) :=
        mul_le_mul_of_nonneg_left hb1 h_nonneg_sqrt
      _ ≤ (b + 1) * (b + 1) :=
        mul_le_mul_of_nonneg_right hb1 h_nonneg_b1
      _ = (b + 1) ^ 2 := by ring
  have h_const_nonneg : 0 ≤ 4 * b + 2 * b ^ 2 - 2 := by nlinarith
  have h_w_sq_pos : 0 < w ^ 2 := pow_pos hw 2
  have h_4bw_nonneg : 0 ≤ 4 * b * w := by nlinarith
  nlinarith

/-! ## Arc condition main theorem -/

/-- **Arc condition for the 2×2 torus.**
For ferromagnetic coupling `0 ≤ a ≤ 1` satisfying `a⁴ ≥ √2 − 1`
(equivalently, `a ≥ (√2 − 1)^{1/4} ≈ 0.802`), every Lee–Yang zero
of the 2×2 torus Ising partition function satisfies `Re ζ ≤ 0`.

The proof is by contradiction: suppose some root `ζ` has `Re ζ > 0`.
Setting `w := ζ + ζ⁻¹ = 2·Re(ζ) > 0`, the partition function identity
`Q(ζ) = 0` reduces via `Q(ζ)/ζ²` to the quadratic
`w² + 4a⁴·w + (4a⁴ + 2a⁸ − 2) = 0`.  But the lemma
`quadratic_pos_of_w_pos` shows this quadratic is strictly positive
whenever `w > 0` and `a⁴ ≥ √2 − 1` — a contradiction.
Therefore no root can have positive real part: the Lee–Yang zeros
are confined to the left half of the unit circle (including the
imaginary axis). -/
theorem torus_2x2_arc_condition (a : ℝ) (ha : Real.sqrt 2 - 1 ≤ a ^ 4)
    (ha_nonneg : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ ζ ∈ (isingPolynomial (torusEdges 1 1 a)).roots, ζ.re ≤ 0 := by
  intro ζ hζ
  -- Edge-weight bound for the Lee–Yang circle theorem:
  -- every edge in the 2×2 torus has weight a
  have hL : ∀ p ∈ torusEdges 1 1 a, |p.2.2| ≤ 1 := by
    intro p hp
    rw [torusEdges_weight_eq 1 1 a p hp, abs_of_nonneg ha_nonneg]
    exact ha1
  -- Lee–Yang circle theorem: all roots lie on the unit circle
  have hnorm : ‖ζ‖ = 1 := isingPolynomial_roots_norm (torusEdges 1 1 a) hL hζ
  -- Root condition: Q(ζ) = 0
  have hroot : (isingPolynomial (torusEdges 1 1 a)).eval ζ = 0 :=
    Polynomial.isRoot_of_mem_roots hζ
  rw [isingPolynomial_eval] at hroot
  -- hroot: isingPartitionFun (torusEdges 1 1 a) ζ = 0

  by_contra! hre
  -- hre: ζ.re > 0

  have hζ_ne : ζ ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm

  -- From |ζ| = 1: ζ + ζ⁻¹ = 2·Re(ζ) which is a positive real number
  have h_add_real : ζ + ζ⁻¹ = ((2 * ζ.re : ℝ) : ℂ) :=
    add_inv_eq_two_mul_re_of_norm_eq_one hnorm

  -- Set up real variables: w = 2·Re(ζ) > 0, c = a⁴ ≥ √2 − 1
  set w : ℝ := 2 * ζ.re with hw_def
  set c : ℝ := a ^ 4 with hc_def
  have hw_pos : 0 < w := by
    unfold w; nlinarith
  have hc_nonneg : 0 ≤ c := pow_nonneg ha_nonneg 4
  have hc_thresh : Real.sqrt 2 - 1 ≤ c := ha

  -- From the root condition Q(ζ) = 0, multiply by ζ⁻²
  have hQzero_recip : (isingPartitionFun (torusEdges 1 1 a) ζ) * ζ⁻¹ ^ 2 = 0 := by
    rw [hroot, zero_mul]

  -- Replace Q(ζ) · ζ⁻² by the quadratic in w (via the reciprocal identity)
  rw [recip_quartic_to_quadratic a ζ hζ_ne] at hQzero_recip

  -- Substitute ζ + ζ⁻¹ = w (as a real number cast to ℂ)
  rw [h_add_real, hw_def] at hQzero_recip
  -- hQzero_recip: 0 = (w:ℂ)² + 4·(a:ℂ)⁴·(w:ℂ) + (4·(a:ℂ)⁴ + 2·((a:ℂ)⁴)² − 2)

  -- The RHS is purely real: (w² + 4c·w + (4c + 2c² − 2) : ℝ) coerced to ℂ
  have h_real_rhs : ((w : ℂ) ^ 2 + 4 * ((a : ℂ) ^ 4) * (w : ℂ)
      + (4 * ((a : ℂ) ^ 4) + 2 * (((a : ℂ) ^ 4) ^ 2) - 2))
    = ((w ^ 2 + 4 * c * w + (4 * c + 2 * c ^ 2 - 2) : ℝ) : ℂ) := by
    unfold c
    push_cast
    ring

  rw [h_real_rhs] at hQzero_recip

  -- hQzero_recip: (0 : ℂ) = ((real_expr : ℝ) : ℂ)
  -- The coercion ℝ → ℂ is injective, so the real equation forces real_expr = 0
  have h_real_zero : w ^ 2 + 4 * c * w + (4 * c + 2 * c ^ 2 - 2) = 0 := by
    exact_mod_cast hQzero_recip

  -- But by the positivity lemma, the LHS is > 0 when w > 0 and c ≥ √2 − 1
  have h_pos : 0 < w ^ 2 + 4 * c * w + (4 * c + 2 * c ^ 2 - 2) :=
    quadratic_pos_of_w_pos w c hw_pos hc_nonneg hc_thresh

  linarith

/-! ## Extension to 2×n torus: eigenvalue decomposition of the 4×4 transfer matrix

For `m = 1` (two rows), the row-transfer matrix `torusT 1 ζ a` is 4×4 regardless
of the number of columns `n + 1`.  Its four eigenvalues `λ₁, …, λ₄` therefore
determine the partition function for **any** `n` via

`Q_n(ζ) = Tr(T^(n+1)) = λ₁^(n+1) + λ₂^(n+1) + λ₃^(n+1) + λ₄^(n+1)`.

The matrix `T` commutes with the swap operator that exchanges the two column
configurations `c10` and `c01`.  Hence `T` is block‑diagonal in the basis

  `e₁ = c00`,  `e₂ = c10 + c01`,  `e₃ = c11`  (symmetric, 3‑dimensional)
  `e₄ = c10 − c01`                           (antisymmetric, 1‑dimensional)

The antisymmetric eigenvalue is exact; the symmetric block gives the remaining
three eigenvalues via a cubic.

### Exact antisymmetric eigenvalue

`λ₄ = ζ · a² · (1 − a²)`. -/

/-- The antisymmetric eigenvector: `+1` on `c10`, `−1` on `c01`, `0` elsewhere.
In the basis `(c00, c10, c01, c11)` this is `(0, 1, −1, 0)`. -/
def antisymEigenvec : (Fin 2 → Bool) → ℂ :=
  fun b => if b = c10 then 1 else if b = c01 then -1 else 0

@[simp] lemma antisymEigenvec_c00 : antisymEigenvec c00 = 0 := by
  unfold antisymEigenvec; rw [ite_eq_right (by decide : c00 ≠ c10), ite_eq_right (by decide : c00 ≠ c01)]
@[simp] lemma antisymEigenvec_c10 : antisymEigenvec c10 = 1 := by
  unfold antisymEigenvec; rw [ite_eq_left rfl]
@[simp] lemma antisymEigenvec_c01 : antisymEigenvec c01 = -1 := by
  unfold antisymEigenvec; rw [ite_eq_right (by decide : c01 ≠ c10), ite_eq_left rfl]
@[simp] lemma antisymEigenvec_c11 : antisymEigenvec c11 = 0 := by
  unfold antisymEigenvec; rw [ite_eq_right (by decide : c11 ≠ c10), ite_eq_right (by decide : c11 ≠ c01)]

/-- `torusT 1 ζ a` acting on the antisymmetric eigenvector gives
`ζ · a² · (1 − a²)` times the eigenvector. -/
lemma torusT_antisym_eigenvalue (a : ℝ) (ζ : ℂ) :
    (torusT 1 ζ a).mulVec antisymEigenvec =
    (ζ * (a : ℂ) ^ 2 * (1 - (a : ℂ) ^ 2)) • antisymEigenvec := by
  ext b
  have h_cases (b : Fin 2 → Bool) : b = c00 ∨ b = c10 ∨ b = c01 ∨ b = c11 := by
    have h_mem : b ∈ ({c00, c10, c01, c11} : Finset (Fin 2 → Bool)) := by
      rw [← all_column_configs]; exact Finset.mem_univ b
    simpa [Finset.mem_insert, Finset.mem_singleton] using h_mem
  rcases h_cases b with rfl|rfl|rfl|rfl
  · unfold Matrix.mulVec dotProduct
    rw [all_column_configs, finset_sum_expand,
      show antisymEigenvec c00 = (0 : ℂ) from antisymEigenvec_c00]
    simp [T_c00_c00, T_c00_c10, T_c00_c01, T_c00_c11,
      antisymEigenvec_c10, antisymEigenvec_c01, antisymEigenvec_c11]
  · unfold Matrix.mulVec dotProduct
    rw [all_column_configs, finset_sum_expand,
      show antisymEigenvec c00 = (0 : ℂ) from antisymEigenvec_c00]
    simp [T_c10_c00, T_c10_c10, T_c10_c01, T_c10_c11,
      antisymEigenvec_c10, antisymEigenvec_c01, antisymEigenvec_c11]; ring
  · unfold Matrix.mulVec dotProduct
    rw [all_column_configs, finset_sum_expand,
      show antisymEigenvec c00 = (0 : ℂ) from antisymEigenvec_c00]
    simp [T_c01_c00, T_c01_c10, T_c01_c01, T_c01_c11,
      antisymEigenvec_c10, antisymEigenvec_c01, antisymEigenvec_c11]; ring
  · unfold Matrix.mulVec dotProduct
    rw [all_column_configs, finset_sum_expand,
      show antisymEigenvec c00 = (0 : ℂ) from antisymEigenvec_c00]
    simp [T_c11_c00, T_c11_c10, T_c11_c01, T_c11_c11,
      antisymEigenvec_c10, antisymEigenvec_c01, antisymEigenvec_c11]

/-! ### The symmetric 3×3 block `T_sym`

In the ordered basis `(c00, c10 + c01, c11)` of the swap-symmetric sector, the transfer
matrix `torusT 1 ζ a` restricts to the matrix `torusTsym` (defined below) whose **columns
are the images of the basis vectors**:

`T_sym = [ 1,      2a,             a²       ]`
`        [ ζa³,    ζa²(1 + a²),    ζa³      ]`
`        [ ζ²a²,   2ζ²a,           ζ²       ]`

Its characteristic polynomial `λ³ − tr·λ² + s₂·λ − det` has coefficients

* trace:  `tr = 1 + ζa²(1 + a²) + ζ²`
* sum of 2×2 principal minors:
  `s₂ = ζa²(1 − a²) + ζ²(1 − a⁴) + ζ³a²(1 − a²)`
* determinant:  `det = ζ³a²(1 − a²)³`

(An earlier revision of this file carried a factor `2` on every `c10 + c01`-coupled term,
both in the displayed matrix and in the coefficients below; that is the characteristic
polynomial of a matrix slightly different from the block actually realised by `torusT`.
The factor is removed here and the claim is checked against `torusT` itself by
`charpoly_torusT_sym` below.) -/

/-- The characteristic polynomial of the 3×3 symmetric block of `torusT`. -/
noncomputable def torusT_sym_charPoly (a : ℝ) (ζ : ℂ) : Polynomial ℂ :=
  let tr := 1 + ζ * (a : ℂ) ^ 2 * (1 + (a : ℂ) ^ 2) + ζ ^ 2
  let s2 := ζ * (a : ℂ) ^ 2 * (1 - (a : ℂ) ^ 2) + ζ ^ 2 * (1 - (a : ℂ) ^ 4) +
    ζ ^ 3 * (a : ℂ) ^ 2 * (1 - (a : ℂ) ^ 2)
  let det := ζ ^ 3 * (a : ℂ) ^ 2 * (1 - (a : ℂ) ^ 2) ^ 3
  Polynomial.X ^ 3 - Polynomial.C tr * Polynomial.X ^ 2 + Polynomial.C s2 * Polynomial.X -
    Polynomial.C det

/-! ### The symmetric block, the antisymmetric eigenvalue, and the `2×(n+1)` factorization

This section turns the block decomposition sketched above into theorems.  The four eigenvalues
of `torusT 1 ζ a` are `λ₄ = ζa²(1 − a²)` together with the three roots of the cubic
`torusT_sym_charPoly`, and the `2×(n+1)` partition function is

`Q_n(ζ) = Tr(T^(n+1)) = g_n(ζ,a) + λ₄(ζ,a)^(n+1)`,   `g_n(ζ,a) = Tr(torusT_sym^(n+1))`,

which is `isingPartitionFun_torusEdges_2xn_eq`.  `g_n` depends on `n` only through powers of the
symmetric block, whose characteristic polynomial is the cubic (`charpoly_torusT_sym`). -/

/-! #### The symmetric block, the antisymmetric eigenvalue, and the two sector embeddings -/

noncomputable def torusT_antisymEigen (a : ℝ) (ζ : ℂ) : ℂ :=
  ζ * (a : ℂ) ^ 2 * (1 - (a : ℂ) ^ 2)

noncomputable def torusT_sym (a : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 2 * (a : ℂ), (a : ℂ) ^ 2;
    ζ * (a : ℂ) ^ 3, ζ * (a : ℂ) ^ 2 * (1 + (a : ℂ) ^ 2), ζ * (a : ℂ) ^ 3;
    ζ ^ 2 * (a : ℂ) ^ 2, 2 * ζ ^ 2 * (a : ℂ), ζ ^ 2]

noncomputable def torusT_symVec (x : Fin 3 → ℂ) : (Fin 2 → Bool) → ℂ :=
  fun b => if b = c00 then x 0 else if b = c11 then x 2 else x 1

noncomputable def torusT_symTrace (a : ℝ) (ζ : ℂ) (n : ℕ) : ℂ :=
  Matrix.trace ((torusT_sym a ζ) ^ n)

@[simp] lemma c00_ne_c10 : c00 ≠ c10 := by decide
@[simp] lemma c00_ne_c01 : c00 ≠ c01 := by decide
@[simp] lemma c00_ne_c11 : c00 ≠ c11 := by decide
@[simp] lemma c10_ne_c00 : c10 ≠ c00 := by decide
@[simp] lemma c10_ne_c01 : c10 ≠ c01 := by decide
@[simp] lemma c10_ne_c11 : c10 ≠ c11 := by decide
@[simp] lemma c01_ne_c00 : c01 ≠ c00 := by decide
@[simp] lemma c01_ne_c10 : c01 ≠ c10 := by decide
@[simp] lemma c01_ne_c11 : c01 ≠ c11 := by decide
@[simp] lemma c11_ne_c00 : c11 ≠ c00 := by decide
@[simp] lemma c11_ne_c10 : c11 ≠ c10 := by decide
@[simp] lemma c11_ne_c01 : c11 ≠ c01 := by decide

@[simp] lemma torusT_symVec_c00 (x : Fin 3 → ℂ) : torusT_symVec x c00 = x 0 := by
  simp [torusT_symVec]

@[simp] lemma torusT_symVec_c10 (x : Fin 3 → ℂ) : torusT_symVec x c10 = x 1 := by
  simp [torusT_symVec]

@[simp] lemma torusT_symVec_c01 (x : Fin 3 → ℂ) : torusT_symVec x c01 = x 1 := by
  simp [torusT_symVec]

@[simp] lemma torusT_symVec_c11 (x : Fin 3 → ℂ) : torusT_symVec x c11 = x 2 := by
  simp [torusT_symVec]

lemma columnConfig_cases (b : Fin 2 → Bool) : b = c00 ∨ b = c10 ∨ b = c01 ∨ b = c11 := by
  have h_mem : b ∈ ({c00, c10, c01, c11} : Finset (Fin 2 → Bool)) := by
    rw [← all_column_configs]; exact Finset.mem_univ b
  simpa [Finset.mem_insert, Finset.mem_singleton] using h_mem

lemma fun_eq_of_columnConfig_cases {f g : (Fin 2 → Bool) → ℂ}
    (h0 : f c00 = g c00) (h1 : f c10 = g c10) (h2 : f c01 = g c01)
    (h3 : f c11 = g c11) : f = g := by
  funext b
  rcases columnConfig_cases b with rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-! #### Expanding `mulVec` on the two sectors -/

lemma torusT_mulVec_expand (a : ℝ) (ζ : ℂ) (v : (Fin 2 → Bool) → ℂ)
    (b : Fin 2 → Bool) :
    ((torusT 1 ζ a).mulVec v) b =
      torusT 1 ζ a b c00 * v c00 + torusT 1 ζ a b c10 * v c10 +
        torusT 1 ζ a b c01 * v c01 + torusT 1 ζ a b c11 * v c11 := by
  unfold Matrix.mulVec dotProduct
  rw [all_column_configs, finset_sum_expand]

lemma torusT_sym_mulVec_expand (a : ℝ) (ζ : ℂ) (x : Fin 3 → ℂ) (i : Fin 3) :
    ((torusT_sym a ζ).mulVec x) i =
      torusT_sym a ζ i 0 * x 0 + torusT_sym a ζ i 1 * x 1 + torusT_sym a ζ i 2 * x 2 := by
  unfold Matrix.mulVec dotProduct
  rw [Fin.sum_univ_three]

theorem torusT_mulVec_symVec (a : ℝ) (ζ : ℂ) (x : Fin 3 → ℂ) :
    (torusT 1 ζ a).mulVec (torusT_symVec x) =
      torusT_symVec ((torusT_sym a ζ).mulVec x) := by
  apply fun_eq_of_columnConfig_cases
  · rw [torusT_symVec_c00, torusT_sym_mulVec_expand, torusT_mulVec_expand]
    simp [torusT_sym, T_c00_c00, T_c00_c10, T_c00_c01, T_c00_c11]
    ring
  · rw [torusT_symVec_c10, torusT_sym_mulVec_expand, torusT_mulVec_expand]
    simp [torusT_sym, T_c10_c00, T_c10_c10, T_c10_c01, T_c10_c11]
    ring
  · rw [torusT_symVec_c01, torusT_sym_mulVec_expand, torusT_mulVec_expand]
    simp [torusT_sym, T_c01_c00, T_c01_c10, T_c01_c01, T_c01_c11]
    ring
  · rw [torusT_symVec_c11, torusT_sym_mulVec_expand, torusT_mulVec_expand]
    simp [torusT_sym, T_c11_c00, T_c11_c10, T_c11_c01, T_c11_c11]
    ring

/-! #### The action of `torusT` on the two sectors, and its powers -/

lemma torusT_mulVec_antisym (a : ℝ) (ζ : ℂ) (y : ℂ) :
    (torusT 1 ζ a).mulVec (y • antisymEigenvec) =
      (y * torusT_antisymEigen a ζ) • antisymEigenvec := by
  rw [Matrix.mulVec_smul, torusT_antisym_eigenvalue, smul_smul]
  rfl

lemma torusT_pow_mulVec_symVec (a : ℝ) (ζ : ℂ) (k : ℕ) (x : Fin 3 → ℂ) :
    ((torusT 1 ζ a) ^ k).mulVec (torusT_symVec x) =
      torusT_symVec (((torusT_sym a ζ) ^ k).mulVec x) := by
  induction k with
  | zero => simp [Matrix.one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, torusT_mulVec_symVec,
      Matrix.mulVec_mulVec, ← pow_succ']

lemma torusT_pow_mulVec_antisym (a : ℝ) (ζ : ℂ) (k : ℕ) (y : ℂ) :
    ((torusT 1 ζ a) ^ k).mulVec (y • antisymEigenvec) =
      (y * (torusT_antisymEigen a ζ) ^ k) • antisymEigenvec := by
  induction k with
  | zero => simp [Matrix.one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, torusT_mulVec_antisym, mul_assoc, ← pow_succ]

lemma torusT_pow_mulVec_antisym_one (a : ℝ) (ζ : ℂ) (k : ℕ) :
    ((torusT 1 ζ a) ^ k).mulVec antisymEigenvec =
      ((torusT_antisymEigen a ζ) ^ k) • antisymEigenvec := by
  simpa using torusT_pow_mulVec_antisym a ζ k 1

/-! #### The trace identity `Tr(T^k) = Tr(torusT_sym^k) + λ₄^k` -/

lemma torusT_pow_entry_single (a : ℝ) (ζ : ℂ) (k : ℕ) (b : Fin 2 → Bool) :
    ((torusT 1 ζ a) ^ k) b b =
      (((torusT 1 ζ a) ^ k).mulVec (Pi.single b (1 : ℂ))) b := by
  rw [Matrix.mulVec_single_one]
  rfl

lemma torusT_symVec_single_zero :
    torusT_symVec (Pi.single (0 : Fin 3) (1 : ℂ)) = Pi.single c00 (1 : ℂ) := by
  apply fun_eq_of_columnConfig_cases <;> simp [torusT_symVec]

lemma torusT_symVec_single_one :
    torusT_symVec (Pi.single (1 : Fin 3) (1 : ℂ)) =
      Pi.single c10 (1 : ℂ) + Pi.single c01 (1 : ℂ) := by
  apply fun_eq_of_columnConfig_cases <;> simp [torusT_symVec]

lemma torusT_symVec_single_two :
    torusT_symVec (Pi.single (2 : Fin 3) (1 : ℂ)) = Pi.single c11 (1 : ℂ) := by
  apply fun_eq_of_columnConfig_cases <;> simp [torusT_symVec]

lemma single_c10_decomp :
    (Pi.single c10 (1 : ℂ) : (Fin 2 → Bool) → ℂ) =
      (1 / 2 : ℂ) •
        (torusT_symVec (Pi.single (1 : Fin 3) (1 : ℂ)) + antisymEigenvec) := by
  apply fun_eq_of_columnConfig_cases
  all_goals simp [torusT_symVec, Pi.smul_apply]
  all_goals ring

lemma single_c01_decomp :
    (Pi.single c01 (1 : ℂ) : (Fin 2 → Bool) → ℂ) =
      (1 / 2 : ℂ) •
        (torusT_symVec (Pi.single (1 : Fin 3) (1 : ℂ)) + (-1) • antisymEigenvec) := by
  apply fun_eq_of_columnConfig_cases
  all_goals simp [torusT_symVec, Pi.smul_apply]
  all_goals ring

lemma torusT_pow_diag_c00 (a : ℝ) (ζ : ℂ) (k : ℕ) :
    ((torusT 1 ζ a) ^ k) c00 c00 = ((torusT_sym a ζ) ^ k) 0 0 := by
  rw [torusT_pow_entry_single, ← torusT_symVec_single_zero, torusT_pow_mulVec_symVec,
    torusT_symVec_c00, Matrix.mulVec_single_one]
  rfl

lemma torusT_pow_diag_c11 (a : ℝ) (ζ : ℂ) (k : ℕ) :
    ((torusT 1 ζ a) ^ k) c11 c11 = ((torusT_sym a ζ) ^ k) 2 2 := by
  rw [torusT_pow_entry_single, ← torusT_symVec_single_two, torusT_pow_mulVec_symVec,
    torusT_symVec_c11, Matrix.mulVec_single_one]
  rfl

lemma torusT_pow_diag_c10 (a : ℝ) (ζ : ℂ) (k : ℕ) :
    ((torusT 1 ζ a) ^ k) c10 c10 =
      (1 / 2 : ℂ) * (((torusT_sym a ζ) ^ k) 1 1 + (torusT_antisymEigen a ζ) ^ k) := by
  rw [torusT_pow_entry_single, single_c10_decomp, Matrix.mulVec_smul, Matrix.mulVec_add,
    torusT_pow_mulVec_symVec, torusT_pow_mulVec_antisym_one]
  simp [torusT_symVec, Pi.smul_apply]

lemma torusT_pow_diag_c01 (a : ℝ) (ζ : ℂ) (k : ℕ) :
    ((torusT 1 ζ a) ^ k) c01 c01 =
      (1 / 2 : ℂ) * (((torusT_sym a ζ) ^ k) 1 1 + (torusT_antisymEigen a ζ) ^ k) := by
  rw [torusT_pow_entry_single, single_c01_decomp, Matrix.mulVec_smul, Matrix.mulVec_add,
    Matrix.mulVec_smul, torusT_pow_mulVec_symVec, torusT_pow_mulVec_antisym_one]
  simp [torusT_symVec, Pi.smul_apply]

theorem trace_pow_torusT (a : ℝ) (ζ : ℂ) (k : ℕ) :
    Matrix.trace ((torusT 1 ζ a) ^ k) =
      Matrix.trace ((torusT_sym a ζ) ^ k) + (torusT_antisymEigen a ζ) ^ k := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [all_column_configs, finset_sum_expand, Fin.sum_univ_three]
  rw [torusT_pow_diag_c00, torusT_pow_diag_c10, torusT_pow_diag_c01, torusT_pow_diag_c11]
  ring_nf

/-! #### The factorization of the `2×(n+1)` partition function -/

/-- **The `2×(n+1)` torus partition function splits into a symmetric part and the exact
antisymmetric eigenvalue.**  In the notation of the file header,
`Q_n(ζ) = g_n(ζ,a) + λ₄(ζ,a)^(n+1)` with `g_n = Tr(T_sym^(n+1))`. -/
theorem isingPartitionFun_torusEdges_2xn_eq (n : ℕ) (a : ℝ) (ζ : ℂ) :
    isingPartitionFun (torusEdges 1 n a) ζ =
      torusT_symTrace a ζ (n + 1) + (torusT_antisymEigen a ζ) ^ (n + 1) := by
  rw [isingPartitionFun_torusEdges_eq_trace, trace_pow_torusT]
  rfl

/-! #### The cubic is the characteristic polynomial of `torusT_sym` -/

/-- The characteristic polynomial of `torusT_sym` is the corrected cubic
`torusT_sym_charPoly`, validating the coefficients recorded in the file. -/
theorem charpoly_torusT_sym (a : ℝ) (ζ : ℂ) :
    (torusT_sym a ζ).charpoly = torusT_sym_charPoly a ζ := by
  apply Polynomial.funext
  intro t
  rw [Matrix.eval_charpoly, torusT_sym_charPoly]
  simp [Matrix.det_fin_three, torusT_sym]
  ring

/-! #### The cubic's coefficients as named scalars, Cayley–Hamilton, and the `g_n` recurrence

Writing `tr`, `s₂`, `det` for the three coefficients of `torusT_sym_charPoly`, the symmetric block
satisfies `M³ = tr·M² − s₂·M + det·1` (`torusT_sym_cayley_hamilton`), and therefore its traces obey
the linear recurrence of the cubic (`torusT_symTrace_recurrence`):

`g_{k+3} = tr·g_{k+2} − s₂·g_{k+1} + det·g_k`.

So `g_n` is exactly the `n`-th power sum of the three roots of the cubic. -/

/-- The `X²` coefficient of the symmetric cubic. -/
noncomputable def torusT_symTr (a : ℝ) (ζ : ℂ) : ℂ :=
  1 + ζ * (a : ℂ) ^ 2 * (1 + (a : ℂ) ^ 2) + ζ ^ 2

/-- The `X` coefficient of the symmetric cubic. -/
noncomputable def torusT_symS2 (a : ℝ) (ζ : ℂ) : ℂ :=
  ζ * (a : ℂ) ^ 2 * (1 - (a : ℂ) ^ 2) + ζ ^ 2 * (1 - (a : ℂ) ^ 4) +
    ζ ^ 3 * (a : ℂ) ^ 2 * (1 - (a : ℂ) ^ 2)

/-- The constant coefficient of the symmetric cubic. -/
noncomputable def torusT_symDet (a : ℝ) (ζ : ℂ) : ℂ :=
  ζ ^ 3 * (a : ℂ) ^ 2 * (1 - (a : ℂ) ^ 2) ^ 3

lemma torusT_sym_charPoly_eq (a : ℝ) (ζ : ℂ) :
    torusT_sym_charPoly a ζ =
      Polynomial.X ^ 3 - Polynomial.C (torusT_symTr a ζ) * Polynomial.X ^ 2 +
        Polynomial.C (torusT_symS2 a ζ) * Polynomial.X - Polynomial.C (torusT_symDet a ζ) := by
  simp [torusT_sym_charPoly, torusT_symTr, torusT_symS2, torusT_symDet]

/-- **Cayley–Hamilton for the symmetric block**, in the concrete form
`M³ = tr·M² − s₂·M + det·1`. -/
theorem torusT_sym_cayley_hamilton (a : ℝ) (ζ : ℂ) :
    (torusT_sym a ζ) ^ 3 = torusT_symTr a ζ • (torusT_sym a ζ) ^ 2 -
      torusT_symS2 a ζ • (torusT_sym a ζ) + torusT_symDet a ζ • 1 := by
  have h := Matrix.aeval_self_charpoly (torusT_sym a ζ)
  rw [charpoly_torusT_sym, torusT_sym_charPoly_eq] at h
  simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul] at h
  have h' : (torusT_sym a ζ) ^ 3 - torusT_symTr a ζ • (torusT_sym a ζ) ^ 2 +
      torusT_symS2 a ζ • (torusT_sym a ζ) - torusT_symDet a ζ • 1 = 0 := h
  rw [sub_eq_zero] at h'
  rw [← h']
  abel

/-- **The symmetric-sector trace satisfies the cubic recurrence.**  `g_n` is the `n`-th power
sum of the roots of `torusT_sym_charPoly`, hence obeys
`g_{k+3} = tr·g_{k+2} − s₂·g_{k+1} + det·g_k`. -/
theorem torusT_symTrace_recurrence (a : ℝ) (ζ : ℂ) (k : ℕ) :
    torusT_symTrace a ζ (k + 3) =
      torusT_symTr a ζ * torusT_symTrace a ζ (k + 2) -
        torusT_symS2 a ζ * torusT_symTrace a ζ (k + 1) +
          torusT_symDet a ζ * torusT_symTrace a ζ k := by
  have h := Matrix.aeval_self_charpoly (torusT_sym a ζ)
  rw [charpoly_torusT_sym, torusT_sym_charPoly_eq] at h
  simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul] at h
  have h2 := congrArg (fun N => (torusT_sym a ζ) ^ k * N) h
  simp only [mul_sub, mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_zero,
    ← pow_add, ← pow_succ] at h2
  have h3 := congrArg Matrix.trace h2
  simp only [Matrix.trace_zero, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul] at h3
  simp only [torusT_symTrace]
  linear_combination h3

/-! ### What is now proved for general `n`, and what remains open

**Proved (`isingPartitionFun_torusEdges_2xn_eq`).** For every `n ≥ 1` the `2×(n+1)` torus
partition function factors as

  `Q_n(ζ) = g_n(ζ,a) + λ₄(ζ,a)^(n+1)`,
  `g_n(ζ,a) = Matrix.trace ((torusT_sym a ζ)^(n+1))`,
  `λ₄(ζ,a) = ζ a² (1 − a²)`,

and `torusT_sym_charPoly` is *exactly* the characteristic polynomial of the symmetric block
(`charpoly_torusT_sym`).  Hence `g_n` is the `(n+1)`-st power sum of the three roots of the
cubic, and the entire `n`-dependence of `Q_n` is concentrated in `g_n` and `λ₄^(n+1)`.
Concretely `g_n` obeys the cubic's linear recurrence
`torusT_symTrace_recurrence : g_{k+3} = tr·g_{k+2} − s₂·g_{k+1} + det·g_k`
(with `tr`, `s₂`, `det` the three coefficients of `torusT_sym_charPoly`), which is the precise
sense in which `g_n` "comes from the cubic".

**Still open (but sharply reduced).** The numeric threshold `a_c(n)` — the claim that `Re ζ ≤ 0`
for every Lee–Yang zero whenever `a ≥ a_c(n)` — remains a conjecture, and no closed form is known
for any `n > 1` (`torus_2x2_arc_condition`, `a⁴ ≥ √2 − 1`, is the only kernel-proved case).
The earlier note `a_c(n) → a_c* ≈ 0.824` is superseded; the correct limit is
`a_c* = 0.8637850566870240299…`.

**The `ζ = i` reduction (analysis-level, not yet formalized).** Evaluate the factorization at
`ζ = i`. The symmetric cubic becomes

  `X³ − iT X² − S X + iD`,   `T = a²(1+a²)`, `S = 1 − a⁴`, `D = a²(1−a²)³`  (all real),

so its roots are `i·y₁, i·y₂, i·y₃` where the `y_j` are the roots of the *real* cubic

  `R_a(y) = y³ − T y² + S y − D`.

With `λ₄(i,a) = i·d`, `d = a²(1−a²) > 0`, this gives the exact identity

  `Q_n(i,a) = i^(n+1) · (p_{n+1}(a) + d^(n+1))`,   `p_k = y₁^k + y₂^k + y₃^k`,

and `p_k` obeys Newton's recurrence `p_k = T p_{k-1} − S p_{k-2} + D p_{k-3}`.  Equivalently,
`a_c(n)` is the largest root in `(0,1)` of the real polynomial `F_n(a) := i^(−n+1) Q_n(i,a)`
(real because `Q_n` is reciprocal of degree `2(n+1)`).  For `n = 1` this collapses to
`F₁ = 2(a⁸ + 2a⁴ − 1)`, recovering `a⁴ = √2 − 1` exactly.

**The uniform threshold `a_c*`.** For `a > a_c*` the cubic `R_a` has three *positive* real roots,
hence `F_n(a) = p_{n+1}(a) + d^(n+1) > 0` for every `n`, so no zero sits at `ζ = ±i`.  Since the
Lee–Yang circle theorem confines every zero to `|ζ| = 1`, the count of zeros in `Re ζ > 0` can
change only at `ζ = ±i`, so that count is constant on `(a_c*, 1)`; at `a = 1` it is `0` because
`Q_n(1,ζ) = (1+ζ)^(2(n+1))`.  Hence `Re ζ ≤ 0` for **every** `n` and every `a ∈ (a_c*, 1)`, and
the constant is optimal (`F_n(a) < 0` for some `n` whenever `a < a_c*`).  The critical value is
exactly the vanishing of `disc R_a`:

  `disc R_a = 4(a²−1)² · (a¹⁶ + 2a¹⁴ − 2a¹² + 26a¹⁰ − 48a⁸ + 30a⁶ − 2a⁴ − 2a² − 1)`,

whose root in `(0,1)` is `a_c*`; equivalently `a_c*²` is the unique root in `(0,1)` of
`x⁸ + 2x⁷ − 2x⁶ + 26x⁵ − 48x⁴ + 30x³ − 2x² − 2x − 1`.  Only the factorization and the width-2
threshold are kernel-proved here; the reduction and the continuity argument above are recorded
as analysis in paper #18 and are not yet formalized.

**What the factorization does formalize.** The general problem is thereby reduced to a statement
about the three roots of one explicit real cubic: one must show that
`g_n(ζ,a) + λ₄(ζ,a)^(n+1)` cannot vanish when `Re ζ > 0` and `a` is large. -/

end SteinGate
