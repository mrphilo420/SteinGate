/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Fixed-end 2×L Ising cylinders: transfer matrix, small-width zeros, conditional spectral gap

Formalizes the PROVED parts of `preprints/19_fixed_end_cylinders/manuscript.tex`
(Sections 2–4, 7).

## Contents

* The 4-state column transfer matrix `T = diag(w) * M` over `ℂ` (paper eq. (tm)) and the
  boundary polynomials `Qleft L = e₀₀ᵀ T^(L-1) diag(w) 𝟙`, `Qboth L = e₀₀ᵀ T^(L-1) diag(w) e₀₀`.
  States `Fin 4` encode `(b₀, b₁)` with `b₀ = s % 2`, `b₁ = s / 2`; state `0` is the empty column.
* Exact expansions `Qleft 2`, `Qboth 3`, `Qboth 4` (`Qleft_two`, `Qboth_three`, `Qboth_four`).
* Explicit zeros at the smallest widths: all zeros of `Qleft 2` (resp. `Qboth 3`) are the pair
  `ζ±`, of modulus `1/a` (resp. `1/a²`) and real part `-a` (resp. `-1`) `< 0`.
* The exact identity `Qboth 4 (I/a) = -2 (a⁶+a⁴+a²-1)` (width-four coincidence with `F₂`).
* An abstract three-term dominance lemma and a **conditional** theorem
  (`Qleft_ne_zero_of_uniformDominance`).

## What is and is not proved

Everything except the last theorem is unconditional. The last theorem is **CONDITIONAL on
the hypothesis `UniformDominance a0 K ρ`**, which is a *hypothesis*, not a result: it asserts a
uniform three-term spectral decomposition of `n ↦ Qleft (n+1)` at `ζ = I*y` with a dominant
mode, uniformly over `a ∈ [a0, 1]`, `y ∈ ℝ`. It is NOT proved in this file. It is proved for
`a0 = 9/10`, `K = 25`, `ρ = 1/2` in `LeeYangFixedEndUniformDominance`
(`uniformDominance_nine_tenths`). For other fixed `a0 > a_c*` it is only numerically supported. As `a0 ↓ a_c*` the ratio `ρ` tends to 1
(the two dominant modes coalesce at the exceptional point `(a_c*, 1)`), while numerically
`K = sup (|c2|+|c3|)/|c1|` stays below 1 and tends to 1; the individual coefficients diverge but
nearly cancel. The hypothesis with `ρ < 1` uniform cannot hold down to `a_c*`, but
`three_term_ne_zero` only needs `K < 1` and `ρ ≤ 1`: a proof that `K < 1` for all `a > a_c*` would
give `Qleft ≠ 0` on the imaginary axis at every width, i.e. the uniform bound, which stays open.
Nothing here proves that `Qleft L` has no zeros on the 
imaginary axis without the hypothesis.
-/
import Mathlib

namespace SteinGate

open Complex Matrix

namespace FixedEndCylinder

/-- First bit of a column state. -/
def bit0 (s : Fin 4) : Bool := decide (s.val % 2 = 1)
/-- Second bit of a column state. -/
def bit1 (s : Fin 4) : Bool := decide (s.val / 2 = 1)

/-- Column weight `w(b) = ζ^{|b|} a^{2[b₀≠b₁]}`. -/
def colWeight (a ζ : ℂ) (s : Fin 4) : ℂ :=
  ζ ^ ((if bit0 s then 1 else 0) + (if bit1 s then 1 else 0)) *
    a ^ (2 * (if bit0 s ≠ bit1 s then 1 else 0))

/-- Column-to-column coupling `M(b,c) = a^{#{i : b_i ≠ c_i}}`. -/
def colCoupling (a : ℂ) (s t : Fin 4) : ℂ :=
  a ^ ((if bit0 s ≠ bit0 t then 1 else 0) + (if bit1 s ≠ bit1 t then 1 else 0))

/-- The transfer matrix `T = diag(w) * M`. -/
noncomputable def T (a ζ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal (colWeight a ζ) * Matrix.of (colCoupling a)

/-- Left-fixed polynomial `Q^left_L = e₀₀ᵀ T^(L-1) diag(w) 𝟙`. -/
noncomputable def Qleft (a ζ : ℂ) (L : ℕ) : ℂ :=
  ((T a ζ) ^ (L - 1) *ᵥ (Matrix.diagonal (colWeight a ζ) *ᵥ fun _ => (1 : ℂ))) 0

/-- Both-fixed polynomial `Q^both_L = e₀₀ᵀ T^(L-1) diag(w) e₀₀`. -/
noncomputable def Qboth (a ζ : ℂ) (L : ℕ) : ℂ :=
  ((T a ζ) ^ (L - 1) *ᵥ (Matrix.diagonal (colWeight a ζ) *ᵥ Pi.single 0 (1 : ℂ))) 0

private lemma T_mulVec (a ζ : ℂ) (n : ℕ) (v : Fin 4 → ℂ) :
    (T a ζ) ^ (n + 1) *ᵥ v = (T a ζ) ^ n *ᵥ ((T a ζ) *ᵥ v) := by
  rw [pow_succ, ← Matrix.mulVec_mulVec]

section Simp
attribute [local simp] T colWeight colCoupling bit0 bit1 Matrix.mulVec dotProduct
  Fin.sum_univ_four Matrix.mul_apply Matrix.diagonal_apply Pi.single_apply

theorem Qleft_two (a ζ : ℂ) : Qleft a ζ 2 = 1 + 2 * a ^ 3 * ζ + a ^ 2 * ζ ^ 2 := by
  simp [Qleft, pow_succ]
  ring

theorem Qboth_three (a ζ : ℂ) : Qboth a ζ 3 = 1 + 2 * a ^ 4 * ζ + a ^ 4 * ζ ^ 2 := by
  have : Qboth a ζ 3 = ((T a ζ) *ᵥ ((T a ζ) *ᵥ
      (Matrix.diagonal (colWeight a ζ) *ᵥ Pi.single 0 (1 : ℂ)))) 0 := by
    simp only [Qboth]; rw [show 3 - 1 = 1 + 1 from rfl, T_mulVec, pow_one]
  rw [this]
  simp
  ring

theorem Qboth_four (a ζ : ℂ) : Qboth a ζ 4 =
    a ^ 4 * ζ ^ 4 + 4 * a ^ 6 * ζ ^ 3 + 2 * (a ^ 8 + a ^ 6 + a ^ 4) * ζ ^ 2
      + 4 * a ^ 4 * ζ + 1 := by
  have : Qboth a ζ 4 = ((T a ζ) *ᵥ ((T a ζ) *ᵥ ((T a ζ) *ᵥ
      (Matrix.diagonal (colWeight a ζ) *ᵥ Pi.single 0 (1 : ℂ))))) 0 := by
    simp only [Qboth]
    rw [show 4 - 1 = 2 + 1 from rfl, T_mulVec, show 2 = 1 + 1 from rfl, T_mulVec, pow_one]
  rw [this]
  simp
  ring

end Simp

/-- Width-four coincidence with the free-end `F₂(a) = 2(a⁶+a⁴+a²-1)`. -/
theorem Qboth_four_at_I_div (a : ℂ) (ha : a ≠ 0) :
    Qboth a (I / a) 4 = -2 * (a ^ 6 + a ^ 4 + a ^ 2 - 1) := by
  rw [Qboth_four]
  have h2 : I ^ 2 = -1 := I_sq
  have h3 : I ^ 3 = -I := by rw [pow_succ, h2]; ring
  have h4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
  simp only [div_pow, h2, h3, h4]
  field_simp
  ring

/-! ### Explicit zeros at the smallest widths -/

/-- The zeros `-a + ε I √(1-a⁴)/a` of `Qleft 2` (`ε = ±1`). -/
noncomputable def zetaLeft (a ε : ℝ) : ℂ := ⟨-a, ε * (Real.sqrt (1 - a ^ 4) / a)⟩

/-- The zeros `-1 + ε I √(1-a⁴)/a²` of `Qboth 3` (`ε = ±1`). -/
noncomputable def zetaBoth (a ε : ℝ) : ℂ := ⟨-1, ε * (Real.sqrt (1 - a ^ 4) / a ^ 2)⟩

private lemma sqrt_sq_cast (a : ℝ) (ha1 : a ≤ 1) (ha0 : 0 < a) :
    Real.sqrt (1 - a ^ 4) ^ 2 = 1 - a ^ 4 := by
  have : a ^ 4 ≤ 1 := pow_le_one₀ ha0.le ha1
  exact Real.sq_sqrt (by linarith)

/-- Factorisation of `Qleft 2` through its two zeros. -/
theorem Qleft_two_factor (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (z : ℂ) :
    Qleft a z 2 = (a : ℂ) ^ 2 * (z - zetaLeft a 1) * (z - zetaLeft a (-1)) := by
  rw [Qleft_two]
  have hs := sqrt_sq_cast a ha1 ha0
  set t : ℝ := Real.sqrt (1 - a ^ 4) / a with htdef
  have ht : t ^ 2 * a ^ 2 = 1 - a ^ 4 := by
    rw [htdef, div_pow, hs]; field_simp
  have htc : (t : ℂ) ^ 2 * (a : ℂ) ^ 2 = 1 - (a : ℂ) ^ 4 := by exact_mod_cast ht
  have e : ∀ ε : ℝ, zetaLeft a ε = -(a : ℂ) + ((ε * t : ℝ) : ℂ) * I := by
    intro ε; apply Complex.ext <;> simp [zetaLeft, htdef]
  rw [e, e]
  push_cast
  linear_combination (-1 : ℂ) * htc + (a : ℂ) ^ 2 * (t : ℂ) ^ 2 * I_sq

/-- Factorisation of `Qboth 3` through its two zeros. -/
theorem Qboth_three_factor (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (z : ℂ) :
    Qboth a z 3 = (a : ℂ) ^ 4 * (z - zetaBoth a 1) * (z - zetaBoth a (-1)) := by
  rw [Qboth_three]
  have hs := sqrt_sq_cast a ha1 ha0
  set t : ℝ := Real.sqrt (1 - a ^ 4) / a ^ 2 with htdef
  have ht : t ^ 2 * a ^ 4 = 1 - a ^ 4 := by
    rw [htdef, div_pow, hs]; field_simp
  have htc : (t : ℂ) ^ 2 * (a : ℂ) ^ 4 = 1 - (a : ℂ) ^ 4 := by exact_mod_cast ht
  have e : ∀ ε : ℝ, zetaBoth a ε = -1 + ((ε * t : ℝ) : ℂ) * I := by
    intro ε; apply Complex.ext <;>
      simp only [zetaBoth, htdef, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  rw [e, e]
  push_cast
  linear_combination (-1 : ℂ) * htc + (a : ℂ) ^ 4 * (t : ℂ) ^ 2 * I_sq

/-- Characterisation of the zero set of `Qleft 2`. -/
theorem Qleft_two_eq_zero_iff (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (z : ℂ) :
    Qleft a z 2 = 0 ↔ z = zetaLeft a 1 ∨ z = zetaLeft a (-1) := by
  have h : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast ha0.ne')
  rw [Qleft_two_factor a ha0 ha1, mul_assoc, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [h]

/-- Characterisation of the zero set of `Qboth 3`. -/
theorem Qboth_three_eq_zero_iff (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (z : ℂ) :
    Qboth a z 3 = 0 ↔ z = zetaBoth a 1 ∨ z = zetaBoth a (-1) := by
  have h : (a : ℂ) ^ 4 ≠ 0 := pow_ne_zero _ (by exact_mod_cast ha0.ne')
  rw [Qboth_three_factor a ha0 ha1, mul_assoc, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [h]

/-- The zeros `ζ±` of `Qleft 2` have modulus `1/a` and real part `-a < 0`. -/
theorem zetaLeft_norm_re (a ε : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (hε : ε ^ 2 = 1) :
    ‖zetaLeft a ε‖ = 1 / a ∧ (zetaLeft a ε).re = -a ∧ (zetaLeft a ε).re < 0 := by
  have hs := sqrt_sq_cast a ha1 ha0
  refine ⟨?_, rfl, by simp [zetaLeft, ha0]⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
  simp only [zetaLeft]
  have : ε * (Real.sqrt (1 - a ^ 4) / a) * (ε * (Real.sqrt (1 - a ^ 4) / a)) =
      (1 - a ^ 4) / a ^ 2 := by
    calc _ = ε ^ 2 * Real.sqrt (1 - a ^ 4) ^ 2 / a ^ 2 := by ring
      _ = _ := by rw [hε, hs]; ring
  rw [this]; field_simp; ring

/-- The zeros `ζ±` of `Qboth 3` have modulus `1/a²` and real part `-1 < 0`. -/
theorem zetaBoth_norm_re (a ε : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) (hε : ε ^ 2 = 1) :
    ‖zetaBoth a ε‖ = 1 / a ^ 2 ∧ (zetaBoth a ε).re = -1 ∧ (zetaBoth a ε).re < 0 := by
  have hs := sqrt_sq_cast a ha1 ha0
  refine ⟨?_, rfl, by simp [zetaBoth]⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
  simp only [zetaBoth]
  have : ε * (Real.sqrt (1 - a ^ 4) / a ^ 2) * (ε * (Real.sqrt (1 - a ^ 4) / a ^ 2)) =
      (1 - a ^ 4) / a ^ 4 := by
    calc _ = ε ^ 2 * Real.sqrt (1 - a ^ 4) ^ 2 / a ^ 4 := by ring
      _ = _ := by rw [hε, hs]; ring
  rw [this]; field_simp; ring

/-! ### Conditional spectral theorem -/

/-- Abstract three-term dominance: a dominant mode with a geometric gap beats the other two. -/
theorem three_term_ne_zero {c1 c2 c3 l1 l2 l3 : ℂ} {ρ K : ℝ} {n : ℕ}
    (h2 : ‖l2‖ ≤ ρ * ‖l1‖) (h3 : ‖l3‖ ≤ ρ * ‖l1‖)
    (hc : ‖c2‖ + ‖c3‖ ≤ K * ‖c1‖) (hc1 : c1 ≠ 0) (hl1 : l1 ≠ 0)
    (hρ : 0 ≤ ρ) (hK : K * ρ ^ n < 1) :
    c1 * l1 ^ n + c2 * l2 ^ n + c3 * l3 ^ n ≠ 0 := by
  intro h
  have hpos : 0 < ‖c1‖ * ‖l1‖ ^ n := by
    have := norm_pos_iff.2 hc1; have := norm_pos_iff.2 hl1; positivity
  have e2 : ‖c2 * l2 ^ n‖ ≤ ‖c2‖ * (ρ * ‖l1‖) ^ n := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 n) (norm_nonneg _)
  have e3 : ‖c3 * l3 ^ n‖ ≤ ‖c3‖ * (ρ * ‖l1‖) ^ n := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 n) (norm_nonneg _)
  have key : ‖c1 * l1 ^ n‖ = ‖c2 * l2 ^ n + c3 * l3 ^ n‖ := by
    have : c1 * l1 ^ n = -(c2 * l2 ^ n + c3 * l3 ^ n) := by linear_combination h
    rw [this, norm_neg]
  have hP : 0 ≤ (ρ * ‖l1‖) ^ n := by positivity
  have h4 : ‖c2 * l2 ^ n + c3 * l3 ^ n‖ ≤ (K * ‖c1‖) * (ρ * ‖l1‖) ^ n :=
    (norm_add_le _ _).trans <| by
      calc ‖c2 * l2 ^ n‖ + ‖c3 * l3 ^ n‖ ≤ (‖c2‖ + ‖c3‖) * (ρ * ‖l1‖) ^ n := by
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hc hP
  have h5 : (K * ‖c1‖) * (ρ * ‖l1‖) ^ n = (K * ρ ^ n) * (‖c1‖ * ‖l1‖ ^ n) := by
    rw [mul_pow]; ring
  have h6 : (K * ρ ^ n) * (‖c1‖ * ‖l1‖ ^ n) < ‖c1‖ * ‖l1‖ ^ n := by
    nlinarith
  rw [norm_mul, norm_pow] at key
  linarith

/-- **Hypothesis** (NOT proved): uniform dominance of a three-term spectral decomposition of
`n ↦ Qleft a (I*y) (n+1)`, uniformly over `a ∈ [a0,1]` and `y ∈ ℝ`, with constants `K`, `ρ < 1`.
Proved for `a0 = 9/10` (`uniformDominance_nine_tenths`); other `a0 > a_c*` are only numerically
supported; `ρ → 1` as `a0 ↓ a_c*` while numerically `K < 1` (see the module docstring), so this does
not give the sharp uniform bound (still open). -/
def UniformDominance (a0 K ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ρ < 1 ∧ ∀ a : ℝ, a ∈ Set.Icc a0 1 → ∀ y : ℝ,
    ∃ c1 c2 c3 l1 l2 l3 : ℂ,
      (∀ n : ℕ, Qleft a (I * y) (n + 1) = c1 * l1 ^ n + c2 * l2 ^ n + c3 * l3 ^ n) ∧
      c1 ≠ 0 ∧ l1 ≠ 0 ∧ ‖l2‖ ≤ ρ * ‖l1‖ ∧ ‖l3‖ ≤ ρ * ‖l1‖ ∧
      ‖c2‖ + ‖c3‖ ≤ K * ‖c1‖

/-- **CONDITIONAL** on `UniformDominance a0 K ρ` (not proved; see the module docstring):
`Qleft L (a, I*y) ≠ 0` for all `a ∈ [a0,1]`, `y ∈ ℝ`, once `L ≥ 1` and `K ρ^(L-1) < 1`. -/
theorem Qleft_ne_zero_of_uniformDominance {a0 K ρ : ℝ} (hU : UniformDominance a0 K ρ)
    {L : ℕ} (hL : 1 ≤ L) (hKL : K * ρ ^ (L - 1) < 1) :
    ∀ a : ℝ, a ∈ Set.Icc a0 1 → ∀ y : ℝ, Qleft a (I * y) L ≠ 0 := by
  obtain ⟨hρ0, -, hU⟩ := hU
  intro a ha y
  obtain ⟨c1, c2, c3, l1, l2, l3, hseq, hc1, hl1, h2, h3, hc⟩ := hU a ha y
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  rw [hseq]
  exact three_term_ne_zero h2 h3 hc hc1 hl1 hρ0 (by simpa using hKL)

end FixedEndCylinder

end SteinGate
