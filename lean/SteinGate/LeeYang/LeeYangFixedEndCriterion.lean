/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Fixed-end 2×L Ising cylinders: the resultant criterion and the elementary facts

Formalizes `preprints/19_fixed_end_cylinders/manuscript.tex`:

* `lem:facts` (elementary facts): `Q(0) = 1`, the leading coefficient is `a^m` (`m = 2` left-fixed,
  `m = 4` both-fixed, monic for free ends) with the exact degree, real coefficients (the complex
  `Qleft`, `Qboth` of `LeeYangFixedEndCylinder` are evaluations of real polynomials
  `QleftP`, `QbothP`), and `Q_1(ζ) = (1+ζ)^N`.
* `prop:resultant` (resultant criterion): `Q(iy) = A(t) + i y B(t)`, `t = y²`, with `A`, `B` the
  even/odd parts with signs `(-1)^k`; `Q` has an imaginary-axis zero iff `A`, `B` have a common
  root `t > 0`; this forces `Polynomial.resultant A B = 0`; the set `Σ_L` of crossing couplings
  is the set of `a ∈ (0,1)` with a common positive root; `Σ_2^left = Σ_3^both = ∅`.

Nothing here is conditional: no `sorry`, standard axioms only.
-/
import SteinGate.LeeYang.LeeYangFixedEndCylinder

namespace SteinGate

namespace FixedEndCylinder

namespace Criterion

open Complex Matrix Polynomial

/-! ### Part A: even/odd decomposition (abstract, for any real polynomial) -/

/-- Even part with signs: `A(t) = Σ_j (-1)^j c_{2j} t^j`. -/
noncomputable def evenPart (p : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (p.natDegree + 1), C ((-1 : ℝ) ^ j * p.coeff (2 * j)) * X ^ j

/-- Odd part with signs: `B(t) = Σ_j (-1)^j c_{2j+1} t^j`. -/
noncomputable def oddPart (p : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (p.natDegree + 1), C ((-1 : ℝ) ^ j * p.coeff (2 * j + 1)) * X ^ j

theorem sum_range_two_mul (m : ℕ) (f : ℕ → ℂ) :
    ∑ k ∈ Finset.range (2 * m), f k = ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    simp only [Finset.sum_range_succ]
    rw [ih]
    ring

/-- `Q(iy) = A(y²) + i y B(y²)`. -/
theorem eval₂_imag (p : ℝ[X]) (y : ℝ) :
    p.eval₂ (algebraMap ℝ ℂ) (I * y) =
      (((evenPart p).eval (y ^ 2) : ℝ) : ℂ) + I * y * (((oddPart p).eval (y ^ 2) : ℝ) : ℂ) := by
  have hdeg : p.natDegree < 2 * (p.natDegree + 1) := by omega
  rw [Polynomial.eval₂_eq_sum_range' (algebraMap ℝ ℂ) hdeg, sum_range_two_mul]
  simp only [evenPart, oddPart, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (I * (y : ℂ)) ^ (2 * j) = (-1) ^ j * ((y : ℂ) ^ 2) ^ j := by
    rw [pow_mul, show (I * (y : ℂ)) ^ 2 = -1 * (y : ℂ) ^ 2 by rw [mul_pow, I_sq], mul_pow]
  have e2 : (I * (y : ℂ)) ^ (2 * j + 1) = (I * (y : ℂ)) ^ (2 * j) * (I * (y : ℂ)) := pow_succ _ _
  rw [e2, e1]
  simp only [Complex.coe_algebraMap]
  ring

theorem ofReal_add_I_mul_eq_zero_iff (A B y : ℝ) :
    (A : ℂ) + I * y * B = 0 ↔ A = 0 ∧ y * B = 0 := by
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im] at h1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re]
      linarith
    · simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im]
      linarith

/-- `Q(iy) = 0` iff `A(y²) = 0` and `y B(y²) = 0` (real and imaginary parts). -/
theorem eval₂_imag_eq_zero_iff (p : ℝ[X]) (y : ℝ) :
    p.eval₂ (algebraMap ℝ ℂ) (I * y) = 0 ↔
      (evenPart p).eval (y ^ 2) = 0 ∧ y * (oddPart p).eval (y ^ 2) = 0 := by
  rw [eval₂_imag]
  exact ofReal_add_I_mul_eq_zero_iff _ _ _

theorem evenPart_eval_zero (p : ℝ[X]) : (evenPart p).eval 0 = p.coeff 0 := by
  have h := eval₂_imag p 0
  simp at h
  exact h.symm

/-- **Proposition (resultant criterion), common-root form.** If `Q(0) ≠ 0`, then `Q` has a zero on
the imaginary axis iff `A` and `B` have a common root `t > 0`. -/
theorem exists_imag_zero_iff (p : ℝ[X]) (h0 : p.coeff 0 ≠ 0) :
    (∃ z : ℂ, z.re = 0 ∧ p.eval₂ (algebraMap ℝ ℂ) z = 0) ↔
      ∃ t : ℝ, 0 < t ∧ (evenPart p).eval t = 0 ∧ (oddPart p).eval t = 0 := by
  constructor
  · rintro ⟨z, hre, hz⟩
    have hz' : z = I * (z.im : ℂ) := by apply Complex.ext <;> simp [hre]
    rw [hz', eval₂_imag_eq_zero_iff] at hz
    obtain ⟨hA, hB⟩ := hz
    have hy : z.im ≠ 0 := by
      intro hy
      rw [hy] at hA
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hA
      exact h0 (by rw [← evenPart_eval_zero]; exact hA)
    refine ⟨z.im ^ 2, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hy)), hA, ?_⟩
    exact (mul_eq_zero.mp hB).resolve_left hy
  · rintro ⟨t, ht, hA, hB⟩
    refine ⟨I * (Real.sqrt t : ℝ), by simp, ?_⟩
    rw [eval₂_imag_eq_zero_iff, Real.sq_sqrt ht.le]
    exact ⟨hA, by rw [hB, mul_zero]⟩

theorem evenPart_ne_zero (p : ℝ[X]) (h0 : p.coeff 0 ≠ 0) : evenPart p ≠ 0 := by
  intro h
  apply h0
  rw [← evenPart_eval_zero, h]
  simp

/-- A common root of `A` and `B` makes the resultant vanish (the necessary half of the criterion). -/
theorem resultant_eq_zero_of_common_root (p : ℝ[X]) (h0 : p.coeff 0 ≠ 0) (t : ℝ)
    (hA : (evenPart p).eval t = 0) (hB : (oddPart p).eval t = 0) :
    Polynomial.resultant (evenPart p) (oddPart p) = 0 := by
  rw [Polynomial.resultant_eq_zero_iff]
  refine ⟨Or.inl (evenPart_ne_zero p h0), ?_⟩
  rintro ⟨u, v, huv⟩
  have := congrArg (Polynomial.eval t) huv
  simp [hA, hB] at this

/-- Over `ℝ[t]` the resultant vanishes iff `A` and `B` are not coprime (i.e. share a nonconstant
factor, possibly with only complex or non-positive roots). -/
theorem resultant_eq_zero_iff_not_isCoprime (p : ℝ[X]) (h0 : p.coeff 0 ≠ 0) :
    Polynomial.resultant (evenPart p) (oddPart p) = 0 ↔ ¬ IsCoprime (evenPart p) (oddPart p) := by
  rw [Polynomial.resultant_eq_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨Or.inl (evenPart_ne_zero p h0), h⟩⟩

/-- **Proposition (resultant criterion), full form**: an imaginary-axis zero forces the resultant
to vanish. -/
theorem resultant_eq_zero_of_imag_zero (p : ℝ[X]) (h0 : p.coeff 0 ≠ 0)
    (h : ∃ z : ℂ, z.re = 0 ∧ p.eval₂ (algebraMap ℝ ℂ) z = 0) :
    Polynomial.resultant (evenPart p) (oddPart p) = 0 := by
  obtain ⟨t, -, hA, hB⟩ := (exists_imag_zero_iff p h0).1 h
  exact resultant_eq_zero_of_common_root p h0 t hA hB

/-! ### Part B: the transfer matrices over `ℝ[X]` -/

/-- Number of occupied sites `|s|` of a column state. -/
def dg (s : Fin 4) : ℕ := (if bit0 s then 1 else 0) + (if bit1 s then 1 else 0)

/-- Column weight as a real polynomial in `ζ`. -/
noncomputable def wP (a : ℝ) (s : Fin 4) : ℝ[X] :=
  C (a ^ (2 * (if bit0 s ≠ bit1 s then 1 else 0))) * X ^ dg s

/-- Column coupling as a constant polynomial. -/
noncomputable def MP (a : ℝ) (s t : Fin 4) : ℝ[X] :=
  C (a ^ ((if bit0 s ≠ bit0 t then 1 else 0) + (if bit1 s ≠ bit1 t then 1 else 0)))

noncomputable def TP (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ[X] :=
  Matrix.diagonal (wP a) * Matrix.of (MP a)

/-- Real polynomial with `Qleft (a:ℂ) ζ L = (QleftP a L).eval₂ _ ζ`. -/
noncomputable def QleftP (a : ℝ) (L : ℕ) : ℝ[X] :=
  ((TP a) ^ (L - 1) *ᵥ (Matrix.diagonal (wP a) *ᵥ fun _ => (1 : ℝ[X]))) 0

noncomputable def QbothP (a : ℝ) (L : ℕ) : ℝ[X] :=
  ((TP a) ^ (L - 1) *ᵥ (Matrix.diagonal (wP a) *ᵥ Pi.single 0 (1 : ℝ[X]))) 0

noncomputable def QfreeP (a : ℝ) (L : ℕ) : ℝ[X] :=
  ∑ s, ((TP a) ^ (L - 1) *ᵥ (Matrix.diagonal (wP a) *ᵥ fun _ => (1 : ℝ[X]))) s

/-- Free-end polynomial `Q^free_L = 𝟙ᵀ T^(L-1) diag(w) 𝟙` over `ℂ`. -/
noncomputable def Qfree (a ζ : ℂ) (L : ℕ) : ℂ :=
  ∑ s, ((T a ζ) ^ (L - 1) *ᵥ (Matrix.diagonal (colWeight a ζ) *ᵥ fun _ => (1 : ℂ))) s

/-- Evaluation of `ℝ[X]` at `ζ ∈ ℂ` as a ring homomorphism. -/
noncomputable def evalHom (ζ : ℂ) : ℝ[X] →+* ℂ := Polynomial.eval₂RingHom (algebraMap ℝ ℂ) ζ

theorem evalHom_apply (ζ : ℂ) (p : ℝ[X]) : evalHom ζ p = p.eval₂ (algebraMap ℝ ℂ) ζ := rfl

theorem evalHom_wP (a : ℝ) (ζ : ℂ) (s : Fin 4) :
    evalHom ζ (wP a s) = colWeight (a : ℂ) ζ s := by
  simp only [evalHom_apply, wP, dg, colWeight, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
    map_pow, Complex.coe_algebraMap]
  ring

theorem evalHom_MP (a : ℝ) (ζ : ℂ) (s t : Fin 4) :
    evalHom ζ (MP a s t) = colCoupling (a : ℂ) s t := by
  simp only [evalHom_apply, MP, colCoupling, eval₂_C, map_pow, Complex.coe_algebraMap]

theorem TP_apply (a : ℝ) (s t : Fin 4) : TP a s t = wP a s * MP a s t := by
  simp [TP, Matrix.diagonal_mul]

theorem T_apply (a ζ : ℂ) (s t : Fin 4) : T a ζ s t = colWeight a ζ s * colCoupling a s t := by
  simp [T, Matrix.diagonal_mul]

theorem map_TP (a : ℝ) (ζ : ℂ) : (evalHom ζ).mapMatrix (TP a) = T (a : ℂ) ζ := by
  ext s t
  simp [RingHom.mapMatrix_apply, TP_apply, T_apply, evalHom_wP, evalHom_MP]

theorem evalHom_pow_mulVec (a : ℝ) (ζ : ℂ) (n : ℕ) (v : Fin 4 → ℝ[X]) (s : Fin 4) :
    evalHom ζ (((TP a) ^ n *ᵥ v) s) =
      ((T (a : ℂ) ζ) ^ n *ᵥ (fun t => evalHom ζ (v t))) s := by
  have h := RingHom.map_mulVec (evalHom ζ) ((TP a) ^ n) v s
  have hp : ((TP a) ^ n).map (evalHom ζ) = (T (a : ℂ) ζ) ^ n := by
    rw [← map_TP, ← map_pow]
    rfl
  rw [hp] at h
  exact h

theorem Qleft_eq_eval₂ (a : ℝ) (ζ : ℂ) (L : ℕ) :
    Qleft (a : ℂ) ζ L = (QleftP a L).eval₂ (algebraMap ℝ ℂ) ζ := by
  have h := evalHom_pow_mulVec a ζ (L - 1) (Matrix.diagonal (wP a) *ᵥ fun _ => (1 : ℝ[X])) 0
  have hv : (fun t => evalHom ζ ((Matrix.diagonal (wP a) *ᵥ fun _ => (1 : ℝ[X])) t)) =
      Matrix.diagonal (colWeight (a : ℂ) ζ) *ᵥ fun _ => (1 : ℂ) := by
    funext t
    simp [Matrix.mulVec_diagonal, evalHom_wP]
  rw [hv] at h
  exact h.symm

theorem Qboth_eq_eval₂ (a : ℝ) (ζ : ℂ) (L : ℕ) :
    Qboth (a : ℂ) ζ L = (QbothP a L).eval₂ (algebraMap ℝ ℂ) ζ := by
  have h := evalHom_pow_mulVec a ζ (L - 1) (Matrix.diagonal (wP a) *ᵥ Pi.single 0 (1 : ℝ[X])) 0
  have hv : (fun t => evalHom ζ ((Matrix.diagonal (wP a) *ᵥ Pi.single 0 (1 : ℝ[X])) t)) =
      Matrix.diagonal (colWeight (a : ℂ) ζ) *ᵥ Pi.single 0 (1 : ℂ) := by
    funext t
    by_cases ht : t = 0 <;> simp [ht, Matrix.mulVec_diagonal, evalHom_wP, Pi.single_apply]
  rw [hv] at h
  exact h.symm

theorem Qfree_eq_eval₂ (a : ℝ) (ζ : ℂ) (L : ℕ) :
    Qfree (a : ℂ) ζ L = (QfreeP a L).eval₂ (algebraMap ℝ ℂ) ζ := by
  have hv : (fun t => evalHom ζ ((Matrix.diagonal (wP a) *ᵥ fun _ => (1 : ℝ[X])) t)) =
      Matrix.diagonal (colWeight (a : ℂ) ζ) *ᵥ fun _ => (1 : ℂ) := by
    funext t
    simp [Matrix.mulVec_diagonal, evalHom_wP]
  have h : ∀ s, evalHom ζ (((TP a) ^ (L - 1) *ᵥ (Matrix.diagonal (wP a) *ᵥ fun _ => (1 : ℝ[X]))) s)
      = ((T (a : ℂ) ζ) ^ (L - 1) *ᵥ (Matrix.diagonal (colWeight (a : ℂ) ζ) *ᵥ fun _ => (1 : ℂ))) s := by
    intro s
    have := evalHom_pow_mulVec a ζ (L - 1) (Matrix.diagonal (wP a) *ᵥ fun _ => (1 : ℝ[X])) s
    rw [hv] at this
    exact this
  have : (QfreeP a L).eval₂ (algebraMap ℝ ℂ) ζ = evalHom ζ (QfreeP a L) := rfl
  rw [this, QfreeP, map_sum]
  simp only [h]
  rfl

/-! ### Part C: `Q(0) = 1` -/

theorem colWeight_zero (a : ℂ) (s : Fin 4) : colWeight a 0 s = if s = 0 then 1 else 0 := by
  fin_cases s <;> simp [colWeight, bit0, bit1]

theorem T_zero_single (a : ℂ) : T a 0 *ᵥ Pi.single 0 (1 : ℂ) = Pi.single 0 1 := by
  funext s
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply, T_apply,
    colWeight_zero]
  fin_cases s <;> simp [colCoupling, bit0, bit1]

theorem T_zero_pow_single (a : ℂ) (k : ℕ) : (T a 0) ^ k *ᵥ Pi.single 0 (1 : ℂ) = Pi.single 0 1 := by
  induction k with
  | zero => rw [pow_zero, Matrix.one_mulVec]
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, T_zero_single]

theorem diag_zero_single (a : ℂ) :
    Matrix.diagonal (colWeight a 0) *ᵥ Pi.single 0 (1 : ℂ) = Pi.single 0 1 := by
  funext s
  by_cases hs : s = 0 <;> simp [hs, Matrix.mulVec_diagonal, colWeight_zero, Pi.single_apply]

theorem diag_zero_one (a : ℂ) :
    Matrix.diagonal (colWeight a 0) *ᵥ (fun _ => (1 : ℂ)) = Pi.single 0 1 := by
  funext s
  by_cases hs : s = 0 <;> simp [hs, Matrix.mulVec_diagonal, colWeight_zero, Pi.single_apply]

theorem Qleft_zero (a : ℂ) (L : ℕ) : Qleft a 0 L = 1 := by
  unfold Qleft
  rw [diag_zero_one, T_zero_pow_single]
  simp

theorem Qboth_zero (a : ℂ) (L : ℕ) : Qboth a 0 L = 1 := by
  unfold Qboth
  rw [diag_zero_single, T_zero_pow_single]
  simp

theorem Qfree_zero (a : ℂ) (L : ℕ) : Qfree a 0 L = 1 := by
  unfold Qfree
  rw [diag_zero_one, T_zero_pow_single]
  simp [Pi.single_apply]

theorem QleftP_coeff_zero (a : ℝ) (L : ℕ) : (QleftP a L).coeff 0 = 1 := by
  have h := Qleft_eq_eval₂ a 0 L
  rw [Qleft_zero, Polynomial.eval₂_at_zero] at h
  have h2 := h.symm
  simp only [Complex.coe_algebraMap] at h2
  exact_mod_cast h2

theorem QbothP_coeff_zero (a : ℝ) (L : ℕ) : (QbothP a L).coeff 0 = 1 := by
  have h := Qboth_eq_eval₂ a 0 L
  rw [Qboth_zero, Polynomial.eval₂_at_zero] at h
  have h2 := h.symm
  simp only [Complex.coe_algebraMap] at h2
  exact_mod_cast h2

theorem QfreeP_coeff_zero (a : ℝ) (L : ℕ) : (QfreeP a L).coeff 0 = 1 := by
  have h := Qfree_eq_eval₂ a 0 L
  rw [Qfree_zero, Polynomial.eval₂_at_zero] at h
  have h2 := h.symm
  simp only [Complex.coe_algebraMap] at h2
  exact_mod_cast h2

/-! ### Part D: `Q_1(ζ) = (1+ζ)^N` -/

theorem T_one_mulVec (ζ : ℂ) (v : Fin 4 → ℂ) (s : Fin 4) :
    (T 1 ζ *ᵥ v) s = colWeight 1 ζ s * ∑ t, v t := by
  simp only [Matrix.mulVec, dotProduct, T_apply, colCoupling, one_pow, mul_one]
  rw [Finset.mul_sum]

theorem colWeight_sum_one (ζ : ℂ) : ∑ s, colWeight 1 ζ s = (1 + ζ) ^ 2 := by
  simp [Fin.sum_univ_four, colWeight, bit0, bit1]
  ring

theorem T_one_pow_mulVec (ζ : ℂ) (v : Fin 4 → ℂ) (k : ℕ) (s : Fin 4) :
    ((T 1 ζ) ^ (k + 1) *ᵥ v) s = colWeight 1 ζ s * (((1 + ζ) ^ 2) ^ k * ∑ t, v t) := by
  induction k generalizing s with
  | zero => simp [T_one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, T_one_mulVec]
    simp only [ih]
    rw [← Finset.sum_mul, colWeight_sum_one]
    ring

theorem colWeight_one_zero (ζ : ℂ) : colWeight 1 ζ 0 = 1 := by
  simp [colWeight, bit0, bit1]

/-- `Q^left_1(ζ) = (1+ζ)^{2(L-1)}` (`lem:facts` (iv)). -/
theorem Qleft_one (ζ : ℂ) (L : ℕ) (hL : 2 ≤ L) : Qleft 1 ζ L = (1 + ζ) ^ (2 * (L - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  have h := T_one_pow_mulVec ζ (Matrix.diagonal (colWeight 1 ζ) *ᵥ fun _ => (1 : ℂ)) k 0
  have hs : ∑ t, (Matrix.diagonal (colWeight 1 ζ) *ᵥ fun _ => (1 : ℂ)) t = (1 + ζ) ^ 2 := by
    simp [Matrix.mulVec_diagonal, colWeight_sum_one]
  rw [hs, colWeight_one_zero] at h
  simp only [Qleft, show k + 2 - 1 = k + 1 by omega]
  rw [h]
  rw [pow_mul, pow_succ]
  ring

/-- `Q^both_1(ζ) = (1+ζ)^{2(L-2)}`. -/
theorem Qboth_one (ζ : ℂ) (L : ℕ) (hL : 2 ≤ L) : Qboth 1 ζ L = (1 + ζ) ^ (2 * (L - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  have h := T_one_pow_mulVec ζ (Matrix.diagonal (colWeight 1 ζ) *ᵥ Pi.single 0 (1 : ℂ)) k 0
  have hs : ∑ t, (Matrix.diagonal (colWeight 1 ζ) *ᵥ Pi.single 0 (1 : ℂ)) t = 1 := by
    simp [Matrix.mulVec_diagonal, Pi.single_apply, colWeight_one_zero]
  rw [hs, colWeight_one_zero] at h
  simp only [Qboth, show k + 2 - 1 = k + 1 by omega]
  rw [h]
  rw [show 2 * (k + 2 - 2) = 2 * k by omega, pow_mul]
  ring

/-- `Q^free_1(ζ) = (1+ζ)^{2L}`. -/
theorem Qfree_one (ζ : ℂ) (L : ℕ) (hL : 2 ≤ L) : Qfree 1 ζ L = (1 + ζ) ^ (2 * L) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  have h := fun s => T_one_pow_mulVec ζ (Matrix.diagonal (colWeight 1 ζ) *ᵥ fun _ => (1 : ℂ)) k s
  have hs : ∑ t, (Matrix.diagonal (colWeight 1 ζ) *ᵥ fun _ => (1 : ℂ)) t = (1 + ζ) ^ 2 := by
    simp [Matrix.mulVec_diagonal, colWeight_sum_one]
  simp only [hs] at h
  simp only [Qfree, show k + 2 - 1 = k + 1 by omega]
  simp only [h]
  rw [← Finset.sum_mul, colWeight_sum_one, show 2 * (k + 2) = 2 * (k + 2) from rfl, pow_mul,
    pow_succ, pow_succ]
  ring

/-! ### Part E: degree and leading coefficient -/

theorem dg_le_two : ∀ s : Fin 4, dg s ≤ 2 := by decide
theorem dg_le_one : ∀ s : Fin 4, s ≠ 3 → dg s ≤ 1 := by decide
theorem dg_three : dg 3 = 2 := by decide
theorem dg_zero : dg 0 = 0 := by decide

theorem natDegree_term_le (x : ℝ) (k : ℕ) (p : ℝ[X]) :
    (C x * (X ^ k * p)).natDegree ≤ k + p.natDegree :=
  (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le k) le_rfl))

/-- One transfer step: degree bound and top coefficient. -/
theorem step (a : ℝ) (c : ℕ) (v : Fin 4 → ℝ[X]) (hv : ∀ t, (v t).natDegree ≤ dg t + c)
    (s : Fin 4) :
    ((TP a *ᵥ v) s).natDegree ≤ dg s + (c + 2) ∧
    ((TP a *ᵥ v) s).coeff (dg s + (c + 2)) =
      a ^ ((2 * (if bit0 s ≠ bit1 s then 1 else 0)) +
        ((if bit0 s ≠ bit0 3 then 1 else 0) + (if bit1 s ≠ bit1 3 then 1 else 0))) *
      (v 3).coeff (c + 2) := by
  have hexp : (TP a *ᵥ v) s = ∑ t, C (a ^ (2 * (if bit0 s ≠ bit1 s then 1 else 0)) *
      a ^ ((if bit0 s ≠ bit0 t then 1 else 0) + (if bit1 s ≠ bit1 t then 1 else 0))) *
      (X ^ dg s * v t) := by
    simp only [Matrix.mulVec, dotProduct, TP_apply, wP, MP, C_mul]
    refine Finset.sum_congr rfl fun t _ => by ring
  refine ⟨?_, ?_⟩
  · rw [hexp]
    refine natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
    refine (natDegree_term_le _ _ _).trans ?_
    have := hv t
    have := dg_le_two t
    omega
  · rw [hexp, finsetSum_coeff]
    have hterm : ∀ (x : ℝ) (t : Fin 4), (C x * (X ^ dg s * v t)).coeff (dg s + (c + 2)) =
        x * (v t).coeff (c + 2) := by
      intro x t
      rw [coeff_C_mul, coeff_X_pow_mul']
      simp
    simp only [hterm]
    have hz : ∀ t, t ≠ 3 → (v t).coeff (c + 2) = 0 := fun t ht =>
      coeff_eq_zero_of_natDegree_lt (by have := hv t; have := dg_le_one t ht; omega)
    rw [Finset.sum_eq_single 3 (fun t _ ht => by rw [hz t ht, mul_zero]) (by simp), ← pow_add]

theorem step_three (a : ℝ) (c : ℕ) (v : Fin 4 → ℝ[X]) (hv : ∀ t, (v t).natDegree ≤ dg t + c) :
    ((TP a *ᵥ v) 3).natDegree ≤ 2 + (c + 2) ∧
    ((TP a *ᵥ v) 3).coeff (2 + (c + 2)) = (v 3).coeff (c + 2) := by
  have h := step a c v hv 3
  have e : (2 * (if bit0 3 ≠ bit1 3 then 1 else 0)) +
      ((if bit0 3 ≠ bit0 3 then 1 else 0) + (if bit1 3 ≠ bit1 3 then 1 else 0)) = 0 := by decide
  rw [e, dg_three] at h
  simpa using h

theorem step_zero (a : ℝ) (c : ℕ) (v : Fin 4 → ℝ[X]) (hv : ∀ t, (v t).natDegree ≤ dg t + c) :
    ((TP a *ᵥ v) 0).natDegree ≤ c + 2 ∧
    ((TP a *ᵥ v) 0).coeff (c + 2) = a ^ 2 * (v 3).coeff (c + 2) := by
  have h := step a c v hv 0
  have e : (2 * (if bit0 0 ≠ bit1 0 then 1 else 0)) +
      ((if bit0 0 ≠ bit0 3 then 1 else 0) + (if bit1 0 ≠ bit1 3 then 1 else 0)) = 2 := by decide
  rw [e, dg_zero] at h
  simpa using h

theorem iter (a : ℝ) (v : Fin 4 → ℝ[X]) (g : ℝ) (hv : ∀ t, (v t).natDegree ≤ dg t)
    (hg : (v 3).coeff 2 = g) (k : ℕ) :
    (∀ s, (((TP a) ^ k *ᵥ v) s).natDegree ≤ dg s + 2 * k) ∧
      (((TP a) ^ k *ᵥ v) 3).coeff (2 * k + 2) = g := by
  induction k with
  | zero => simpa [hg] using hv
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hstep : ∀ s, (((TP a) ^ (k + 1) *ᵥ v) s) = (TP a *ᵥ ((TP a) ^ k *ᵥ v)) s := by
      intro s; rw [pow_succ', Matrix.mulVec_mulVec]
    refine ⟨fun s => ?_, ?_⟩
    · rw [hstep]
      have := (step a (2 * k) _ ih1 s).1
      omega
    · rw [hstep]
      have := (step_three a (2 * k) _ ih1).2
      rw [show 2 * (k + 1) + 2 = 2 + (2 * k + 2) by ring, this, ih2]

theorem lead_aux (a : ℝ) (v : Fin 4 → ℝ[X]) (g : ℝ) (hv : ∀ t, (v t).natDegree ≤ dg t)
    (hg : (v 3).coeff 2 = g) (k : ℕ) (hk : 1 ≤ k) :
    (((TP a) ^ k *ᵥ v) 0).natDegree ≤ 2 * k ∧ (((TP a) ^ k *ᵥ v) 0).coeff (2 * k) = a ^ 2 * g := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hstep : (((TP a) ^ (j + 1) *ᵥ v) 0) = (TP a *ᵥ ((TP a) ^ j *ᵥ v)) 0 := by
    rw [pow_succ', Matrix.mulVec_mulVec]
  obtain ⟨ih1, ih2⟩ := iter a v g hv hg j
  rw [hstep]
  have h := step_zero a (2 * j) _ ih1
  rw [ih2] at h
  refine ⟨by omega, ?_⟩
  rw [show 2 * (j + 1) = 2 * j + 2 by ring]
  exact h.2

theorem wP_natDegree (a : ℝ) (t : Fin 4) : (wP a t).natDegree ≤ dg t :=
  natDegree_C_mul_X_pow_le _ _

theorem wP_three (a : ℝ) : wP a 3 = X ^ 2 := by
  have h1 : a ^ (2 * (if bit0 3 ≠ bit1 3 then 1 else 0)) = 1 := by
    rw [show (2 * (if bit0 3 ≠ bit1 3 then 1 else 0)) = 0 by decide, pow_zero]
  unfold wP
  rw [h1, dg_three]
  simp

theorem wP_zero (a : ℝ) : wP a 0 = 1 := by
  have h1 : a ^ (2 * (if bit0 0 ≠ bit1 0 then 1 else 0)) = 1 := by
    rw [show (2 * (if bit0 0 ≠ bit1 0 then 1 else 0)) = 0 by decide, pow_zero]
  unfold wP
  rw [h1, dg_zero]
  simp

theorem diag_one_eq (a : ℝ) : Matrix.diagonal (wP a) *ᵥ (fun _ => (1 : ℝ[X])) = wP a := by
  funext t; simp [Matrix.mulVec_diagonal]

/-- `lem:facts` (ii), left-fixed: exact degree `2(L-1)` and leading coefficient `a²`. -/
theorem QleftP_lead (a : ℝ) (L : ℕ) (hL : 2 ≤ L) :
    (QleftP a L).natDegree ≤ 2 * (L - 1) ∧ (QleftP a L).coeff (2 * (L - 1)) = a ^ 2 := by
  have h := lead_aux a (wP a) 1 (wP_natDegree a) (by rw [wP_three]; simp) (L - 1) (by omega)
  have hQ : QleftP a L = ((TP a) ^ (L - 1) *ᵥ wP a) 0 := by
    unfold QleftP; rw [diag_one_eq]
  rw [hQ]
  simpa using h

/-- `lem:facts` (ii), free ends: monic of degree `2L`. -/
theorem QfreeP_lead (a : ℝ) (L : ℕ) (hL : 2 ≤ L) :
    (QfreeP a L).natDegree ≤ 2 * L ∧ (QfreeP a L).coeff (2 * L) = 1 := by
  obtain ⟨ih1, ih2⟩ := iter a (wP a) 1 (wP_natDegree a) (by rw [wP_three]; simp) (L - 1)
  unfold QfreeP
  rw [diag_one_eq]
  refine ⟨?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
    have := ih1 s
    have := dg_le_two s
    omega
  · rw [finsetSum_coeff, Finset.sum_eq_single 3]
    · rw [show 2 * L = 2 * (L - 1) + 2 by omega]; exact ih2
    · intro s _ hs
      apply coeff_eq_zero_of_natDegree_lt
      have := ih1 s
      have := dg_le_one s hs
      omega
    · simp

theorem v1_eq (a : ℝ) (t : Fin 4) :
    (TP a *ᵥ (Matrix.diagonal (wP a) *ᵥ Pi.single 0 (1 : ℝ[X]))) t =
      C (a ^ (2 * (if bit0 t ≠ bit1 t then 1 else 0)) *
        a ^ ((if bit0 t ≠ bit0 0 then 1 else 0) + (if bit1 t ≠ bit1 0 then 1 else 0))) *
        X ^ dg t := by
  have hv : Matrix.diagonal (wP a) *ᵥ Pi.single 0 (1 : ℝ[X]) = Pi.single 0 1 := by
    funext s
    by_cases hs : s = 0
    · subst hs; simp [Matrix.mulVec_diagonal, wP_zero]
    · simp [hs, Matrix.mulVec_diagonal, Pi.single_apply]
  rw [hv]
  simp only [Matrix.mulVec, dotProduct, TP_apply, Pi.single_apply, wP, MP, C_mul]
  simp
  ring

/-- `lem:facts` (ii), both-fixed: exact degree `2(L-2)` and leading coefficient `a⁴` (`L ≥ 3`). -/
theorem QbothP_lead (a : ℝ) (L : ℕ) (hL : 3 ≤ L) :
    (QbothP a L).natDegree ≤ 2 * (L - 2) ∧ (QbothP a L).coeff (2 * (L - 2)) = a ^ 4 := by
  set v1 : Fin 4 → ℝ[X] := TP a *ᵥ (Matrix.diagonal (wP a) *ᵥ Pi.single 0 (1 : ℝ[X])) with hv1
  have hdeg : ∀ t, (v1 t).natDegree ≤ dg t := fun t => by
    rw [hv1, v1_eq]; exact natDegree_C_mul_X_pow_le _ _
  have hg : (v1 3).coeff 2 = a ^ 2 := by
    rw [hv1, v1_eq]
    have e1 : (2 * (if bit0 3 ≠ bit1 3 then 1 else 0)) = 0 := by decide
    have e2 : ((if bit0 3 ≠ bit0 0 then 1 else 0) + (if bit1 3 ≠ bit1 0 then 1 else 0)) = 2 := by
      decide
    rw [e1, e2, dg_three, coeff_C_mul, coeff_X_pow]
    simp
  have h := lead_aux a v1 (a ^ 2) hdeg hg (L - 2) (by omega)
  have hQ : QbothP a L = ((TP a) ^ (L - 2) *ᵥ v1) 0 := by
    have hp : (TP a) ^ (L - 1) = (TP a) ^ (L - 2) * TP a := by
      rw [← pow_succ]; congr 1; omega
    rw [QbothP, hp, hv1]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hQ]
  refine ⟨h.1, ?_⟩
  rw [h.2]; ring

/-- `lem:facts` (ii): exact degrees, with `a^m` leading coefficients, all nonvanishing for `a > 0`. -/
theorem QleftP_natDegree (a : ℝ) (ha : 0 < a) (L : ℕ) (hL : 2 ≤ L) :
    (QleftP a L).natDegree = 2 * (L - 1) ∧ (QleftP a L).leadingCoeff = a ^ 2 := by
  obtain ⟨h1, h2⟩ := QleftP_lead a L hL
  have hn : (QleftP a L).natDegree = 2 * (L - 1) :=
    natDegree_eq_of_le_of_coeff_ne_zero h1 (by rw [h2]; positivity)
  exact ⟨hn, by rw [leadingCoeff, hn, h2]⟩

theorem QbothP_natDegree (a : ℝ) (ha : 0 < a) (L : ℕ) (hL : 3 ≤ L) :
    (QbothP a L).natDegree = 2 * (L - 2) ∧ (QbothP a L).leadingCoeff = a ^ 4 := by
  obtain ⟨h1, h2⟩ := QbothP_lead a L hL
  have hn : (QbothP a L).natDegree = 2 * (L - 2) :=
    natDegree_eq_of_le_of_coeff_ne_zero h1 (by rw [h2]; positivity)
  exact ⟨hn, by rw [leadingCoeff, hn, h2]⟩

theorem QfreeP_natDegree (a : ℝ) (L : ℕ) (hL : 2 ≤ L) :
    (QfreeP a L).natDegree = 2 * L ∧ (QfreeP a L).Monic := by
  obtain ⟨h1, h2⟩ := QfreeP_lead a L hL
  have hn : (QfreeP a L).natDegree = 2 * L :=
    natDegree_eq_of_le_of_coeff_ne_zero h1 (by rw [h2]; exact one_ne_zero)
  exact ⟨hn, by rw [Monic, leadingCoeff, hn, h2]⟩

/-! ### Part F: the criterion for the three boundary conditions -/

/-- Couplings `a ∈ (0,1)` at which `Q^left_L` has a zero on the imaginary axis. -/
def SigmaLeft (L : ℕ) : Set ℝ :=
  {a | 0 < a ∧ a < 1 ∧ ∃ z : ℂ, z.re = 0 ∧ Qleft (a : ℂ) z L = 0}

def SigmaBoth (L : ℕ) : Set ℝ :=
  {a | 0 < a ∧ a < 1 ∧ ∃ z : ℂ, z.re = 0 ∧ Qboth (a : ℂ) z L = 0}

def SigmaFree (L : ℕ) : Set ℝ :=
  {a | 0 < a ∧ a < 1 ∧ ∃ z : ℂ, z.re = 0 ∧ Qfree (a : ℂ) z L = 0}

/-- Last crossing `a_f(L) = sup Σ_L` (and `0` if `Σ_L = ∅`, since `sSup ∅ = 0` in `ℝ`). -/
noncomputable def aFLeft (L : ℕ) : ℝ := sSup (SigmaLeft L)
noncomputable def aFBoth (L : ℕ) : ℝ := sSup (SigmaBoth L)
noncomputable def aFFree (L : ℕ) : ℝ := sSup (SigmaFree L)

theorem Left_imag_zero_iff (a : ℝ) (L : ℕ) :
    (∃ z : ℂ, z.re = 0 ∧ Qleft (a : ℂ) z L = 0) ↔
      ∃ t : ℝ, 0 < t ∧ (evenPart (QleftP a L)).eval t = 0 ∧ (oddPart (QleftP a L)).eval t = 0 := by
  simp only [Qleft_eq_eval₂]
  exact exists_imag_zero_iff _ (by rw [QleftP_coeff_zero]; exact one_ne_zero)

theorem Both_imag_zero_iff (a : ℝ) (L : ℕ) :
    (∃ z : ℂ, z.re = 0 ∧ Qboth (a : ℂ) z L = 0) ↔
      ∃ t : ℝ, 0 < t ∧ (evenPart (QbothP a L)).eval t = 0 ∧ (oddPart (QbothP a L)).eval t = 0 := by
  simp only [Qboth_eq_eval₂]
  exact exists_imag_zero_iff _ (by rw [QbothP_coeff_zero]; exact one_ne_zero)

theorem Free_imag_zero_iff (a : ℝ) (L : ℕ) :
    (∃ z : ℂ, z.re = 0 ∧ Qfree (a : ℂ) z L = 0) ↔
      ∃ t : ℝ, 0 < t ∧ (evenPart (QfreeP a L)).eval t = 0 ∧ (oddPart (QfreeP a L)).eval t = 0 := by
  simp only [Qfree_eq_eval₂]
  exact exists_imag_zero_iff _ (by rw [QfreeP_coeff_zero]; exact one_ne_zero)

/-- The resultant vanishes whenever `Q^left_L` has an imaginary-axis zero. -/
theorem Left_resultant_eq_zero (a : ℝ) (L : ℕ)
    (h : ∃ z : ℂ, z.re = 0 ∧ Qleft (a : ℂ) z L = 0) :
    Polynomial.resultant (evenPart (QleftP a L)) (oddPart (QleftP a L)) = 0 := by
  obtain ⟨t, -, hA, hB⟩ := (Left_imag_zero_iff a L).1 h
  exact resultant_eq_zero_of_common_root _ (by rw [QleftP_coeff_zero]; exact one_ne_zero) t hA hB

theorem Both_resultant_eq_zero (a : ℝ) (L : ℕ)
    (h : ∃ z : ℂ, z.re = 0 ∧ Qboth (a : ℂ) z L = 0) :
    Polynomial.resultant (evenPart (QbothP a L)) (oddPart (QbothP a L)) = 0 := by
  obtain ⟨t, -, hA, hB⟩ := (Both_imag_zero_iff a L).1 h
  exact resultant_eq_zero_of_common_root _ (by rw [QbothP_coeff_zero]; exact one_ne_zero) t hA hB

theorem Free_resultant_eq_zero (a : ℝ) (L : ℕ)
    (h : ∃ z : ℂ, z.re = 0 ∧ Qfree (a : ℂ) z L = 0) :
    Polynomial.resultant (evenPart (QfreeP a L)) (oddPart (QfreeP a L)) = 0 := by
  obtain ⟨t, -, hA, hB⟩ := (Free_imag_zero_iff a L).1 h
  exact resultant_eq_zero_of_common_root _ (by rw [QfreeP_coeff_zero]; exact one_ne_zero) t hA hB

/-- **`prop:resultant`** (left-fixed): `Σ_L` is the set of `a ∈ (0,1)` with
`Res_t(A_a, B_a) = 0` and a common root `t > 0`; hence `a_f = sup` of that set. -/
theorem SigmaLeft_eq (L : ℕ) :
    SigmaLeft L = {a : ℝ | 0 < a ∧ a < 1 ∧
      Polynomial.resultant (evenPart (QleftP a L)) (oddPart (QleftP a L)) = 0 ∧
      ∃ t : ℝ, 0 < t ∧ (evenPart (QleftP a L)).eval t = 0 ∧ (oddPart (QleftP a L)).eval t = 0} := by
  ext a
  constructor
  · rintro ⟨h0, h1, h⟩
    exact ⟨h0, h1, Left_resultant_eq_zero a L h, (Left_imag_zero_iff a L).1 h⟩
  · rintro ⟨h0, h1, -, h⟩
    exact ⟨h0, h1, (Left_imag_zero_iff a L).2 h⟩

theorem SigmaBoth_eq (L : ℕ) :
    SigmaBoth L = {a : ℝ | 0 < a ∧ a < 1 ∧
      Polynomial.resultant (evenPart (QbothP a L)) (oddPart (QbothP a L)) = 0 ∧
      ∃ t : ℝ, 0 < t ∧ (evenPart (QbothP a L)).eval t = 0 ∧ (oddPart (QbothP a L)).eval t = 0} := by
  ext a
  constructor
  · rintro ⟨h0, h1, h⟩
    exact ⟨h0, h1, Both_resultant_eq_zero a L h, (Both_imag_zero_iff a L).1 h⟩
  · rintro ⟨h0, h1, -, h⟩
    exact ⟨h0, h1, (Both_imag_zero_iff a L).2 h⟩

theorem SigmaFree_eq (L : ℕ) :
    SigmaFree L = {a : ℝ | 0 < a ∧ a < 1 ∧
      Polynomial.resultant (evenPart (QfreeP a L)) (oddPart (QfreeP a L)) = 0 ∧
      ∃ t : ℝ, 0 < t ∧ (evenPart (QfreeP a L)).eval t = 0 ∧ (oddPart (QfreeP a L)).eval t = 0} := by
  ext a
  constructor
  · rintro ⟨h0, h1, h⟩
    exact ⟨h0, h1, Free_resultant_eq_zero a L h, (Free_imag_zero_iff a L).1 h⟩
  · rintro ⟨h0, h1, -, h⟩
    exact ⟨h0, h1, (Free_imag_zero_iff a L).2 h⟩

/-! ### Part G: no crossing at the smallest widths (`prop:small`) -/

theorem SigmaLeft_two : SigmaLeft 2 = ∅ := by
  ext a
  simp only [SigmaLeft, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h0, h1, z, hre, hz⟩
  have := (Qleft_two_eq_zero_iff a h0 h1.le z).1 hz
  have hre' : (zetaLeft a 1).re = -a := rfl
  have hre'' : (zetaLeft a (-1)).re = -a := rfl
  rcases this with rfl | rfl <;> linarith

theorem SigmaBoth_three : SigmaBoth 3 = ∅ := by
  ext a
  simp only [SigmaBoth, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h0, h1, z, hre, hz⟩
  have := (Qboth_three_eq_zero_iff a h0 h1.le z).1 hz
  have hre' : (zetaBoth a 1).re = -1 := rfl
  have hre'' : (zetaBoth a (-1)).re = -1 := rfl
  rcases this with rfl | rfl <;> linarith

theorem aFLeft_two : aFLeft 2 = 0 := by simp [aFLeft, SigmaLeft_two]
theorem aFBoth_three : aFBoth 3 = 0 := by simp [aFBoth, SigmaBoth_three]

/-! ### Packaged statement of `lem:facts` -/

/-- **`lem:facts`, left-fixed** (`0 < a ≤ 1`, `L ≥ 2`): (i) `Q(0) = 1`; (ii) degree `2(L-1)` with
leading coefficient `a²`; (iii) real coefficients; (iv) `Q_1 = (1+ζ)^{2(L-1)}`. -/
theorem facts_left (a : ℝ) (ha : 0 < a) (L : ℕ) (hL : 2 ≤ L) :
    (QleftP a L).coeff 0 = 1 ∧ (QleftP a L).natDegree = 2 * (L - 1) ∧
      (QleftP a L).leadingCoeff = a ^ 2 ∧ 0 < (QleftP a L).leadingCoeff ∧
      (∀ ζ : ℂ, Qleft (a : ℂ) ζ L = (QleftP a L).eval₂ (algebraMap ℝ ℂ) ζ) ∧
      (∀ ζ : ℂ, Qleft 1 ζ L = (1 + ζ) ^ (2 * (L - 1))) := by
  obtain ⟨h1, h2⟩ := QleftP_natDegree a ha L hL
  exact ⟨QleftP_coeff_zero a L, h1, h2, by rw [h2]; positivity, fun ζ => Qleft_eq_eval₂ a ζ L,
    fun ζ => Qleft_one ζ L hL⟩

theorem facts_both (a : ℝ) (ha : 0 < a) (L : ℕ) (hL : 3 ≤ L) :
    (QbothP a L).coeff 0 = 1 ∧ (QbothP a L).natDegree = 2 * (L - 2) ∧
      (QbothP a L).leadingCoeff = a ^ 4 ∧ 0 < (QbothP a L).leadingCoeff ∧
      (∀ ζ : ℂ, Qboth (a : ℂ) ζ L = (QbothP a L).eval₂ (algebraMap ℝ ℂ) ζ) ∧
      (∀ ζ : ℂ, Qboth 1 ζ L = (1 + ζ) ^ (2 * (L - 2))) := by
  obtain ⟨h1, h2⟩ := QbothP_natDegree a ha L hL
  exact ⟨QbothP_coeff_zero a L, h1, h2, by rw [h2]; positivity, fun ζ => Qboth_eq_eval₂ a ζ L,
    fun ζ => Qboth_one ζ L (by omega)⟩

theorem facts_free (a : ℝ) (L : ℕ) (hL : 2 ≤ L) :
    (QfreeP a L).coeff 0 = 1 ∧ (QfreeP a L).natDegree = 2 * L ∧ (QfreeP a L).Monic ∧
      (∀ ζ : ℂ, Qfree (a : ℂ) ζ L = (QfreeP a L).eval₂ (algebraMap ℝ ℂ) ζ) ∧
      (∀ ζ : ℂ, Qfree 1 ζ L = (1 + ζ) ^ (2 * L)) := by
  obtain ⟨h1, h2⟩ := QfreeP_natDegree a L hL
  exact ⟨QfreeP_coeff_zero a L, h1, h2, fun ζ => Qfree_eq_eval₂ a ζ L, fun ζ => Qfree_one ζ L hL⟩

end Criterion

end FixedEndCylinder

end SteinGate
