/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Local lemma at the exceptional point: exact algebra

Pure algebra for `LeeYangFixedEndLocalLemma`:

* `disc_id`: the exact polynomial identity
  `Disc(E₁,E₂,E₃)(a, iy) = -(y(1-a²))² (4 octic(a²) + (y-1) R(a², y))`
  (so the discriminant of the cubic at `z = i` is divisible by `octic(a²)`);
* `exists_root_near`: a cubic with a near-root has a root nearby (no Rouché needed);
* `disc_root`: `δ·P'(l₃)² = Disc` for the deflated quadratic discriminant `δ`;
* `decomp`: the three-term exponential decomposition of the order-3 recurrence.
-/
import SteinGate.LeeYang.LeeYangFixedEndUniformDominance
import SteinGate.LeeYang.LeeYangFixedEndKInequality

namespace SteinGate
namespace FixedEndCylinder
namespace LocalAlg

open Complex

/-- discriminant of `x³ - e₁x² + e₂x - e₃`. -/
def discC (e1 e2 e3 : ℂ) : ℂ :=
  e1 ^ 2 * e2 ^ 2 - 4 * e2 ^ 3 - 4 * e1 ^ 3 * e3 - 27 * e3 ^ 2 + 18 * e1 * e2 * e3

/-- the octic over `ℂ` -/
def octC (s : ℂ) : ℂ :=
  s ^ 8 + 2 * s ^ 7 - 2 * s ^ 6 + 26 * s ^ 5 - 48 * s ^ 4 + 30 * s ^ 3 - 2 * s ^ 2 - 2 * s - 1

/-- the cofactor `R(t,y)` in `H(t,y) = 4 octic(t) + (y-1) R(t,y)` -/
def Rp (t y : ℂ) : ℂ := 32*Complex.I*t^6*y^4 + 32*Complex.I*t^6*y^3 - 6*Complex.I*t^4*y^6 - 6*Complex.I*t^4*y^5 + 20*Complex.I*t^4*y^4 + 20*Complex.I*t^4*y^3 - 6*Complex.I*t^4*y^2 - 6*Complex.I*t^4*y + 2*Complex.I*t^3*y^6 + 2*Complex.I*t^3*y^5 + 4*Complex.I*t^3*y^4 + 4*Complex.I*t^3*y^3 + 2*Complex.I*t^3*y^2 + 2*Complex.I*t^3*y - 6*Complex.I*t^2*y^6 - 6*Complex.I*t^2*y^5 - 12*Complex.I*t^2*y^4 - 12*Complex.I*t^2*y^3 - 6*Complex.I*t^2*y^2 - 6*Complex.I*t^2*y + 2*Complex.I*t*y^6 + 2*Complex.I*t*y^5 + 4*Complex.I*t*y^4 + 4*Complex.I*t*y^3 + 2*Complex.I*t*y^2 + 2*Complex.I*t*y + 4*t^8*y^3 + 4*t^8*y^2 + 4*t^8*y + 4*t^8 + 8*t^7*y^3 + 8*t^7*y^2 + 8*t^7*y + 8*t^7 - t^6*y^5 - t^6*y^4 - 7*t^6*y^3 - 7*t^6*y^2 - 8*t^6*y - 8*t^6 - 2*t^5*y^5 - 2*t^5*y^4 + 106*t^5*y^3 + 106*t^5*y^2 + 104*t^5*y + 104*t^5 - 47*t^4*y^5 - 47*t^4*y^4 - 145*t^4*y^3 - 145*t^4*y^2 - 192*t^4*y - 192*t^4 + 28*t^3*y^5 + 28*t^3*y^4 + 92*t^3*y^3 + 92*t^3*y^2 + 120*t^3*y + 120*t^3 + t^2*y^7 + t^2*y^6 - 2*t^2*y^5 - 2*t^2*y^4 - 6*t^2*y^3 - 6*t^2*y^2 - 9*t^2*y - 9*t^2 - 2*t*y^5 - 2*t*y^4 - 6*t*y^3 - 6*t*y^2 - 8*t*y - 8*t - y^5 - y^4 - 3*y^3 - 3*y^2 - 4*y - 4

/-- **Discriminant identity** (exact polynomial identity). -/
theorem disc_id (a y : ℂ) :
    discC (E1 a (I * y)) (E2 a (I * y)) (E3 a (I * y)) =
      -(y * (1 - a ^ 2)) ^ 2 * (4 * octC (a ^ 2) + (y - 1) * Rp (a ^ 2) y) := by
  simp only [discC, E1, E2, E3, octC, Rp]
  linear_combination (Complex.I^8*a^8*y^10 - 2*Complex.I^8*a^6*y^10 + Complex.I^8*a^4*y^10 + 6*Complex.I^7*a^12*y^9 - 14*Complex.I^7*a^10*y^9 + 16*Complex.I^7*a^8*y^9 - 16*Complex.I^7*a^6*y^9 + 10*Complex.I^7*a^4*y^9 - 2*Complex.I^7*a^2*y^9 + Complex.I^6*a^16*y^8 + 44*Complex.I^6*a^12*y^8 - 120*Complex.I^6*a^10*y^8 - Complex.I^6*a^8*y^10 + 106*Complex.I^6*a^8*y^8 + 2*Complex.I^6*a^6*y^10 - 32*Complex.I^6*a^6*y^8 - Complex.I^6*a^4*y^10 + Complex.I^6*y^8 + 32*Complex.I^5*a^16*y^7 - 64*Complex.I^5*a^14*y^7 - 6*Complex.I^5*a^12*y^9 + 58*Complex.I^5*a^12*y^7 + 14*Complex.I^5*a^10*y^9 - 50*Complex.I^5*a^10*y^7 - 16*Complex.I^5*a^8*y^9 + 16*Complex.I^5*a^8*y^7 + 16*Complex.I^5*a^6*y^9 + 16*Complex.I^5*a^6*y^7 - 10*Complex.I^5*a^4*y^9 - 10*Complex.I^5*a^4*y^7 + 2*Complex.I^5*a^2*y^9 + 2*Complex.I^5*a^2*y^7 + 4*Complex.I^4*a^20*y^6 - Complex.I^4*a^16*y^8 - 18*Complex.I^4*a^16*y^6 + 128*Complex.I^4*a^14*y^6 - 44*Complex.I^4*a^12*y^8 - 320*Complex.I^4*a^12*y^6 + 120*Complex.I^4*a^10*y^8 + 368*Complex.I^4*a^10*y^6 + Complex.I^4*a^8*y^10 - 106*Complex.I^4*a^8*y^8 - 230*Complex.I^4*a^8*y^6 - 2*Complex.I^4*a^6*y^10 + 32*Complex.I^4*a^6*y^8 + 68*Complex.I^4*a^6*y^6 + Complex.I^4*a^4*y^10 + 2*Complex.I^4*a^4*y^6 - Complex.I^4*y^8 - 2*Complex.I^4*y^6 - 32*Complex.I^3*a^16*y^7 + 32*Complex.I^3*a^16*y^5 + 64*Complex.I^3*a^14*y^7 - 64*Complex.I^3*a^14*y^5 + 6*Complex.I^3*a^12*y^9 - 58*Complex.I^3*a^12*y^7 + 58*Complex.I^3*a^12*y^5 - 14*Complex.I^3*a^10*y^9 + 50*Complex.I^3*a^10*y^7 - 50*Complex.I^3*a^10*y^5 + 16*Complex.I^3*a^8*y^9 - 16*Complex.I^3*a^8*y^7 + 16*Complex.I^3*a^8*y^5 - 16*Complex.I^3*a^6*y^9 - 16*Complex.I^3*a^6*y^7 + 16*Complex.I^3*a^6*y^5 + 10*Complex.I^3*a^4*y^9 + 10*Complex.I^3*a^4*y^7 - 10*Complex.I^3*a^4*y^5 - 2*Complex.I^3*a^2*y^9 - 2*Complex.I^3*a^2*y^7 + 2*Complex.I^3*a^2*y^5 - 4*Complex.I^2*a^20*y^6 + Complex.I^2*a^16*y^8 + 18*Complex.I^2*a^16*y^6 + Complex.I^2*a^16*y^4 - 128*Complex.I^2*a^14*y^6 + 44*Complex.I^2*a^12*y^8 + 320*Complex.I^2*a^12*y^6 + 44*Complex.I^2*a^12*y^4 - 120*Complex.I^2*a^10*y^8 - 368*Complex.I^2*a^10*y^6 - 120*Complex.I^2*a^10*y^4 - Complex.I^2*a^8*y^10 + 106*Complex.I^2*a^8*y^8 + 230*Complex.I^2*a^8*y^6 + 106*Complex.I^2*a^8*y^4 + 2*Complex.I^2*a^6*y^10 - 32*Complex.I^2*a^6*y^8 - 68*Complex.I^2*a^6*y^6 - 32*Complex.I^2*a^6*y^4 - Complex.I^2*a^4*y^10 - 2*Complex.I^2*a^4*y^6 + Complex.I^2*y^8 + 2*Complex.I^2*y^6 + Complex.I^2*y^4 + 32*Complex.I*a^16*y^7 - 32*Complex.I*a^16*y^5 - 64*Complex.I*a^14*y^7 + 64*Complex.I*a^14*y^5 - 6*Complex.I*a^12*y^9 + 58*Complex.I*a^12*y^7 - 58*Complex.I*a^12*y^5 + 6*Complex.I*a^12*y^3 + 14*Complex.I*a^10*y^9 - 50*Complex.I*a^10*y^7 + 50*Complex.I*a^10*y^5 - 14*Complex.I*a^10*y^3 - 16*Complex.I*a^8*y^9 + 16*Complex.I*a^8*y^7 - 16*Complex.I*a^8*y^5 + 16*Complex.I*a^8*y^3 + 16*Complex.I*a^6*y^9 + 16*Complex.I*a^6*y^7 - 16*Complex.I*a^6*y^5 - 16*Complex.I*a^6*y^3 - 10*Complex.I*a^4*y^9 - 10*Complex.I*a^4*y^7 + 10*Complex.I*a^4*y^5 + 10*Complex.I*a^4*y^3 + 2*Complex.I*a^2*y^9 + 2*Complex.I*a^2*y^7 - 2*Complex.I*a^2*y^5 - 2*Complex.I*a^2*y^3 + 4*a^20*y^6 - a^16*y^8 - 18*a^16*y^6 - a^16*y^4 + 128*a^14*y^6 - 44*a^12*y^8 - 320*a^12*y^6 - 44*a^12*y^4 + 120*a^10*y^8 + 368*a^10*y^6 + 120*a^10*y^4 + a^8*y^10 - 106*a^8*y^8 - 230*a^8*y^6 - 106*a^8*y^4 + a^8*y^2 - 2*a^6*y^10 + 32*a^6*y^8 + 68*a^6*y^6 + 32*a^6*y^4 - 2*a^6*y^2 + a^4*y^10 + 2*a^4*y^6 + a^4*y^2 - y^8 - 2*y^6 - y^4) * Complex.I_sq

lemma cubic_roots (E1 E2 E3 : ℂ) :
    ∃ r1 r2 r3 : ℂ, r1 + r2 + r3 = E1 ∧ r1 * r2 + r1 * r3 + r2 * r3 = E2 ∧
      r1 * r2 * r3 = E3 := by
  have hdeg : 0 < (Polynomial.C (1 : ℂ) * Polynomial.X ^ 3 + Polynomial.C (-E1) * Polynomial.X ^ 2
      + Polynomial.C E2 * Polynomial.X + Polynomial.C (-E3)).degree := by
    rw [Polynomial.degree_cubic one_ne_zero]; norm_num
  obtain ⟨a, ha⟩ := Complex.exists_root hdeg
  have ha' : a ^ 3 - E1 * a ^ 2 + E2 * a - E3 = 0 := by
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at ha
    linear_combination ha
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
    ((a - E1) ^ 2 - 4 * (E2 + a * (a - E1))) (n := 2) (by norm_num)
  refine ⟨a, (-(a - E1) + r) / 2, (-(a - E1) - r) / 2, by ring, ?_, ?_⟩
  · linear_combination (-1 / 4 : ℂ) * hr
  · linear_combination (-a / 4 : ℂ) * hr + ha'

/-- a cubic with an approximate root `x0` has a true root within `3ε/m`. -/
lemma exists_root_near (E1 E2 E3 x0 : ℂ) {ε m : ℝ} (hε : 0 < ε) (hm : 0 < m)
    (hP : ‖x0 ^ 3 - E1 * x0 ^ 2 + E2 * x0 - E3‖ ≤ ε)
    (hP' : m ≤ ‖3 * x0 ^ 2 - 2 * E1 * x0 + E2‖) :
    ∃ l : ℂ, l ^ 3 - E1 * l ^ 2 + E2 * l - E3 = 0 ∧ ‖l - x0‖ ≤ 3 * ε / m := by
  obtain ⟨r1, r2, r3, h1, h2, h3⟩ := cubic_roots E1 E2 E3
  have hPf : x0 ^ 3 - E1 * x0 ^ 2 + E2 * x0 - E3 = (x0 - r1) * (x0 - r2) * (x0 - r3) := by
    rw [← h1, ← h2, ← h3]; ring
  have hPd : 3 * x0 ^ 2 - 2 * E1 * x0 + E2 =
      (x0 - r2) * (x0 - r3) + (x0 - r1) * (x0 - r3) + (x0 - r1) * (x0 - r2) := by
    rw [← h1, ← h2]; ring
  have hroot : ∀ r : ℂ, (r = r1 ∨ r = r2 ∨ r = r3) → r ^ 3 - E1 * r ^ 2 + E2 * r - E3 = 0 := by
    intro r hr
    have : r ^ 3 - E1 * r ^ 2 + E2 * r - E3 = (r - r1) * (r - r2) * (r - r3) := by
      rw [← h1, ← h2, ← h3]; ring
    rw [this]
    rcases hr with rfl | rfl | rfl <;> ring
  by_contra hcon
  push Not at hcon
  set ρ := 3 * ε / m with hρ
  have hρm : ρ * m = 3 * ε := by rw [hρ]; field_simp
  have hρpos : 0 < ρ := by positivity
  have d1 : ρ < ‖x0 - r1‖ := by
    rw [norm_sub_rev]; exact hcon r1 (hroot r1 (Or.inl rfl))
  have d2 : ρ < ‖x0 - r2‖ := by
    rw [norm_sub_rev]; exact hcon r2 (hroot r2 (Or.inr (Or.inl rfl)))
  have d3 : ρ < ‖x0 - r3‖ := by
    rw [norm_sub_rev]; exact hcon r3 (hroot r3 (Or.inr (Or.inr rfl)))
  set n1 := ‖x0 - r1‖
  set n2 := ‖x0 - r2‖
  set n3 := ‖x0 - r3‖
  have hn1 : 0 < n1 := lt_trans hρpos d1
  have hn2 : 0 < n2 := lt_trans hρpos d2
  have hn3 : 0 < n3 := lt_trans hρpos d3
  have hprod : n1 * n2 * n3 ≤ ε := by
    rw [hPf, norm_mul, norm_mul] at hP; exact hP
  have hsum : m ≤ n2 * n3 + n1 * n3 + n1 * n2 := by
    rw [hPd] at hP'
    calc m ≤ _ := hP'
      _ ≤ ‖(x0 - r2) * (x0 - r3)‖ + ‖(x0 - r1) * (x0 - r3)‖ + ‖(x0 - r1) * (x0 - r2)‖ :=
          norm_add₃_le
      _ = _ := by simp only [norm_mul]; rfl
  have e1 : ρ * (n2 * n3) < n1 * (n2 * n3) := mul_lt_mul_of_pos_right d1 (by positivity)
  have e2 : ρ * (n1 * n3) < n2 * (n1 * n3) := mul_lt_mul_of_pos_right d2 (by positivity)
  have e3 : ρ * (n1 * n2) < n3 * (n1 * n2) := mul_lt_mul_of_pos_right d3 (by positivity)
  have : ρ * m ≤ ρ * (n2 * n3 + n1 * n3 + n1 * n2) := mul_le_mul_of_nonneg_left hsum hρpos.le
  nlinarith


lemma disc_root (E1 E2 E3 l : ℂ) (h : l ^ 3 - E1 * l ^ 2 + E2 * l - E3 = 0) :
    ((E1 - l) ^ 2 - 4 * (l ^ 2 - E1 * l + E2)) * (3 * l ^ 2 - 2 * E1 * l + E2) ^ 2 =
      discC E1 E2 E3 := by
  have hE3 : E3 = l * (l ^ 2 - E1 * l + E2) := by linear_combination (-1 : ℂ) * h
  subst hE3
  simp only [discC]; ring

lemma decomp_aux {E1 E2 E3 Sc T0 l1 l2 l3 : ℂ} {u : ℕ → ℂ}
    (hrec : ∀ n, u (n + 3) = E1 * u (n + 2) - E2 * u (n + 1) + E3 * u n)
    (hu0 : u 0 = 1) (hu1 : u 1 = E1 + Sc) (hu2 : u 2 = E1 * u 1 - E2 + T0)
    (hsum : l1 + l2 + l3 = E1) (hpair : l1 * l2 + l1 * l3 + l2 * l3 = E2)
    (hprod : l1 * l2 * l3 = E3) (h12 : l1 ≠ l2) (h13 : l1 ≠ l3) (h23 : l2 ≠ l3) :
    ∃ c1 c2 c3 : ℂ, (∀ n, u n = c1 * l1 ^ n + c2 * l2 ^ n + c3 * l3 ^ n) ∧
      c1 + c2 + c3 = 1 ∧ c1 * l1 + c2 * l2 + c3 * l3 = E1 + Sc ∧
      c3 = (l3 ^ 2 + Sc * l3 + T0) / ((l3 - l1) * (l3 - l2)) := by
  have hrec' : ∀ n, u (n + 3) = (l1 + l2 + l3) * u (n + 2) -
      (l1 * l2 + l1 * l3 + l2 * l3) * u (n + 1) + (l1 * l2 * l3) * u n := by
    intro n; rw [hsum, hpair, hprod]; exact hrec n
  have cf := closed_form hrec' h12 h13 h23
  have hu2' : u 2 = E1 * (E1 + Sc) - E2 + T0 := by rw [hu2, hu1]
  have hA3 : Aq (u 0) (u 1) (u 2) (l1 + l2 + l3) (l1 * l2 + l1 * l3 + l2 * l3) l3 =
      l3 ^ 2 + Sc * l3 + T0 := by
    rw [hsum, hpair]; simp only [Aq, hu0, hu1, hu2']; ring
  rw [hA3] at cf
  refine ⟨_, _, _, cf, ?_, ?_, rfl⟩
  · have h0 := cf 0
    simp only [pow_zero, mul_one] at h0
    exact h0.symm.trans hu0
  · have h1 := cf 1
    simp only [pow_one] at h1
    exact h1.symm.trans hu1

theorem decomp {E1 E2 E3 Sc T0 l3 d : ℂ} {u : ℕ → ℂ}
    (hrec : ∀ n, u (n + 3) = E1 * u (n + 2) - E2 * u (n + 1) + E3 * u n)
    (hu0 : u 0 = 1) (hu1 : u 1 = E1 + Sc) (hu2 : u 2 = E1 * u 1 - E2 + T0)
    (hl3 : l3 ^ 3 - E1 * l3 ^ 2 + E2 * l3 - E3 = 0)
    (hd : d ^ 2 = (E1 - l3) ^ 2 - 4 * (l3 ^ 2 - E1 * l3 + E2)) (hd0 : d ≠ 0)
    (hG : 3 * l3 ^ 2 - 2 * E1 * l3 + E2 ≠ 0) :
    ∃ c1 c2 : ℂ,
      (∀ n, u n = c1 * ((E1 - l3) / 2 + d / 2) ^ n + c2 * ((E1 - l3) / 2 - d / 2) ^ n
          + ((l3 ^ 2 + Sc * l3 + T0) / (3 * l3 ^ 2 - 2 * E1 * l3 + E2)) * l3 ^ n) ∧
      c1 + c2 + (l3 ^ 2 + Sc * l3 + T0) / (3 * l3 ^ 2 - 2 * E1 * l3 + E2) = 1 ∧
      c1 * ((E1 - l3) / 2 + d / 2) + c2 * ((E1 - l3) / 2 - d / 2) +
        (l3 ^ 2 + Sc * l3 + T0) / (3 * l3 ^ 2 - 2 * E1 * l3 + E2) * l3 = E1 + Sc := by
  have hsum : (E1 - l3) / 2 + d / 2 + ((E1 - l3) / 2 - d / 2) + l3 = E1 := by ring
  have hpair : ((E1 - l3) / 2 + d / 2) * ((E1 - l3) / 2 - d / 2) + ((E1 - l3) / 2 + d / 2) * l3
      + ((E1 - l3) / 2 - d / 2) * l3 = E2 := by
    linear_combination (-1 / 4 : ℂ) * hd
  have hprod : ((E1 - l3) / 2 + d / 2) * ((E1 - l3) / 2 - d / 2) * l3 = E3 := by
    linear_combination (-l3 / 4 : ℂ) * hd + hl3
  have hG' : (l3 - ((E1 - l3) / 2 + d / 2)) * (l3 - ((E1 - l3) / 2 - d / 2)) =
      3 * l3 ^ 2 - 2 * E1 * l3 + E2 := by
    linear_combination (-1 / 4 : ℂ) * hd
  have h12 : (E1 - l3) / 2 + d / 2 ≠ (E1 - l3) / 2 - d / 2 := by
    intro h; apply hd0; linear_combination h
  have h13 : (E1 - l3) / 2 + d / 2 ≠ l3 := by
    intro h; apply hG
    rw [← hG', h]; ring
  have h23 : (E1 - l3) / 2 - d / 2 ≠ l3 := by
    intro h; apply hG
    rw [← hG', h]; ring
  obtain ⟨c1, c2, c3, hn, h0, h1, hc3⟩ :=
    decomp_aux hrec hu0 hu1 hu2 hsum hpair hprod h12 h13 h23
  rw [hG'] at hc3
  subst hc3
  exact ⟨c1, c2, hn, h0, h1⟩

lemma sector {δ d : ℂ} (hd : d ^ 2 = δ) (hre : δ.re ≤ ‖δ‖ / 4) :
    ∃ d' : ℂ, d' ^ 2 = δ ∧ 0 ≤ d'.im ∧ 3 * d'.re ^ 2 ≤ 5 * d'.im ^ 2 ∧ ‖d'‖ ^ 2 = ‖δ‖ := by
  have hn : ‖d‖ ^ 2 = ‖δ‖ := by rw [← hd, norm_pow]
  have hre' : δ.re = d.re ^ 2 - d.im ^ 2 := by rw [← hd]; simp [pow_two]
  have hn' : ‖d‖ ^ 2 = d.re ^ 2 + d.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have key : 3 * d.re ^ 2 ≤ 5 * d.im ^ 2 := by
    rw [hre', ← hn, hn'] at hre; nlinarith
  by_cases him : 0 ≤ d.im
  · exact ⟨d, hd, him, key, hn⟩
  · refine ⟨-d, by rw [neg_sq]; exact hd, ?_, ?_, by rw [norm_neg]; exact hn⟩
    · simp; linarith [not_le.1 him]
    · simpa using key

lemma real_aux (g γ Hr Hi h : ℝ) (hγ : |γ| ≤ |g| / 100) (hHr : -(|Hi|) / 10 ≤ Hr)
    (hh : |Hi| ≤ h) :
    -((g ^ 2 - γ ^ 2) * Hr + 2 * g * γ * Hi) ≤ h * (g ^ 2 + γ ^ 2) / 4 := by
  have hγ2 : γ ^ 2 ≤ g ^ 2 / 10000 := by
    have : γ ^ 2 = |γ| ^ 2 := (sq_abs γ).symm
    have h2 : g ^ 2 = |g| ^ 2 := (sq_abs g).symm
    rw [this, h2]
    have := abs_nonneg γ
    nlinarith
  have hB : |2 * g * γ * Hi| ≤ g ^ 2 * h / 50 := by
    have e : |2 * g * γ * Hi| = 2 * |g| * |γ| * |Hi| := by
      rw [abs_mul, abs_mul, abs_mul]; norm_num
    rw [e]
    have : 2 * |g| * |γ| * |Hi| ≤ 2 * |g| * (|g| / 100) * h := by
      have h1 : |g| * |γ| ≤ |g| * (|g| / 100) := mul_le_mul_of_nonneg_left hγ (abs_nonneg g)
      have h2 : |g| * |γ| * |Hi| ≤ |g| * (|g| / 100) * h :=
        mul_le_mul h1 hh (abs_nonneg _) (by positivity)
      nlinarith
    have e2 : |g| * |g| = g ^ 2 := by rw [← sq, sq_abs]
    have e3 : 2 * |g| * (|g| / 100) * h = g ^ 2 * h / 50 := by rw [← e2]; ring
    linarith
  have hA0 : 0 ≤ g ^ 2 - γ ^ 2 := by nlinarith [sq_nonneg g]
  have hAg : g ^ 2 - γ ^ 2 ≤ g ^ 2 := by nlinarith [sq_nonneg γ]
  have hh0 : 0 ≤ h := le_trans (abs_nonneg _) hh
  have hB' := (abs_le.1 hB).2
  have hB'' := (abs_le.1 hB).1
  rcases le_or_gt 0 Hr with hr | hr
  · have : 0 ≤ (g ^ 2 - γ ^ 2) * Hr := mul_nonneg hA0 hr
    nlinarith [sq_nonneg g, sq_nonneg γ]
  · have h1 : -((g ^ 2 - γ ^ 2) * Hr) ≤ (g ^ 2 - γ ^ 2) * (|Hi| / 10) := by
      have : -Hr ≤ |Hi| / 10 := by linarith
      nlinarith
    have h2 : (g ^ 2 - γ ^ 2) * (|Hi| / 10) ≤ g ^ 2 * (h / 10) := by
      have : |Hi| / 10 ≤ h / 10 := by linarith
      calc (g ^ 2 - γ ^ 2) * (|Hi| / 10) ≤ g ^ 2 * (|Hi| / 10) :=
            mul_le_mul_of_nonneg_right hAg (by positivity)
        _ ≤ g ^ 2 * (h / 10) := mul_le_mul_of_nonneg_left this (sq_nonneg g)
    nlinarith [sq_nonneg g, sq_nonneg γ, mul_nonneg hh0 (sq_nonneg g), mul_nonneg hh0 (sq_nonneg γ)]

/-- Direction of `δ = c₀ H / G²`: `Re δ ≤ ‖δ‖/4`. -/
lemma delta_sector {δ G H : ℂ} {c0 : ℝ} (hc0 : c0 < 0) (hδ : δ * G ^ 2 = c0 * H)
    (hGre : G.re < 0) (hGim : |G.im| ≤ |G.re| / 100) (hH : -(|H.im|) / 10 ≤ H.re) (hH0 : H ≠ 0) :
    δ ≠ 0 ∧ δ.re ≤ ‖δ‖ / 4 := by
  refine ⟨?_, ?_⟩
  · intro h; rw [h, zero_mul] at hδ
    have : (c0 : ℂ) * H = 0 := hδ.symm
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hc0.ne (by exact_mod_cast h1)
    · exact hH0 h1
  · set g := G.re with hg
    set γ := G.im with hγ
    set p := δ.re
    set q := δ.im
    have hre := congrArg Complex.re hδ
    have him := congrArg Complex.im hδ
    simp [pow_two] at hre him
    set A := g ^ 2 - γ ^ 2 with hA
    set B := 2 * g * γ with hB
    have e1 : p * A - q * B = c0 * H.re := by rw [hA, hB]; linarith
    have e2 : p * B + q * A = c0 * H.im := by rw [hA, hB]; linarith
    have e3 : p * (g ^ 2 + γ ^ 2) ^ 2 = c0 * (A * H.re + B * H.im) := by
      have : p * (A ^ 2 + B ^ 2) = A * (p * A - q * B) + B * (p * B + q * A) := by ring
      have hN : A ^ 2 + B ^ 2 = (g ^ 2 + γ ^ 2) ^ 2 := by rw [hA, hB]; ring
      rw [← hN, this, e1, e2]; ring
    have hNpos : 0 < g ^ 2 + γ ^ 2 := by nlinarith [sq_pos_of_neg hGre, sq_nonneg γ]
    -- norm identity
    have hnorm : ‖δ‖ * (g ^ 2 + γ ^ 2) = -c0 * ‖H‖ := by
      have := congrArg norm hδ
      rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_neg hc0] at this
      have hG2 : ‖G‖ ^ 2 = g ^ 2 + γ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; rw [hg, hγ]; ring
      rw [hG2] at this; linarith
    have key := real_aux g γ H.re H.im ‖H‖ hGim hH (Complex.abs_im_le_norm H)
    have hN2 : 0 < (g ^ 2 + γ ^ 2) ^ 2 := by positivity
    have hHn : 0 ≤ ‖H‖ := norm_nonneg _
    -- goal
    have : p * (g ^ 2 + γ ^ 2) ^ 2 ≤ ‖δ‖ / 4 * (g ^ 2 + γ ^ 2) ^ 2 := by
      rw [e3]
      have : ‖δ‖ / 4 * (g ^ 2 + γ ^ 2) ^ 2 = (-c0) * (‖H‖ * (g ^ 2 + γ ^ 2) / 4) := by
        have : ‖δ‖ * (g ^ 2 + γ ^ 2) * (g ^ 2 + γ ^ 2) = -c0 * ‖H‖ * (g ^ 2 + γ ^ 2) := by
          rw [hnorm]
        nlinarith
      rw [this]
      nlinarith
    exact le_of_mul_le_mul_right this hN2

lemma normsq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma norm_half (d : ℂ) : ‖d / 2‖ = ‖d‖ / 2 := by
  rw [norm_div]; simp

lemma lt_of_sq_lt {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : A ^ 2 < B ^ 2) : A < B := by
  by_contra hc
  push Not at hc
  nlinarith

/-- The final inequalities, for explicit numerical enclosures of `μ`, `e`, `c₃`, `λ₃` and a
direction `d` in the sector. -/
lemma final_ineq {mu e l3 c3 d : ℂ}
    (hmu_re : |mu.re| ≤ 1 / 1000) (hmu_im : 635 / 1000 ≤ mu.im)
    (he_re : 267 / 1000 ≤ e.re) (he_re' : e.re ≤ 270 / 1000)
    (he_im : 650 / 1000 ≤ e.im) (he_im' : e.im ≤ 653 / 1000)
    (hl3 : ‖l3‖ ≤ 31 / 1000) (hc3 : ‖c3‖ ≤ 1 / 50)
    (hd0 : d ≠ 0) (hdim : 0 ≤ d.im) (hsec : 3 * d.re ^ 2 ≤ 5 * d.im ^ 2) (hdn : ‖d‖ ≤ 1 / 50) :
    ‖mu - d / 2‖ < ‖mu + d / 2‖ ∧ ‖l3‖ ≤ ‖mu + d / 2‖ ∧
      ‖e - d / 2‖ + ‖c3‖ / ‖1 - c3‖ * ‖d‖ < ‖e + d / 2‖ := by
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd0
  have hdsq := normsq_eq d
  set X := d.re with hX
  set Y := d.im with hY
  have hXY : |X| ≤ 13 / 10 * Y := by
    apply abs_le_of_sq_le_sq _ (by linarith)
    nlinarith
  have hYd : ‖d‖ ≤ 17 / 10 * Y := by
    have : ‖d‖ ^ 2 ≤ (17 / 10 * Y) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) (by norm_num)).1 this
  have hYpos : 0 < Y := by linarith
  have hX1 := (abs_le.1 hXY).1
  have hX2 := (abs_le.1 hXY).2
  have hmuim : mu.im ≤ ‖mu‖ := le_trans (le_abs_self _) (Complex.abs_im_le_norm mu)
  have hmX : -(1 / 1000 * (13 / 10 * Y)) ≤ mu.re * X := by
    have h1 : |mu.re * X| ≤ 1 / 1000 * (13 / 10 * Y) := by
      rw [abs_mul]; exact mul_le_mul hmu_re hXY (abs_nonneg _) (by norm_num)
    exact (abs_le.1 h1).1
  have hmY : 635 / 1000 * Y ≤ mu.im * Y := mul_le_mul_of_nonneg_right hmu_im hYpos.le
  refine ⟨?_, ?_, ?_⟩
  · apply lt_of_sq_lt (norm_nonneg _) (norm_nonneg _)
    rw [normsq_eq, normsq_eq]
    simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]
    have : ((mu.re + X / 2) ^ 2 + (mu.im + Y / 2) ^ 2) - ((mu.re - X / 2) ^ 2 + (mu.im - Y / 2) ^ 2)
        = 2 * (mu.re * X + mu.im * Y) := by ring
    linarith
  · have : ‖mu‖ - ‖d / 2‖ ≤ ‖mu + d / 2‖ := by
      have := norm_sub_norm_le mu (-(d / 2))
      rw [norm_neg, sub_neg_eq_add] at this; exact this
    rw [norm_half] at this
    linarith
  · have hκ : ‖c3‖ / ‖1 - c3‖ ≤ 1 / 49 := by
      have h1 : 49 / 50 ≤ ‖1 - c3‖ := by
        have := norm_sub_norm_le (1 : ℂ) c3
        simp at this; linarith
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have hΔ : ‖d‖ / 6 ≤ e.re * X + e.im * Y := by
      have h1 : -(e.re * |X|) ≤ e.re * X := by
        have := neg_abs_le X
        nlinarith
      have h2 : e.re * |X| ≤ 270 / 1000 * (13 / 10 * Y) :=
        mul_le_mul he_re' hXY (abs_nonneg _) (by norm_num)
      have h3 : 650 / 1000 * Y ≤ e.im * Y := mul_le_mul_of_nonneg_right he_im hYpos.le
      linarith
    have heN : ‖e‖ ≤ 71 / 100 := by
      have h1 : e.re ^ 2 ≤ (27 / 100) ^ 2 := by nlinarith
      have h2 : e.im ^ 2 ≤ (653 / 1000) ^ 2 := by nlinarith
      have : ‖e‖ ^ 2 ≤ (71 / 100) ^ 2 := by rw [normsq_eq]; linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
    have hNp : ‖e + d / 2‖ ≤ 72 / 100 := by
      have := norm_add_le e (d / 2); rw [norm_half] at this; linarith
    have hNm : ‖e - d / 2‖ ≤ 72 / 100 := by
      have := norm_sub_le e (d / 2); rw [norm_half] at this; linarith
    have hdiff : ‖e + d / 2‖ ^ 2 - ‖e - d / 2‖ ^ 2 = 2 * (e.re * X + e.im * Y) := by
      rw [normsq_eq, normsq_eq]
      simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im]
      ring
    have hp := norm_nonneg (e + d / 2)
    have hm := norm_nonneg (e - d / 2)
    have hprod : (‖e + d / 2‖ - ‖e - d / 2‖) * (‖e + d / 2‖ + ‖e - d / 2‖) ≥ ‖d‖ / 3 := by
      have : (‖e + d / 2‖ - ‖e - d / 2‖) * (‖e + d / 2‖ + ‖e - d / 2‖)
          = ‖e + d / 2‖ ^ 2 - ‖e - d / 2‖ ^ 2 := by ring
      rw [this, hdiff]; linarith
    have hgp : 0 ≤ ‖e + d / 2‖ - ‖e - d / 2‖ := by
      by_contra h2
      push Not at h2
      have : (‖e + d / 2‖ - ‖e - d / 2‖) * (‖e + d / 2‖ + ‖e - d / 2‖) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h2.le (add_nonneg hp hm)
      linarith
    have hgap : ‖e + d / 2‖ - ‖e - d / 2‖ ≥ ‖d‖ / 5 := by
      by_contra hcon
      push Not at hcon
      have hS : ‖e + d / 2‖ + ‖e - d / 2‖ ≤ 144 / 100 := by linarith
      have h1 := mul_le_mul_of_nonneg_left hS hgp
      linarith
    have h49 : ‖c3‖ / ‖1 - c3‖ * ‖d‖ ≤ 1 / 49 * ‖d‖ := mul_le_mul_of_nonneg_right hκ hdpos.le
    linarith

end LocalAlg
end FixedEndCylinder
end SteinGate
