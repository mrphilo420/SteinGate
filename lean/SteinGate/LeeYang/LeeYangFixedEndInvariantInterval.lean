/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Verified rational interval arithmetic (rectangular complex boxes over `ℚ`)

Prototype infrastructure for a Lean-native checker of the M1 certificate
(`LeeYangFixedEndInvariantChecker`).  `IQ` is a closed rational interval, `CI` a rectangle
`re × im` of such intervals; all operations come with enclosure lemmas (`IQ.Mem`, `CI.Mem`).
-/
import Mathlib

namespace SteinGate
namespace FixedEndCylinder
open Complex

/-- Closed rational interval. -/
structure IQ where
  lo : ℚ
  hi : ℚ

def IQ.Mem (x : ℝ) (i : IQ) : Prop := (i.lo : ℝ) ≤ x ∧ x ≤ (i.hi : ℝ)

namespace IQ

instance : Add IQ := ⟨fun a b => ⟨a.lo + b.lo, a.hi + b.hi⟩⟩
instance : Sub IQ := ⟨fun a b => ⟨a.lo - b.hi, a.hi - b.lo⟩⟩
instance : Neg IQ := ⟨fun a => ⟨-a.hi, -a.lo⟩⟩
instance : Mul IQ := ⟨fun a b =>
  ⟨min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)),
   max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))⟩⟩

lemma mem_add {x y : ℝ} {a b : IQ} (hx : a.Mem x) (hy : b.Mem y) : (a + b).Mem (x + y) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  constructor
  · show ((a.lo + b.lo : ℚ) : ℝ) ≤ x + y
    push_cast; linarith
  · show x + y ≤ ((a.hi + b.hi : ℚ) : ℝ)
    push_cast; linarith

lemma mem_sub {x y : ℝ} {a b : IQ} (hx : a.Mem x) (hy : b.Mem y) : (a - b).Mem (x - y) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  constructor
  · show ((a.lo - b.hi : ℚ) : ℝ) ≤ x - y
    push_cast; linarith
  · show x - y ≤ ((a.hi - b.lo : ℚ) : ℝ)
    push_cast; linarith

lemma mem_neg {x : ℝ} {a : IQ} (hx : a.Mem x) : (-a).Mem (-x) := by
  obtain ⟨h1, h2⟩ := hx
  constructor
  · show ((-a.hi : ℚ) : ℝ) ≤ -x
    push_cast; linarith
  · show -x ≤ ((-a.lo : ℚ) : ℝ)
    push_cast; linarith

lemma mul_ge4 {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    a * c ≤ x * y ∨ a * d ≤ x * y ∨ b * c ≤ x * y ∨ b * d ≤ x * y := by
  rcases le_total 0 y with hy | hy
  · rcases le_total 0 a with ha | ha
    · left; nlinarith
    · right; left; nlinarith
  · rcases le_total 0 b with hb | hb
    · right; right; left; nlinarith
    · right; right; right; nlinarith

lemma mul_le4 {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    x * y ≤ a * c ∨ x * y ≤ a * d ∨ x * y ≤ b * c ∨ x * y ≤ b * d := by
  rcases le_total 0 y with hy | hy
  · rcases le_total 0 b with hb | hb
    · right; right; right; nlinarith
    · right; right; left; nlinarith
  · rcases le_total 0 a with ha | ha
    · right; left; nlinarith
    · left; nlinarith

lemma mem_mul {x y : ℝ} {a b : IQ} (hx : a.Mem x) (hy : b.Mem y) : (a * b).Mem (x * y) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  constructor
  · show ((min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) : ℚ) : ℝ) ≤ x * y
    simp only [Rat.cast_min, Rat.cast_mul, min_le_iff]
    rcases mul_ge4 h1 h2 h3 h4 with h | h | h | h <;> simp [h]
  · show x * y ≤ ((max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) : ℚ) : ℝ)
    simp only [Rat.cast_max, Rat.cast_mul, le_max_iff]
    rcases mul_le4 h1 h2 h3 h4 with h | h | h | h <;> simp [h]

/-- upper bound of `|x|` on the interval -/
def mx (i : IQ) : ℚ := max |i.lo| |i.hi|
/-- lower bound of `|x|` on the interval -/
def mig (i : IQ) : ℚ := if 0 < i.lo then i.lo else if i.hi < 0 then -i.hi else 0

lemma sq_le_mx {x : ℝ} {i : IQ} (h : i.Mem x) : x ^ 2 ≤ (mx i : ℝ) ^ 2 := by
  obtain ⟨h1, h2⟩ := h
  have e : (mx i : ℝ) = max |(i.lo : ℝ)| |(i.hi : ℝ)| := by
    simp [mx, Rat.cast_max, Rat.cast_abs]
  have a1 : |(i.lo : ℝ)| ≤ (mx i : ℝ) := by rw [e]; exact le_max_left _ _
  have a2 : |(i.hi : ℝ)| ≤ (mx i : ℝ) := by rw [e]; exact le_max_right _ _
  have b1 := neg_abs_le (i.lo : ℝ)
  have b2 := le_abs_self (i.hi : ℝ)
  nlinarith [abs_nonneg (i.lo : ℝ)]

lemma mig_sq_le {x : ℝ} {i : IQ} (h : i.Mem x) : (mig i : ℝ) ^ 2 ≤ x ^ 2 := by
  obtain ⟨h1, h2⟩ := h
  unfold mig
  split_ifs with p q
  · have : (0 : ℝ) < i.lo := by exact_mod_cast p
    nlinarith
  · have : (i.hi : ℝ) < 0 := by exact_mod_cast q
    push_cast
    nlinarith
  · simp; positivity

end IQ

/-- Rectangle in `ℂ` with rational interval sides. -/
structure CI where
  re : IQ
  im : IQ

def CI.Mem (z : ℂ) (i : CI) : Prop := i.re.Mem z.re ∧ i.im.Mem z.im

namespace CI

instance : Add CI := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Sub CI := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Neg CI := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Mul CI := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : One CI := ⟨⟨⟨1, 1⟩, ⟨0, 0⟩⟩⟩

def cpow (a : CI) : ℕ → CI
  | 0 => 1
  | n + 1 => cpow a n * a
instance : HPow CI ℕ CI := ⟨cpow⟩

/-- point box -/
def pt (x y : ℚ) : CI := ⟨⟨x, x⟩, ⟨y, y⟩⟩

lemma mem_add {z w : ℂ} {a b : CI} (hz : a.Mem z) (hw : b.Mem w) : (a + b).Mem (z + w) :=
  ⟨IQ.mem_add hz.1 hw.1, IQ.mem_add hz.2 hw.2⟩
lemma mem_sub {z w : ℂ} {a b : CI} (hz : a.Mem z) (hw : b.Mem w) : (a - b).Mem (z - w) :=
  ⟨IQ.mem_sub hz.1 hw.1, IQ.mem_sub hz.2 hw.2⟩
lemma mem_neg {z : ℂ} {a : CI} (hz : a.Mem z) : (-a).Mem (-z) :=
  ⟨IQ.mem_neg hz.1, IQ.mem_neg hz.2⟩
lemma mem_mul {z w : ℂ} {a b : CI} (hz : a.Mem z) (hw : b.Mem w) : (a * b).Mem (z * w) :=
  ⟨IQ.mem_sub (IQ.mem_mul hz.1 hw.1) (IQ.mem_mul hz.2 hw.2),
   IQ.mem_add (IQ.mem_mul hz.1 hw.2) (IQ.mem_mul hz.2 hw.1)⟩
lemma mem_one : (1 : CI).Mem 1 := by
  have h : (1 : CI) = ⟨⟨1, 1⟩, ⟨0, 0⟩⟩ := rfl
  rw [h]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp
lemma mem_pow {z : ℂ} {a : CI} (hz : a.Mem z) (n : ℕ) : (a ^ n).Mem (z ^ n) := by
  induction n with
  | zero =>
    have h : a ^ 0 = 1 := rfl
    rw [h, pow_zero]; exact mem_one
  | succ k ih => rw [pow_succ]; exact mem_mul ih hz
lemma mem_pt {z : ℂ} {x y : ℚ} (h1 : z.re = x) (h2 : z.im = y) : (pt x y).Mem z := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [pt, h1, h2]

/-- squared-norm upper bound -/
def nsqUp (a : CI) : ℚ := a.re.mx ^ 2 + a.im.mx ^ 2
/-- squared-norm lower bound -/
def nsqLow (a : CI) : ℚ := a.re.mig ^ 2 + a.im.mig ^ 2

lemma norm_sq_le {z : ℂ} {a : CI} (h : a.Mem z) : ‖z‖ ^ 2 ≤ (nsqUp a : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have := IQ.sq_le_mx h.1; have := IQ.sq_le_mx h.2
  push_cast [nsqUp]; nlinarith

lemma le_norm_sq {z : ℂ} {a : CI} (h : a.Mem z) : (nsqLow a : ℝ) ≤ ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have := IQ.mig_sq_le h.1; have := IQ.mig_sq_le h.2
  push_cast [nsqLow]; nlinarith

end CI

/-- Solves goals `CI.Mem (expr) (expr')` with the same syntactic shape. -/
macro "cmem" : tactic =>
  `(tactic| repeat' first
    | assumption
    | apply CI.mem_add | apply CI.mem_sub | apply CI.mem_mul | apply CI.mem_neg
    | apply CI.mem_one | apply CI.mem_pow)

end FixedEndCylinder
end SteinGate
