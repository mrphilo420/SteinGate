/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Fixed-scale interval arithmetic for the Gaussian Taylor enclosure

Ledger item 12.21c, stage 6.  `norm_num` evaluation of `taylorJQ 48 r` is not
viable (it times out even at `N = 8`).  This module supplies the replacement:
a fixed-scale interval layer at `D = 10^40` whose operations are integer
additions/multiplications and one division each, and a term-recurrence
evaluation of `taylorJQ`.

## Contents

- `Fix`: an interval `[lo/D, hi/D]` as a pair of integers.
- `FSound x v`: `lo/D ≤ v ≤ hi/D` in `ℚ`.
- `Fadd`, `Fneg`, `Fscale` with outward rounding and their soundness lemmas.
- `taylorRec`: the term recurrence
  `t_{m+1} = -t_m · r²(2m+1)/(2(m+1)(2m+3))`, `S_{m+1} = S_m + t_m`,
  in `ℚ`, and `taylorRec_eq : taylorRec N r = taylorJQ N r`.
- `taylorInterval`: the same recurrence in `Fix`, and
  `taylorInterval_sound : FSound (taylorInterval N p q) (taylorJQ N (p/q))`.

## Roadmap

- ✔ `Fix`, `FSound`, `Fadd`, `Fneg`, `Fscale` + soundness.
- ✔ `taylorRec`, `taylorRec_eq`.
- ✔ `taylorInterval`, `taylorInterval_sound`.
- ⏳ §7 term-0 demo at the 65 boundaries.
-/
import SteinGate.Numerics.GaussianTailPiecewise

open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal Topology

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace SteinGate

/-! ## §6.1 The fixed-scale interval layer -/

/-- The scale `D = 10^40`. -/
def fixD : ℤ := 10 ^ 40

theorem fixD_pos : 0 < fixD := by norm_num [fixD]

/-- An interval `[lo/D, hi/D]` at scale `fixD`. -/
structure Fix where
  lo : ℤ
  hi : ℤ

/-- `⌈a/b⌉` for `0 < b`. -/
def ceilDivZ (a b : ℤ) : ℤ := (a + b - 1) / b

/-- Soundness: the rational `v` lies in `[lo/D, hi/D]`. -/
def FSound (x : Fix) (v : ℚ) : Prop :=
  (x.lo : ℚ) / (fixD : ℚ) ≤ v ∧ v ≤ (x.hi : ℚ) / (fixD : ℚ)

theorem ediv_le_rat (a b : ℤ) (hb : 0 < b) : ((a / b : ℤ) : ℚ) ≤ (a : ℚ) / b := by
  have h := Int.ediv_mul_le a (b := b) (by omega)
  rw [le_div_iff₀ (by exact_mod_cast hb : (0:ℚ) < (b:ℚ))]
  exact_mod_cast h

theorem le_ceilDivZ_rat (a b : ℤ) (hb : 0 < b) : (a : ℚ) / b ≤ ((ceilDivZ a b : ℤ) : ℚ) := by
  unfold ceilDivZ
  set q := (a + b - 1) / b with hq
  have h1 : q * b ≤ a + b - 1 := Int.ediv_mul_le (a + b - 1) (by omega)
  have h2 : a + b - 1 < (q + 1) * b := Int.lt_ediv_add_one_mul_self (a + b - 1) hb
  have h2' : a + b - 1 < q * b + b := by
    have := h2
    rw [add_mul, one_mul] at this
    exact this
  have h3 : a ≤ q * b := by omega
  rw [div_le_iff₀ (by exact_mod_cast hb : (0:ℚ) < (b:ℚ))]
  exact_mod_cast h3

/-- Interval addition (exact). -/
def Fadd (x y : Fix) : Fix := ⟨x.lo + y.lo, x.hi + y.hi⟩

/-- Interval negation (exact). -/
def Fneg (x : Fix) : Fix := ⟨-x.hi, -x.lo⟩

/-- Multiply by the nonnegative rational `p/q` (`0 ≤ p`, `0 < q`), rounding out. -/
def Fscale (p q : ℤ) (x : Fix) : Fix := ⟨x.lo * p / q, ceilDivZ (x.hi * p) q⟩

theorem Fadd_sound {x y : Fix} {v w : ℚ} (hx : FSound x v) (hy : FSound y w) :
    FSound (Fadd x y) (v + w) := by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  constructor
  · simp only [Fadd]
    push_cast
    rw [add_div]
    linarith
  · simp only [Fadd]
    push_cast
    rw [add_div]
    linarith

theorem Fneg_sound {x : Fix} {v : ℚ} (hx : FSound x v) : FSound (Fneg x) (-v) := by
  obtain ⟨h1, h2⟩ := hx
  constructor
  · simp only [Fneg]
    push_cast
    rw [neg_div]
    linarith
  · simp only [Fneg]
    push_cast
    rw [neg_div]
    linarith

theorem Fscale_sound {p q : ℤ} (hp : 0 ≤ p) (hq : 0 < q) {x : Fix} {v : ℚ}
    (hx : FSound x v) : FSound (Fscale p q x) (v * ((p : ℚ) / (q : ℚ))) := by
  obtain ⟨h1, h2⟩ := hx
  have hqR : (0:ℚ) < (q:ℚ) := by exact_mod_cast hq
  have hpR : (0:ℚ) ≤ (p:ℚ) := by exact_mod_cast hp
  have hD : (0:ℚ) < (fixD : ℚ) := by exact_mod_cast fixD_pos
  constructor
  · simp only [Fscale]
    push_cast
    have hlo := ediv_le_rat (x.lo * p) q hq
    have hlo' : ((x.lo * p / q : ℤ) : ℚ) ≤ (x.lo : ℚ) * (p : ℚ) / (q : ℚ) := by
      calc ((x.lo * p / q : ℤ) : ℚ) ≤ ((x.lo * p : ℤ) : ℚ) / (q : ℚ) := hlo
        _ = (x.lo : ℚ) * (p : ℚ) / (q : ℚ) := by push_cast; ring
    calc ((x.lo * p / q : ℤ) : ℚ) / (fixD : ℚ)
        ≤ ((x.lo : ℚ) * (p : ℚ) / (q : ℚ)) / (fixD : ℚ) := by
          exact div_le_div_of_nonneg_right hlo' hD.le
      _ = ((x.lo : ℚ) / (fixD : ℚ)) * ((p : ℚ) / (q : ℚ)) := by field_simp
      _ ≤ v * ((p : ℚ) / (q : ℚ)) := by
          exact mul_le_mul_of_nonneg_right h1 (div_nonneg hpR hqR.le)
  · simp only [Fscale]
    push_cast
    have hhi := le_ceilDivZ_rat (x.hi * p) q hq
    have hhi' : (x.hi : ℚ) * (p : ℚ) / (q : ℚ) ≤ ((ceilDivZ (x.hi * p) q : ℤ) : ℚ) := by
      calc (x.hi : ℚ) * (p : ℚ) / (q : ℚ) = ((x.hi * p : ℤ) : ℚ) / (q : ℚ) := by push_cast; ring
        _ ≤ ((ceilDivZ (x.hi * p) q : ℤ) : ℚ) := hhi
    calc v * ((p : ℚ) / (q : ℚ))
        ≤ ((x.hi : ℚ) / (fixD : ℚ)) * ((p : ℚ) / (q : ℚ)) := by
          exact mul_le_mul_of_nonneg_right h2 (div_nonneg hpR hqR.le)
      _ = ((x.hi : ℚ) * (p : ℚ) / (q : ℚ)) / (fixD : ℚ) := by field_simp
      _ ≤ ((ceilDivZ (x.hi * p) q : ℤ) : ℚ) / (fixD : ℚ) := by
          exact div_le_div_of_nonneg_right hhi' hD.le

/-! ## §6.2 The term recurrence in `ℚ` -/

/-- One step of the Taylor recurrence: `(S, t) ↦ (S + t, -t·r²(2m+1)/(2(m+1)(2m+3)))`. -/
def taylorStep (r : ℚ) (m : ℕ) (st : ℚ × ℚ) : ℚ × ℚ :=
  (st.1 + st.2,
    -st.2 * (r^2 * ((2 * (m:ℚ) + 1) / (2 * ((m:ℚ) + 1) * (2 * (m:ℚ) + 3)))))

/-- Running the recurrence for `N` steps from `(0, r)`. -/
def taylorRecGo (r : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, r)
  | m+1 => taylorStep r m (taylorRecGo r m)

/-- The recurrence's partial sum. -/
def taylorRec (N : ℕ) (r : ℚ) : ℚ := (taylorRecGo r N).1

theorem taylorStep_fst (r : ℚ) (m : ℕ) (st : ℚ × ℚ) :
    (taylorStep r m st).1 = st.1 + st.2 := rfl

theorem taylorStep_snd (r : ℚ) (m : ℕ) (st : ℚ × ℚ) :
    (taylorStep r m st).2
      = -st.2 * (r^2 * ((2 * (m:ℚ) + 1) / (2 * ((m:ℚ) + 1) * (2 * (m:ℚ) + 3)))) := rfl

/-- The `m`-th Taylor term of `taylorJQ`. -/
def taylorTerm (r : ℚ) (m : ℕ) : ℚ :=
  (-1)^m * r^(2*m+1) / (2^m * (Nat.factorial m : ℚ) * (2*m+1 : ℚ))

theorem taylorJQ_eq_sum_taylorTerm (N : ℕ) (r : ℚ) :
    taylorJQ N r = ∑ m ∈ Finset.range N, taylorTerm r m := by
  unfold taylorJQ taylorTerm
  rfl

theorem taylorTerm_succ (r : ℚ) (m : ℕ) :
    taylorTerm r (m+1)
      = -taylorTerm r m *
          (r^2 * ((2 * (m:ℚ) + 1) / (2 * ((m:ℚ) + 1) * (2 * (m:ℚ) + 3)))) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [taylorTerm]
  · unfold taylorTerm
    have hfac : (Nat.factorial (m+1) : ℚ) = ((m:ℚ) + 1) * (Nat.factorial m : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hpow : r ^ (2*(m+1)+1) = r ^ (2*m+1) * r^2 := by
      rw [show 2*(m+1)+1 = (2*m+1)+2 by ring]
      exact pow_add r (2*m+1) 2
    have hsign : (-1:ℚ)^(m+1) = (-1)^m * (-1) := pow_succ _ _
    rw [hfac, hpow, hsign]
    push_cast
    field_simp
    ring

theorem taylorRecGo_sound (r : ℚ) : ∀ N : ℕ,
    (taylorRecGo r N).1 = ∑ m ∈ Finset.range N, taylorTerm r m
      ∧ (taylorRecGo r N).2 = taylorTerm r N := by
  intro N
  induction N with
  | zero =>
    constructor
    · simp [taylorRecGo, taylorTerm]
    · simp [taylorRecGo, taylorTerm]
  | succ N ih =>
    have hgo : taylorRecGo r (N+1) = taylorStep r N (taylorRecGo r N) := rfl
    rw [hgo, taylorStep_fst, taylorStep_snd, ih.1, ih.2]
    constructor
    · rw [Finset.sum_range_succ]
    · exact (taylorTerm_succ r N).symm

/-- **The recurrence computes `taylorJQ`.** -/
theorem taylorRec_eq (N : ℕ) (r : ℚ) : taylorRec N r = taylorJQ N r := by
  rw [taylorJQ_eq_sum_taylorTerm]
  exact (taylorRecGo_sound r N).1

/-! ## §6.3 The recurrence in `Fix` -/

/-- One interval step of the Taylor recurrence at scale `fixD`. -/
def taylorStepFix (r2n r2d : ℤ) (m : ℕ) (st : Fix × Fix) : Fix × Fix :=
  (Fadd st.1 st.2,
    Fneg (Fscale (r2n * (2 * (m:ℤ) + 1))
      (r2d * (2 * ((m:ℤ) + 1)) * (2 * (m:ℤ) + 3)) st.2))

/-- Running the interval recurrence for `N` steps. -/
def taylorFixGo (r2n r2d : ℤ) (t0 : Fix) : ℕ → Fix × Fix
  | 0 => (⟨0, 0⟩, t0)
  | m+1 => taylorStepFix r2n r2d m (taylorFixGo r2n r2d t0 m)

/-- The interval partial sum for `r = p/q`. -/
def taylorInterval (N : ℕ) (p q : ℤ) : Fix :=
  (taylorFixGo (p*p) (q*q) ⟨p * fixD / q, ceilDivZ (p * fixD) q⟩ N).1

/-- The initial point interval is sound for `p/q`. -/
theorem taylorT0_lo (p q : ℤ) (hq : 0 < q) :
    ((p * fixD / q : ℤ) : ℚ) / (fixD : ℚ) ≤ (p:ℚ)/(q:ℚ) := by
  have h := ediv_le_rat (p * fixD) q hq
  have hD : (0:ℚ) < (fixD : ℚ) := by exact_mod_cast fixD_pos
  have hqR : (0:ℚ) < (q : ℚ) := by exact_mod_cast hq
  calc ((p * fixD / q : ℤ) : ℚ) / (fixD : ℚ)
      ≤ (((p * fixD : ℤ) : ℚ) / (q : ℚ)) / (fixD : ℚ) :=
        div_le_div_of_nonneg_right h hD.le
    _ = (p:ℚ)/(q:ℚ) := by
        have hDne : (fixD : ℚ) ≠ 0 := ne_of_gt hD
        have hqne : (q : ℚ) ≠ 0 := ne_of_gt hqR
        push_cast
        field_simp

theorem taylorT0_hi (p q : ℤ) (hq : 0 < q) :
    (p:ℚ)/(q:ℚ) ≤ ((ceilDivZ (p * fixD) q : ℤ) : ℚ) / (fixD : ℚ) := by
  have h := le_ceilDivZ_rat (p * fixD) q hq
  have hD : (0:ℚ) < (fixD : ℚ) := by exact_mod_cast fixD_pos
  have hqR : (0:ℚ) < (q : ℚ) := by exact_mod_cast hq
  calc (p:ℚ)/(q:ℚ)
      = (((p * fixD : ℤ) : ℚ) / (q : ℚ)) / (fixD : ℚ) := by
        have hDne : (fixD : ℚ) ≠ 0 := ne_of_gt hD
        have hqne : (q : ℚ) ≠ 0 := ne_of_gt hqR
        push_cast
        field_simp
    _ ≤ ((ceilDivZ (p * fixD) q : ℤ) : ℚ) / (fixD : ℚ) :=
        div_le_div_of_nonneg_right h hD.le

theorem taylorFixGo_sound (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) (r : ℚ)
    (hr : r = (p:ℚ)/(q:ℚ)) :
    ∀ N : ℕ,
      FSound (taylorFixGo (p*p) (q*q) ⟨p * fixD / q, ceilDivZ (p * fixD) q⟩ N).1
        (∑ m ∈ Finset.range N, taylorTerm r m)
      ∧ FSound (taylorFixGo (p*p) (q*q) ⟨p * fixD / q, ceilDivZ (p * fixD) q⟩ N).2
        (taylorTerm r N) := by
  intro N
  induction N with
  | zero =>
    constructor
    · simp only [taylorFixGo, Finset.range_zero, Finset.sum_empty]
      constructor <;> simp [FSound]
    · have ht0 : taylorTerm r 0 = r := by
        unfold taylorTerm
        norm_num
      rw [ht0, hr]
      constructor
      · exact taylorT0_lo p q hq
      · exact taylorT0_hi p q hq
  | succ N ih =>
    have hgo : taylorFixGo (p*p) (q*q) ⟨p * fixD / q, ceilDivZ (p * fixD) q⟩ (N+1)
        = taylorStepFix (p*p) (q*q) N
            (taylorFixGo (p*p) (q*q) ⟨p * fixD / q, ceilDivZ (p * fixD) q⟩ N) := rfl
    rw [hgo]
    simp only [taylorStepFix]
    have hS := ih.1
    have ht := ih.2
    constructor
    · rw [Finset.sum_range_succ]
      exact Fadd_sound hS ht
    · have hcn : (0:ℤ) ≤ p * p * (2 * (N:ℤ) + 1) := by positivity
      have hcd : 0 < q * q * (2 * ((N:ℤ) + 1)) * (2 * (N:ℤ) + 3) := by positivity
      have hstep := Fscale_sound (p := p*p * (2 * (N:ℤ) + 1))
        (q := q * q * (2 * ((N:ℤ) + 1)) * (2 * (N:ℤ) + 3)) hcn hcd ht
      have hneg := Fneg_sound hstep
      have hval : ((p*p * (2 * (N:ℤ) + 1) : ℤ) : ℚ) /
            ((q * q * (2 * ((N:ℤ) + 1)) * (2 * (N:ℤ) + 3) : ℤ) : ℚ)
          = r^2 * ((2 * (N:ℚ) + 1) / (2 * ((N:ℚ) + 1) * (2 * (N:ℚ) + 3))) := by
        rw [hr]
        push_cast
        field_simp <;> ring
      rw [hval] at hneg
      rw [taylorTerm_succ]
      simpa only [neg_mul] using hneg

/-- **The fixed-scale interval brackets `taylorJQ`.** -/
theorem taylorInterval_sound (N : ℕ) (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) :
    FSound (taylorInterval N p q) (taylorJQ N ((p:ℚ)/(q:ℚ))) := by
  unfold taylorInterval
  rw [taylorJQ_eq_sum_taylorTerm]
  exact (taylorFixGo_sound p q hp hq ((p:ℚ)/(q:ℚ)) rfl N).1

end SteinGate
