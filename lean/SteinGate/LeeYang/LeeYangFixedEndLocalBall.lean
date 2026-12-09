/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# A small verified complex ball arithmetic (reflection)

`Ex` is a syntax of complex expressions (Gaussian rational constants, variables, `+`, `*`, `-`, `⁻¹`).
`Ex.bev` evaluates an expression on *balls* with Gaussian-rational centre and rational radius,
and `bev_sound` proves that the resulting ball contains the true value whenever the variable balls
contain the variables.  Concrete enclosures are then discharged with `decide +kernel` (kernel
evaluation of rational arithmetic; no `native_decide`, no extra axiom).
-/
import Mathlib

namespace SteinGate
namespace FixedEndCylinder
namespace LocalBall

/-- Gaussian rationals. -/
abbrev GQ := ℚ × ℚ

noncomputable def gc (c : GQ) : ℂ := ⟨(c.1 : ℝ), (c.2 : ℝ)⟩

def gnb (c : GQ) : ℚ := |c.1| + |c.2|
def gmax (c : GQ) : ℚ := max |c.1| |c.2|
def gadd (a b : GQ) : GQ := (a.1 + b.1, a.2 + b.2)
def gsub (a b : GQ) : GQ := (a.1 - b.1, a.2 - b.2)
def gneg (a : GQ) : GQ := (-a.1, -a.2)
def gmul (a b : GQ) : GQ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def ginv (c : GQ) : GQ := (c.1 / (c.1 ^ 2 + c.2 ^ 2), -c.2 / (c.1 ^ 2 + c.2 ^ 2))

lemma gc_add (a b : GQ) : gc (gadd a b) = gc a + gc b := by
  apply Complex.ext <;> simp [gc, gadd]

lemma gc_sub (a b : GQ) : gc (gsub a b) = gc a - gc b := by
  apply Complex.ext <;> simp [gc, gsub]

lemma gc_neg (a : GQ) : gc (gneg a) = - gc a := by
  apply Complex.ext <;> simp [gc, gneg]

lemma gc_mul (a b : GQ) : gc (gmul a b) = gc a * gc b := by
  apply Complex.ext <;> simp [gc, gmul]

lemma gc_inv (c : GQ) : gc (ginv c) = (gc c)⁻¹ := by
  apply Complex.ext
  · simp [gc, ginv, Complex.inv_re, Complex.normSq_apply]
    ring_nf
  · simp [gc, ginv, Complex.inv_im, Complex.normSq_apply]
    ring_nf

lemma norm_gc_le (c : GQ) : ‖gc c‖ ≤ (gnb c : ℝ) := by
  have h := Complex.norm_le_abs_re_add_abs_im (gc c)
  simpa [gc, gnb] using h

lemma gmax_le_norm (c : GQ) : (gmax c : ℝ) ≤ ‖gc c‖ := by
  unfold gmax
  push_cast
  apply max_le
  · simpa [gc] using Complex.abs_re_le_norm (gc c)
  · simpa [gc] using Complex.abs_im_le_norm (gc c)

/-- A ball: Gaussian-rational centre, rational radius. -/
structure Ball where
  c : GQ
  r : ℚ

def Ball.Mem (x : ℂ) (B : Ball) : Prop := ‖x - gc B.c‖ ≤ (B.r : ℝ)

inductive Ex
  | const (c : GQ)
  | var (i : ℕ)
  | add (a b : Ex)
  | mul (a b : Ex)
  | neg (a : Ex)
  | inv (a : Ex)

noncomputable def Ex.eval (env : ℕ → ℂ) : Ex → ℂ
  | .const c => gc c
  | .var i => env i
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env
  | .neg a => - a.eval env
  | .inv a => (a.eval env)⁻¹

def Ex.bev (benv : ℕ → Ball) : Ex → Option Ball
  | .const c => some ⟨c, 0⟩
  | .var i => some (benv i)
  | .add a b =>
    match a.bev benv, b.bev benv with
    | some A, some B => some ⟨gadd A.c B.c, A.r + B.r⟩
    | _, _ => none
  | .mul a b =>
    match a.bev benv, b.bev benv with
    | some A, some B => some ⟨gmul A.c B.c, gnb A.c * B.r + gnb B.c * A.r + A.r * B.r⟩
    | _, _ => none
  | .neg a =>
    match a.bev benv with
    | some A => some ⟨gneg A.c, A.r⟩
    | none => none
  | .inv a =>
    match a.bev benv with
    | some A => if A.r < gmax A.c then some ⟨ginv A.c, A.r / ((gmax A.c - A.r) * gmax A.c)⟩ else none
    | none => none

lemma Mem.nonneg {x : ℂ} {B : Ball} (h : B.Mem x) : (0 : ℝ) ≤ B.r :=
  le_trans (norm_nonneg _) h

lemma Mem.add {x y : ℂ} {A B : Ball} (hx : A.Mem x) (hy : B.Mem y) :
    (Ball.mk (gadd A.c B.c) (A.r + B.r)).Mem (x + y) := by
  unfold Ball.Mem at *
  simp only [gc_add]
  calc ‖x + y - (gc A.c + gc B.c)‖ = ‖(x - gc A.c) + (y - gc B.c)‖ := by ring_nf
    _ ≤ ‖x - gc A.c‖ + ‖y - gc B.c‖ := norm_add_le _ _
    _ ≤ _ := by push_cast; linarith

lemma Mem.neg {x : ℂ} {A : Ball} (hx : A.Mem x) :
    (Ball.mk (gneg A.c) A.r).Mem (-x) := by
  unfold Ball.Mem at *
  simp only [gc_neg]
  have : -x - -gc A.c = -(x - gc A.c) := by ring
  rw [this, norm_neg]; exact hx

lemma Mem.mul {x y : ℂ} {A B : Ball} (hx : A.Mem x) (hy : B.Mem y) :
    (Ball.mk (gmul A.c B.c) (gnb A.c * B.r + gnb B.c * A.r + A.r * B.r)).Mem (x * y) := by
  unfold Ball.Mem at *
  simp only [gc_mul]
  have e : x * y - gc A.c * gc B.c = (x - gc A.c) * y + gc A.c * (y - gc B.c) := by ring
  have hy' : ‖y‖ ≤ ‖gc B.c‖ + B.r := by
    have := norm_le_norm_add_norm_sub' y (gc B.c)
    have h2 : ‖y‖ ≤ ‖gc B.c‖ + ‖y - gc B.c‖ := by
      calc ‖y‖ = ‖gc B.c + (y - gc B.c)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hA := norm_gc_le A.c
  have hB := norm_gc_le B.c
  have hAr := Mem.nonneg hx
  have hBr := Mem.nonneg hy
  calc ‖x * y - gc A.c * gc B.c‖ = ‖(x - gc A.c) * y + gc A.c * (y - gc B.c)‖ := by rw [e]
    _ ≤ ‖(x - gc A.c) * y‖ + ‖gc A.c * (y - gc B.c)‖ := norm_add_le _ _
    _ = ‖x - gc A.c‖ * ‖y‖ + ‖gc A.c‖ * ‖y - gc B.c‖ := by rw [norm_mul, norm_mul]
    _ ≤ (A.r : ℝ) * ((gnb B.c : ℝ) + B.r) + (gnb A.c : ℝ) * B.r := by
        apply add_le_add
        · apply mul_le_mul hx (by linarith) (norm_nonneg _) hAr
        · apply mul_le_mul hA hy (norm_nonneg _) (by unfold gnb; push_cast; positivity)
    _ = _ := by push_cast; ring

lemma Mem.inv {x : ℂ} {A : Ball} (hx : A.Mem x) (hr : A.r < gmax A.c) :
    (Ball.mk (ginv A.c) (A.r / ((gmax A.c - A.r) * gmax A.c))).Mem (x⁻¹) := by
  unfold Ball.Mem at *
  simp only [gc_inv]
  have hr' : (A.r : ℝ) < (gmax A.c : ℝ) := by exact_mod_cast hr
  have hL := gmax_le_norm A.c
  have hArr := Mem.nonneg hx
  have hLpos : (0 : ℝ) < (gmax A.c : ℝ) := lt_of_le_of_lt hArr hr'
  have hxn : (gmax A.c : ℝ) - A.r ≤ ‖x‖ := by
    have : ‖gc A.c‖ ≤ ‖x‖ + ‖x - gc A.c‖ := by
      calc ‖gc A.c‖ = ‖x - (x - gc A.c)‖ := by ring_nf
        _ ≤ ‖x‖ + ‖x - gc A.c‖ := norm_sub_le _ _
    linarith
  have hxpos : 0 < ‖x‖ := by linarith
  have hcpos : 0 < ‖gc A.c‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.1 hxpos
  have hc0 : gc A.c ≠ 0 := norm_pos_iff.1 hcpos
  have e : x⁻¹ - (gc A.c)⁻¹ = (gc A.c - x) / (x * gc A.c) := by field_simp
  rw [e, norm_div, norm_mul, norm_sub_rev]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
  have h1 : ‖x - gc A.c‖ * (((gmax A.c : ℝ) - A.r) * (gmax A.c)) ≤ A.r * (‖x‖ * ‖gc A.c‖) := by
    have hm : ((gmax A.c : ℝ) - A.r) * (gmax A.c) ≤ ‖x‖ * ‖gc A.c‖ :=
      mul_le_mul hxn hL hLpos.le (by linarith)
    calc _ ≤ (A.r : ℝ) * (((gmax A.c : ℝ) - A.r) * (gmax A.c)) :=
          mul_le_mul_of_nonneg_right hx (by nlinarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hArr
  linarith [h1]

theorem bev_sound (env : ℕ → ℂ) (benv : ℕ → Ball) (h : ∀ i, (benv i).Mem (env i)) :
    ∀ (e : Ex) (B : Ball), e.bev benv = some B → B.Mem (e.eval env) := by
  intro e
  induction e with
  | const c =>
    intro B hB
    simp only [Ex.bev, Option.some.injEq] at hB
    subst hB
    simp [Ball.Mem, Ex.eval]
  | var i =>
    intro B hB
    simp only [Ex.bev, Option.some.injEq] at hB
    subst hB; exact h i
  | add a b iha ihb =>
    intro B hB
    simp only [Ex.bev] at hB
    split at hB
    · rename_i A B' ha hb
      simp only [Option.some.injEq] at hB; subst hB
      exact Mem.add (iha _ ha) (ihb _ hb)
    · simp at hB
  | mul a b iha ihb =>
    intro B hB
    simp only [Ex.bev] at hB
    split at hB
    · rename_i A B' ha hb
      simp only [Option.some.injEq] at hB; subst hB
      exact Mem.mul (iha _ ha) (ihb _ hb)
    · simp at hB
  | neg a iha =>
    intro B hB
    simp only [Ex.bev] at hB
    split at hB
    · rename_i A ha
      simp only [Option.some.injEq] at hB; subst hB
      exact Mem.neg (iha _ ha)
    · simp at hB
  | inv a iha =>
    intro B hB
    simp only [Ex.bev] at hB
    split at hB
    · rename_i A ha
      split_ifs at hB with hlt
      simp only [Option.some.injEq] at hB; subst hB
      exact Mem.inv (iha _ ha) hlt
    · simp at hB

/-- Boolean check: the ball evaluation of `e` is within `ρ` of the Gaussian rational `c`. -/
def Ex.chk (benv : ℕ → Ball) (e : Ex) (c : GQ) (ρ : ℚ) : Bool :=
  match e.bev benv with
  | some B => decide (gnb (gsub B.c c) + B.r ≤ ρ)
  | none => false

theorem Ex.chk_sound (env : ℕ → ℂ) (benv : ℕ → Ball) (h : ∀ i, (benv i).Mem (env i))
    (e : Ex) (c : GQ) (ρ : ℚ) (hc : e.chk benv c ρ = true) :
    ‖e.eval env - gc c‖ ≤ (ρ : ℝ) := by
  unfold Ex.chk at hc
  split at hc
  · rename_i B hB
    have hm := bev_sound env benv h e B hB
    have hd : gnb (gsub B.c c) + B.r ≤ ρ := of_decide_eq_true hc
    have hd' : (gnb (gsub B.c c) : ℝ) + B.r ≤ ρ := by exact_mod_cast hd
    have h1 := norm_gc_le (gsub B.c c)
    rw [gc_sub] at h1
    calc ‖e.eval env - gc c‖ = ‖(e.eval env - gc B.c) + (gc B.c - gc c)‖ := by ring_nf
      _ ≤ ‖e.eval env - gc B.c‖ + ‖gc B.c - gc c‖ := norm_add_le _ _
      _ ≤ _ := by unfold Ball.Mem at hm; linarith
  · simp at hc

lemma getD_mem : ∀ {L : List ℂ} {BL : List Ball},
    List.Forall₂ (fun x B => Ball.Mem x B) L BL → ∀ i, (BL.getD i ⟨(0, 0), 0⟩).Mem (L.getD i 0)
  | _, _, .nil, i => by
    have : gc ((0 : ℚ), (0 : ℚ)) = 0 := by apply Complex.ext <;> simp [gc]
    simp [Ball.Mem, this]
  | _, _, .cons h _, 0 => by simpa using h
  | _, _, .cons _ t, i + 1 => by simpa using getD_mem t i

theorem ball_bound (L : List ℂ) (BL : List Ball)
    (hL : List.Forall₂ (fun x B => Ball.Mem x B) L BL)
    (e : Ex) (c : GQ) (ρ : ℚ) (hc : e.chk (fun i => BL.getD i ⟨(0, 0), 0⟩) c ρ = true) :
    ‖e.eval (fun i => L.getD i 0) - gc c‖ ≤ (ρ : ℝ) :=
  Ex.chk_sound _ _ (getD_mem hL) e c ρ hc

lemma gc_eq (c : GQ) : gc c = (c.1 : ℂ) + (c.2 : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [gc]

/-- transport of a ball bound along an equation -/
theorem ball_bound' (x : ℂ) (L : List ℂ) (BL : List Ball)
    (hL : List.Forall₂ (fun x B => Ball.Mem x B) L BL)
    (e : Ex) (hx : x = e.eval (fun i => L.getD i 0)) (c : GQ) (ρ : ℚ)
    (hc : e.chk (fun i => BL.getD i ⟨(0, 0), 0⟩) c ρ = true) :
    ‖x - gc c‖ ≤ (ρ : ℝ) := by
  rw [hx]; exact ball_bound L BL hL e c ρ hc

/-! ### Sign certificates on real intervals (adaptive bisection) -/

/-- one real cell `[lo,hi]` for an expression in the variable `0`: `sg * Re(value) > 0` -/
def cellOk (e : Ex) (sg lo hi : ℚ) : Bool :=
  match e.bev (fun _ => ⟨((lo + hi) / 2, 0), (hi - lo) / 2⟩) with
  | some B => decide (0 < sg * B.c.1 - B.r)
  | none => false

def cellsOk (e : Ex) (sg : ℚ) : ℚ → ℚ → ℕ → Bool
  | lo, hi, 0 => cellOk e sg lo hi
  | lo, hi, n + 1 =>
    cellOk e sg lo hi ||
      (cellsOk e sg lo ((lo + hi) / 2) n && cellsOk e sg ((lo + hi) / 2) hi n)

lemma cellOk_sound (e : Ex) (sg lo hi : ℚ) (hsg : sg = 1 ∨ sg = -1)
    (h : cellOk e sg lo hi = true) (t : ℝ) (h1 : (lo : ℝ) ≤ t) (h2 : t ≤ hi) :
    0 < (sg : ℝ) * (e.eval (fun _ => (t : ℂ))).re := by
  unfold cellOk at h
  split at h
  · rename_i B hB
    have hd : 0 < sg * B.c.1 - B.r := of_decide_eq_true h
    have hmem : ∀ i, ((fun _ : ℕ => (Ball.mk ((lo + hi) / 2, 0) ((hi - lo) / 2))) i).Mem
        ((fun _ : ℕ => (t : ℂ)) i) := by
      intro i
      show ‖(t : ℂ) - gc ((lo + hi) / 2, 0)‖ ≤ (((hi - lo) / 2 : ℚ) : ℝ)
      have : (t : ℂ) - gc ((lo + hi) / 2, 0) = ((t - (((lo + hi) / 2 : ℚ) : ℝ) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [gc]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
      push_cast
      constructor <;> linarith
    have hm := bev_sound _ _ hmem e B hB
    unfold Ball.Mem at hm
    have hre : |(e.eval (fun _ => (t : ℂ))).re - (B.c.1 : ℝ)| ≤ B.r := by
      have := Complex.abs_re_le_norm (e.eval (fun _ => (t : ℂ)) - gc B.c)
      simp only [Complex.sub_re] at this
      have h3 : (gc B.c).re = (B.c.1 : ℝ) := rfl
      rw [h3] at this
      exact this.trans hm
    have hd' : (0 : ℝ) < sg * B.c.1 - B.r := by exact_mod_cast hd
    rcases hsg with rfl | rfl
    · have := (abs_le.1 hre).1; push_cast at hd' ⊢; linarith
    · have := (abs_le.1 hre).2; push_cast at hd' ⊢; linarith
  · simp at h

lemma cellsOk_sound (e : Ex) (sg : ℚ) (hsg : sg = 1 ∨ sg = -1) :
    ∀ (n : ℕ) (lo hi : ℚ), cellsOk e sg lo hi n = true → ∀ t : ℝ, (lo : ℝ) ≤ t → t ≤ hi →
      0 < (sg : ℝ) * (e.eval (fun _ => (t : ℂ))).re := by
  intro n
  induction n with
  | zero => intro lo hi h t h1 h2; exact cellOk_sound e sg lo hi hsg h t h1 h2
  | succ n ih =>
    intro lo hi h t h1 h2
    simp only [cellsOk, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hl, hr⟩
    · exact cellOk_sound e sg lo hi hsg h t h1 h2
    · by_cases ht : t ≤ (((lo + hi) / 2 : ℚ) : ℝ)
      · exact ih lo ((lo + hi) / 2) hl t h1 ht
      · exact ih ((lo + hi) / 2) hi hr t (le_of_lt (not_le.1 ht)) h2

end LocalBall
end FixedEndCylinder
end SteinGate
