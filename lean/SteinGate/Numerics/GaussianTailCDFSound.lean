/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Soundness of the fixed-scale CDF evaluator

Ledger item 12.21c, stage 9.  Connects the integer-evaluable `tailHiFix` /
`tailLoFix` of `GaussianTailCDF` to the real tail `gaussTailAbs`:

```
gaussTail_le_tailHiFix : gaussTailAbs (p/q) ≤ (tailHiFix p q).hi / D
tailLoFix_le_gaussTail : (tailLoFix p q).lo / D ≤ gaussTailAbs (p/q)
```

via the rational piecewise enclosure `tailHi`/`tailLo` of
`GaussianTailPiecewise` (`gaussTail_bounds`) and the interval chasing of the
fixed-scale operations.

## Roadmap

- ✔ `powBase_sound`, `powHi_sound`, `powLo_sound` — the Bernoulli powers.
- ✔ `taylorEQ_le_ehi` — the Taylor remainder is below `1e-19` on `[0,4]`.
- ✔ `tailHi_le_tailHiFix`, `tailLoFix_le_tailLo` — one-sided rational bounds.
- ✔ `gaussTail_le_tailHiFix`, `tailLoFix_le_gaussTail` — the real bounds.
- ⏳ the 64 cell lemmas.
-/
import SteinGate.Numerics.GaussianTailCDF
import SteinGate.Numerics.GaussianTailPiecewise

open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal Topology

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace SteinGate

/-! ## §9.1 The Bernoulli base intervals -/

/-- The point interval for `1 + x/400`, `x = p²/q²`, is sound. -/
theorem powBase_sound (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) :
    FSound (⟨(200*(2*q*q) + p*p) * fixD / (200*(2*q*q)),
        ceilDivZ ((200*(2*q*q) + p*p) * fixD) (200*(2*q*q))⟩ : Fix)
      (1 + ((p:ℚ)/q)^2/400) := by
  have hqR : (0:ℚ) < (q:ℚ) := by exact_mod_cast hq
  have hD : (0:ℚ) < (fixD : ℚ) := by exact_mod_cast fixD_pos
  have had : (0:ℤ) < 200*(2*q*q) := by positivity
  have hadR : (0:ℚ) < ((200*(2*q*q) : ℤ) : ℚ) := by exact_mod_cast had
  constructor
  · have h := ediv_le_rat ((200*(2*q*q) + p*p) * fixD) (200*(2*q*q)) had
    have h' : ((((200*(2*q*q)+p*p) * fixD / (200*(2*q*q))) : ℤ) : ℚ) ≤
        (((200*(2*q*q)+p*p) : ℤ) : ℚ) * (fixD:ℚ) / ((200*(2*q*q) : ℤ) : ℚ) := by
      calc ((((200*(2*q*q)+p*p) * fixD / (200*(2*q*q))) : ℤ) : ℚ)
          ≤ ((((200*(2*q*q)+p*p) * fixD) : ℤ) : ℚ) / ((200*(2*q*q) : ℤ) : ℚ) := h
        _ = (((200*(2*q*q)+p*p) : ℤ) : ℚ) * (fixD:ℚ) / ((200*(2*q*q) : ℤ) : ℚ) := by
            push_cast; ring
    calc ((((200*(2*q*q)+p*p) * fixD / (200*(2*q*q))) : ℤ) : ℚ) / (fixD:ℚ)
        ≤ ((((200*(2*q*q)+p*p) : ℤ) : ℚ) * (fixD:ℚ) / ((200*(2*q*q) : ℤ) : ℚ)) / (fixD:ℚ) :=
          div_le_div_of_nonneg_right h' hD.le
      _ = 1 + ((p:ℚ)/q)^2/400 := by
          have hqne : (q:ℚ) ≠ 0 := ne_of_gt hqR
          have hDne : (fixD:ℚ) ≠ 0 := ne_of_gt hD
          push_cast
          field_simp
          ring
  · have h := le_ceilDivZ_rat ((200*(2*q*q) + p*p) * fixD) (200*(2*q*q)) had
    have h' : (((200*(2*q*q)+p*p) : ℤ) : ℚ) * (fixD:ℚ) / ((200*(2*q*q) : ℤ) : ℚ)
        ≤ (((ceilDivZ ((200*(2*q*q)+p*p) * fixD) (200*(2*q*q))) : ℤ) : ℚ) := by
      calc (((200*(2*q*q)+p*p) : ℤ) : ℚ) * (fixD:ℚ) / ((200*(2*q*q) : ℤ) : ℚ)
          = ((((200*(2*q*q)+p*p) * fixD) : ℤ) : ℚ) / ((200*(2*q*q) : ℤ) : ℚ) := by
            push_cast; ring
        _ ≤ (((ceilDivZ ((200*(2*q*q)+p*p) * fixD) (200*(2*q*q))) : ℤ) : ℚ) := h
    calc 1 + ((p:ℚ)/q)^2/400
        = ((((200*(2*q*q)+p*p) : ℤ) : ℚ) * (fixD:ℚ) / ((200*(2*q*q) : ℤ) : ℚ)) / (fixD:ℚ) := by
          have hqne : (q:ℚ) ≠ 0 := ne_of_gt hqR
          have hDne : (fixD:ℚ) ≠ 0 := ne_of_gt hD
          push_cast
          field_simp
          ring
      _ ≤ (((ceilDivZ ((200*(2*q*q)+p*p) * fixD) (200*(2*q*q))) : ℤ) : ℚ) / (fixD:ℚ) :=
          div_le_div_of_nonneg_right h' hD.le

/-- `FpowNN` keeps the lower endpoint at least `fixD`. -/
theorem FpowNN_lo_ge_fixD (n : ℕ) (x : Fix) (hx : fixD ≤ x.lo) :
    fixD ≤ (FpowNN n x).lo := by
  induction n with
  | zero => simp [FpowNN]
  | succ n ih =>
    simp only [FpowNN, FmulNN]
    have h1 : fixD * fixD ≤ (FpowNN n x).lo * x.lo :=
      Int.mul_le_mul ih hx fixD_pos.le (le_trans fixD_pos.le ih)
    have h2 : fixD * fixD / fixD = fixD :=
      Int.mul_ediv_cancel _ (by norm_num [fixD])
    rw [← h2]
    exact Int.ediv_le_ediv fixD_pos h1

/-- `powHi` is sound for `(1 + r²/400)^200`. -/
theorem powHi_sound (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) :
    FSound (powHi p q) ((1 + ((p:ℚ)/q)^2/400)^200) := by
  unfold powHi
  refine FpowNN_sound 200 (powBase_sound p q hp hq) ?_
  simp only
  exact Int.ediv_nonneg (Int.mul_nonneg (by nlinarith [hp, hq]) fixD_pos.le) (by nlinarith [hq])

/-- The lower endpoint of `powHi` is at least `fixD`. -/
theorem powHi_lo_ge (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) : fixD ≤ (powHi p q).lo := by
  unfold powHi
  apply FpowNN_lo_ge_fixD
  simp only
  have hden : (0:ℤ) < 200*(2*q*q) := by nlinarith [hq]
  have hnum : (200*(2*q*q)) * fixD ≤ (200*(2*q*q) + p*p) * fixD := by
    have hle : (200*(2*q*q) : ℤ) ≤ 200*(2*q*q) + p*p := by nlinarith [hp]
    exact Int.mul_le_mul_of_nonneg_right hle fixD_pos.le
  have h1 := Int.ediv_le_ediv hden hnum
  rwa [Int.mul_comm, Int.mul_ediv_cancel _ (by nlinarith [hq] : (200*(2*q*q) : ℤ) ≠ 0)] at h1



/-! ## §9.2 Basic positivity facts -/

theorem ceilDivZ_pos (a b : ℤ) (ha : 0 < a) (hb : 0 < b) : 0 < ceilDivZ a b := by
  unfold ceilDivZ
  have hle : b ≤ a + b - 1 := by omega
  have h1 : b / b = 1 := Int.ediv_self (ne_of_gt hb)
  have h2 := Int.ediv_le_ediv hb hle
  rw [h1] at h2
  omega

theorem FpowNN_hi_pos (n : ℕ) (x : Fix) (hlo : 0 < x.lo) (hhi : 0 < x.hi) :
    0 < (FpowNN n x).hi := by
  induction n with
  | zero => simpa [FpowNN] using fixD_pos
  | succ n ih =>
    simp only [FpowNN, FmulNN]
    exact ceilDivZ_pos _ _ (mul_pos ih hhi) fixD_pos

theorem powBase_lo_ge (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) :
    fixD ≤ (⟨(200*(2*q*q) + p*p) * fixD / (200*(2*q*q)),
        ceilDivZ ((200*(2*q*q) + p*p) * fixD) (200*(2*q*q))⟩ : Fix).lo := by
  simp only
  have hden : (0:ℤ) < 200*(2*q*q) := by nlinarith [hq]
  have hnum : (200*(2*q*q)) * fixD ≤ (200*(2*q*q) + p*p) * fixD := by
    have hle : (200*(2*q*q) : ℤ) ≤ 200*(2*q*q) + p*p := by nlinarith [hp]
    exact Int.mul_le_mul_of_nonneg_right hle fixD_pos.le
  have h1 := Int.ediv_le_ediv hden hnum
  rwa [Int.mul_comm, Int.mul_ediv_cancel _ (by nlinarith [hq] : (200*(2*q*q) : ℤ) ≠ 0)] at h1

theorem powHi_hi_pos (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) : 0 < (powHi p q).hi := by
  unfold powHi
  apply FpowNN_hi_pos
  · exact lt_of_lt_of_le fixD_pos (powBase_lo_ge p q hp hq)
  · simp only
    exact ceilDivZ_pos _ _ (mul_pos (by nlinarith [hp, hq]) fixD_pos) (by nlinarith [hq])

theorem Finv_lo_nonneg (x : Fix) (h : 0 < x.hi) : 0 ≤ (Finv x).lo := by
  simp only [Finv]
  exact Int.ediv_nonneg (mul_nonneg fixD_pos.le fixD_pos.le) (le_of_lt h)

theorem pointFix_lo_pos (p q : ℤ) (hq : 0 < q) (hp4 : 4*q < p) :
    0 < (pointFix p q).lo := by
  simp only [pointFix]
  have h1 : 4*q*fixD ≤ p*fixD :=
    Int.mul_le_mul_of_nonneg_right (le_of_lt hp4) fixD_pos.le
  have h2 : 4*q*fixD / q = 4*fixD := by
    rw [show (4*q*fixD : ℤ) = 4*fixD*q by ring,
      Int.mul_ediv_cancel _ (ne_of_gt hq)]
  have h3 := Int.ediv_le_ediv hq h1
  rw [h2] at h3
  have h4 : (0:ℤ) < 4*fixD := by nlinarith [fixD_pos]
  omega

theorem pointFix_hi_pos (p q : ℤ) (hq : 0 < q) (hp4 : 4*q < p) :
    0 < (pointFix p q).hi := by
  simp only [pointFix]
  have hqR : (0:ℚ) < (q:ℚ) := by exact_mod_cast hq
  have hpR : (0:ℚ) < (p:ℚ) := by
    have : (0:ℤ) < p := by omega
    exact_mod_cast this
  have hpos : (0:ℚ) < ((p * fixD : ℤ) : ℚ) / (q:ℚ) := by
    apply div_pos
    · exact_mod_cast (Int.mul_pos (by omega) fixD_pos)
    · exact hqR
  have h := le_ceilDivZ_rat (p * fixD) q hq
  exact_mod_cast (lt_of_lt_of_le hpos h)

/-- The Taylor remainder is at most `1e-19` on `[0,4]`. -/
theorem taylorEQ_le_ehi (r : ℚ) (hr0 : 0 ≤ r) (hr4 : r ≤ 4) :
    taylorEQ 48 r ≤ (ehiZ : ℚ) / (fixD : ℚ) := by
  unfold taylorEQ
  have he : (ehiZ : ℚ) / (fixD : ℚ) = 1/10^19 := by norm_num [ehiZ, fixD]
  rw [he]
  have h1 : r^(2*48+1) ≤ (4:ℚ)^(2*48+1) := pow_le_pow_left₀ hr0 hr4 _
  have h2 : (0:ℚ) < 2^48 * (Nat.factorial 48 : ℚ) * (2*48+1 : ℚ) := by positivity
  calc r^(2*48+1) / (2^48 * (Nat.factorial 48 : ℚ) * (2*48+1 : ℚ))
      ≤ (4:ℚ)^(2*48+1) / (2^48 * (Nat.factorial 48 : ℚ) * (2*48+1 : ℚ)) :=
        div_le_div_of_nonneg_right h1 h2.le
    _ ≤ 1/10^19 := by norm_num

/-! ## §9.3 Regime B -/

/-- **Regime B**: `tailHi ≤ tailHiFix.hi/D` for `p/q > 4`. -/
theorem tailHi_le_tailHiFix_of_ge (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) (hp4 : 4*q < p) :
    tailHi ((p:ℚ)/q) ≤ ((tailHiFix p q).hi : ℚ) / (fixD : ℚ) := by
  have hqR : (0:ℚ) < (q:ℚ) := by exact_mod_cast hq
  have hpR : (0:ℚ) < (p:ℚ) := by
    have : (0:ℤ) < p := by omega
    exact_mod_cast this
  have hr4 : ¬ ((p:ℚ)/q ≤ 4) := by
    intro h
    have h1 := (div_le_iff₀ hqR).mp h
    have h2 : (4:ℚ)*(q:ℚ) < (p:ℚ) := by exact_mod_cast hp4
    linarith
  have hp4q : ¬ p ≤ 4*q := by omega
  have hval : tailHi ((p:ℚ)/q)
      = ((1 + ((p:ℚ)/q)^2/400)^200)⁻¹ * ((p:ℚ)/q)⁻¹ * ((2*398943 : ℚ)/1000000) := by
    rw [tailHi, if_neg hr4]
    unfold expNegHiQ invSqrtTwoPiHi
    push_cast
    ring
  rw [hval]
  rw [tailHiFix, if_neg hp4q]
  have hpow := powHi_sound p q hp hq
  have hpowlo : 0 < (powHi p q).lo := lt_of_lt_of_le fixD_pos (powHi_lo_ge p q hp hq)
  have hinv1 : FSound (Finv (powHi p q)) ((1 + ((p:ℚ)/q)^2/400)^200)⁻¹ :=
    Finv_sound hpow hpowlo
  have hpoint : FSound (pointFix p q) ((p:ℚ)/q) :=
    ⟨taylorT0_lo p q hq, taylorT0_hi p q hq⟩
  have hinv2 : FSound (Finv (pointFix p q)) ((p:ℚ)/q)⁻¹ :=
    Finv_sound hpoint (pointFix_lo_pos p q hq hp4)
  have hmul := FmulNN_sound hinv1 hinv2
    (Finv_lo_nonneg _ (powHi_hi_pos p q hp hq))
    (Finv_lo_nonneg _ (pointFix_hi_pos p q hq hp4))
  have hscale := Fscale_sound (p := 2*398943) (q := 1000000)
    (by norm_num) (by norm_num) hmul
  simpa only [Int.cast_mul, Int.cast_ofNat] using hscale.2


/-! ## §9.4 Regime A -/

theorem pointSound (c : ℤ) : FSound (⟨c, c⟩ : Fix) ((c:ℚ)/(fixD:ℚ)) := by
  constructor <;> simp [FSound]

theorem oneSound : FSound (⟨fixD, fixD⟩ : Fix) 1 := by
  have h := pointSound fixD
  rwa [div_self (by exact_mod_cast (ne_of_gt fixD_pos) : (fixD:ℚ) ≠ 0)] at h

/-- **Regime A**: `tailHi ≤ tailHiFix.hi/D` for `p/q ≤ 4`. -/
theorem tailHi_le_tailHiFix_of_le (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) (hp4 : p ≤ 4*q) :
    tailHi ((p:ℚ)/q) ≤ ((tailHiFix p q).hi : ℚ) / (fixD : ℚ) := by
  have hqR : (0:ℚ) < (q:ℚ) := by exact_mod_cast hq
  have hr0 : (0:ℚ) ≤ (p:ℚ)/q := by positivity
  have hr4 : (p:ℚ)/q ≤ 4 := by
    rw [div_le_iff₀ hqR]
    exact_mod_cast hp4
  have hval : tailHi ((p:ℚ)/q)
      = 1 - ((2*398941 : ℚ)/1000000) *
          (taylorJQ 48 ((p:ℚ)/q) - taylorEQ 48 ((p:ℚ)/q)) := by
    rw [tailHi, if_pos hr4]
    unfold invSqrtTwoPiLo
    push_cast
    ring
  rw [hval]
  rw [tailHiFix, if_pos hp4]
  have hsig := taylorInterval_sound 48 p q hp hq
  have hE := taylorEQ_le_ehi ((p:ℚ)/q) hr0 hr4
  have hsub : FSound (Fsub (taylorInterval 48 p q) ⟨ehiZ, ehiZ⟩)
      (taylorJQ 48 ((p:ℚ)/q) - (ehiZ:ℚ)/(fixD:ℚ)) :=
    Fsub_sound hsig (pointSound ehiZ)
  have hscale : FSound (Fscale 797882 1000000 (Fsub (taylorInterval 48 p q) ⟨ehiZ, ehiZ⟩))
      ((taylorJQ 48 ((p:ℚ)/q) - (ehiZ:ℚ)/(fixD:ℚ)) * (797882/1000000)) :=
    Fscale_sound (by norm_num) (by norm_num) hsub
  have hfinal : FSound (Fsub ⟨fixD, fixD⟩
      (Fscale 797882 1000000 (Fsub (taylorInterval 48 p q) ⟨ehiZ, ehiZ⟩)))
      (1 - (taylorJQ 48 ((p:ℚ)/q) - (ehiZ:ℚ)/(fixD:ℚ)) * (797882/1000000)) :=
    Fsub_sound oneSound hscale
  have hmono : (1 - ((2*398941 : ℚ)/1000000) *
        (taylorJQ 48 ((p:ℚ)/q) - taylorEQ 48 ((p:ℚ)/q)))
      ≤ 1 - (taylorJQ 48 ((p:ℚ)/q) - (ehiZ:ℚ)/(fixD:ℚ)) * (797882/1000000) := by
    have heq : ((2*398941 : ℚ)/1000000) = (797882:ℚ)/1000000 := by norm_num
    have hle : taylorEQ 48 ((p:ℚ)/q) ≤ (ehiZ:ℚ)/(fixD:ℚ) := hE
    rw [heq]
    nlinarith [hle]
  exact hmono.trans hfinal.2

/-- **Regime A**: `tailLoFix.lo/D ≤ tailLo`. -/
theorem tailLoFix_le_tailLo_of_le (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) (hp4 : p ≤ 4*q) :
    ((tailLoFix p q).lo : ℚ) / (fixD : ℚ) ≤ tailLo ((p:ℚ)/q) := by
  have hqR : (0:ℚ) < (q:ℚ) := by exact_mod_cast hq
  have hr0 : (0:ℚ) ≤ (p:ℚ)/q := by positivity
  have hr4 : (p:ℚ)/q ≤ 4 := by
    rw [div_le_iff₀ hqR]
    exact_mod_cast hp4
  have hval : tailLo ((p:ℚ)/q)
      = 1 - ((2*398943 : ℚ)/1000000) *
          (taylorJQ 48 ((p:ℚ)/q) + taylorEQ 48 ((p:ℚ)/q)) := by
    rw [tailLo, if_pos hr4]
    unfold invSqrtTwoPiHi
    push_cast
    ring
  rw [hval]
  rw [tailLoFix, if_pos hp4]
  have hsig := taylorInterval_sound 48 p q hp hq
  have hE := taylorEQ_le_ehi ((p:ℚ)/q) hr0 hr4
  have hadd : FSound (Fadd (taylorInterval 48 p q) ⟨ehiZ, ehiZ⟩)
      (taylorJQ 48 ((p:ℚ)/q) + (ehiZ:ℚ)/(fixD:ℚ)) :=
    Fadd_sound hsig (pointSound ehiZ)
  have hscale : FSound (Fscale 797886 1000000 (Fadd (taylorInterval 48 p q) ⟨ehiZ, ehiZ⟩))
      ((taylorJQ 48 ((p:ℚ)/q) + (ehiZ:ℚ)/(fixD:ℚ)) * (797886/1000000)) :=
    Fscale_sound (by norm_num) (by norm_num) hadd
  have hfinal : FSound (Fsub ⟨fixD, fixD⟩
      (Fscale 797886 1000000 (Fadd (taylorInterval 48 p q) ⟨ehiZ, ehiZ⟩)))
      (1 - (taylorJQ 48 ((p:ℚ)/q) + (ehiZ:ℚ)/(fixD:ℚ)) * (797886/1000000)) :=
    Fsub_sound oneSound hscale
  have hmono : 1 - (taylorJQ 48 ((p:ℚ)/q) + (ehiZ:ℚ)/(fixD:ℚ)) * (797886/1000000)
      ≤ 1 - ((2*398943 : ℚ)/1000000) *
        (taylorJQ 48 ((p:ℚ)/q) + taylorEQ 48 ((p:ℚ)/q)) := by
    have heq : ((2*398943 : ℚ)/1000000) = (797886:ℚ)/1000000 := by norm_num
    have hle : taylorEQ 48 ((p:ℚ)/q) ≤ (ehiZ:ℚ)/(fixD:ℚ) := hE
    rw [heq]
    nlinarith [hle]
  exact hfinal.1.trans hmono


/-! ## §9.6 The real targets -/

/-- **Real upper bound**: `gaussTailAbs (p/q) ≤ tailHiFix.hi/D`. -/
theorem tailHi_le_tailHiFix (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) :
    gaussTailAbs ((((p:ℚ)/q : ℚ)) : ℝ)
      ≤ ((((tailHiFix p q).hi : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
  have hr0 : (0:ℚ) ≤ (p:ℚ)/q := by positivity
  have h1 : gaussTailAbs ((((p:ℚ)/q : ℚ)) : ℝ) ≤ ((tailHi ((p:ℚ)/q) : ℚ) : ℝ) :=
    (gaussTail_bounds ((p:ℚ)/q) hr0).2
  have h2 : tailHi ((p:ℚ)/q) ≤ ((tailHiFix p q).hi : ℚ)/(fixD:ℚ) := by
    by_cases h : p ≤ 4*q
    · exact tailHi_le_tailHiFix_of_le p q hp hq h
    · exact tailHi_le_tailHiFix_of_ge p q hp hq (by omega)
  have h2R : ((tailHi ((p:ℚ)/q) : ℚ) : ℝ)
      ≤ ((((tailHiFix p q).hi : ℚ) / (fixD : ℚ) : ℚ) : ℝ) := by
    exact_mod_cast h2
  exact h1.trans h2R

/-- **Real lower bound (Regime A)**: `tailLoFix.lo/D ≤ gaussTailAbs (p/q)` for `p/q ≤ 4`. -/
theorem tailLoFix_le_gaussTail_of_le (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) (hp4 : p ≤ 4*q) :
    ((((tailLoFix p q).lo : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
      ≤ gaussTailAbs ((((p:ℚ)/q : ℚ)) : ℝ) := by
  have hr0 : (0:ℚ) ≤ (p:ℚ)/q := by positivity
  have h1 : ((tailLo ((p:ℚ)/q) : ℚ) : ℝ) ≤ gaussTailAbs ((((p:ℚ)/q : ℚ)) : ℝ) :=
    (gaussTail_bounds ((p:ℚ)/q) hr0).1
  have h2 : ((tailLoFix p q).lo : ℚ)/(fixD:ℚ) ≤ tailLo ((p:ℚ)/q) :=
    tailLoFix_le_tailLo_of_le p q hp hq hp4
  have h2R : ((((tailLoFix p q).lo : ℚ) / (fixD : ℚ) : ℚ) : ℝ) ≤ ((tailLo ((p:ℚ)/q) : ℚ) : ℝ) := by
    exact_mod_cast h2
  exact h2R.trans h1

/-! ## §9.5 Regime B lower bound (factored form, pure `ℚ`) -/

/-- The point interval `(200·2q² − p²)/(200·2q²)` used by `powLo`. -/
def pointFixLo (p q : ℤ) : Fix :=
  ⟨(200*(2*q*q) - p*p) * fixD / (200*(2*q*q)),
   ceilDivZ ((200*(2*q*q) - p*p) * fixD) (200*(2*q*q))⟩

theorem powBaseLo_sound (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) :
    FSound (pointFixLo p q) (1 - ((p:ℚ)/q)^2/2/200) := by
  have had : (0:ℤ) < 200*(2*q*q) := by nlinarith [hq]
  have hD : (0:ℚ) < (fixD:ℚ) := by exact_mod_cast fixD_pos
  have hadQ : (0:ℚ) < ((200*(2*q*q) : ℤ) : ℚ) := by exact_mod_cast had
  have heq : (((200*(2*q*q) - p*p) : ℤ) : ℚ) / ((200*(2*q*q) : ℤ) : ℚ)
      = 1 - ((p:ℚ)/q)^2/2/200 := by
    push_cast
    field_simp
    try ring
  constructor
  · simp only [pointFixLo]
    rw [div_le_iff₀ hD, ← heq, div_mul_eq_mul_div]
    have h := Int.ediv_mul_le ((200*(2*q*q) - p*p) * fixD) (b := 200*(2*q*q)) (ne_of_gt had)
    have h' : ((((200*(2*q*q) - p*p) * fixD) / (200*(2*q*q)) : ℤ) : ℚ)
        * ((200*(2*q*q) : ℤ) : ℚ) ≤ (((200*(2*q*q) - p*p) : ℤ) : ℚ) * (fixD:ℚ) := by
      exact_mod_cast h
    rw [le_div_iff₀ hadQ]
    linarith
  · simp only [pointFixLo]
    rw [le_div_iff₀ hD, ← heq, div_mul_eq_mul_div]
    simpa only [Int.cast_mul] using
      le_ceilDivZ_rat ((200*(2*q*q) - p*p) * fixD) (200*(2*q*q)) had

/-- **The clamped `powLo` bound**: `powLo` encloses `expNegLoQ (r²/2)`. -/
theorem powLo_sound (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) :
    FSound (powLo p q) (expNegLoQ (((p:ℚ)/q)^2/2)) := by
  by_cases hx : ((p:ℚ)/q)^2/2 < 200
  · have h : p*p < 200*(2*q*q) := by
      have h2 : ((p:ℚ)/q)^2 < 400 := by nlinarith
      rw [div_pow, div_lt_iff₀ (by positivity : (0:ℚ) < (q:ℚ)^2)] at h2
      have h3 : ((p*p : ℤ) : ℚ) < ((200*(2*q*q) : ℤ) : ℚ) := by
        push_cast
        nlinarith
      exact_mod_cast h3
    rw [expNegLoQ, if_pos hx, powLo, if_pos h]
    have hbase := powBaseLo_sound p q hp hq
    have hnn : 0 ≤ (pointFixLo p q).lo := by
      simp only [pointFixLo]
      exact Int.ediv_nonneg (Int.mul_nonneg (by nlinarith [h]) (le_of_lt fixD_pos)) (by nlinarith [hq])
    change FSound (FpowNN 200 (pointFixLo p q)) ((1 - ((p:ℚ)/q)^2/2/200)^200)
    exact FpowNN_sound (n := 200) hbase hnn
  · have h : ¬ p*p < 200*(2*q*q) := by
      intro hc
      apply hx
      have h2 : ((p*p : ℤ) : ℚ) < ((200*(2*q*q) : ℤ) : ℚ) := by exact_mod_cast hc
      rw [show ((p:ℚ)/q)^2/2 = (p:ℚ)^2/((q:ℚ)^2*2) by ring]
      rw [div_lt_iff₀ (by positivity : (0:ℚ) < (q:ℚ)^2*2)]
      push_cast at h2 ⊢
      nlinarith
    rw [expNegLoQ, if_neg hx, powLo, if_neg h]
    unfold FSound
    constructor <;> norm_num

theorem powLo_lo_nonneg (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) : 0 ≤ (powLo p q).lo := by
  unfold powLo
  by_cases h : p*p < 200*(2*q*q)
  · rw [if_pos h]
    apply FpowNN_lo_nonneg
    exact Int.ediv_nonneg (Int.mul_nonneg (by nlinarith [h]) (le_of_lt fixD_pos)) (by nlinarith [hq])
  · rw [if_neg h]

/-- **Regime B lower bound** for the factored `tailLo` (pure `ℚ`). -/
theorem tailLo_le_tailLoFix_of_ge (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) (hp4 : 4*q < p) :
    ((tailLoFix p q).lo : ℚ) / (fixD : ℚ) ≤ tailLo ((p:ℚ)/q) := by
  have hqR : (0:ℚ) < (q:ℚ) := by exact_mod_cast hq
  have hr4 : ¬ ((p:ℚ)/q ≤ 4) := by
    intro h
    have h1 := (div_le_iff₀ hqR).mp h
    have h2 : (4:ℚ)*(q:ℚ) < (p:ℚ) := by exact_mod_cast hp4
    linarith
  have hp4q : ¬ p ≤ 4*q := by omega
  have hpR : (0:ℚ) < (p:ℚ) := by
    exact_mod_cast (by omega : (0:ℤ) < p)
  have hrpos : (0:ℚ) < (p:ℚ)/q := div_pos hpR hqR
  by_cases h200 : p*p < 200*(2*q*q)
  · have hx200 : ((p:ℚ)/q)^2/2 < 200 := by
      have h2 : ((p*p : ℤ) : ℚ) < ((200*(2*q*q) : ℤ) : ℚ) := by exact_mod_cast h200
      have hq2 : (0:ℚ) < (q:ℚ)^2 := by positivity
      have h1 : ((p:ℚ)/q)^2 < 400 := by
        rw [div_pow, div_lt_iff₀ hq2]
        push_cast at h2 ⊢
        nlinarith
      linarith
    rw [tailLo, if_neg hr4, expNegLoQ, if_pos hx200, tailLoFix, if_neg hp4q]
    have hval : (2 * invSqrtTwoPiLo * ((1 - ((p:ℚ)/q)^2/2/200)^200) * ((15/16 : ℚ) / ((p:ℚ)/q)))
        = 2 * (398941/1000000) * ((1 - ((p:ℚ)/q)^2/2/200)^200) * ((15/16 : ℚ) / ((p:ℚ)/q)) := by
      unfold invSqrtTwoPiLo
      ring
    rw [hval]
    have hpoint : FSound (pointFix p q) ((p:ℚ)/q) :=
      ⟨taylorT0_lo p q hq, taylorT0_hi p q hq⟩
    have hinv : FSound (Finv (pointFix p q)) ((p:ℚ)/q)⁻¹ :=
      Finv_sound hpoint (pointFix_lo_pos p q hq hp4)
    have hscale15 : FSound (Fscale 15 16 (Finv (pointFix p q)))
        ((15/16) * ((p:ℚ)/q)⁻¹) := by
      simpa only [mul_comm, Int.cast_ofNat] using
        Fscale_sound (p := 15) (q := 16) (by norm_num) (by norm_num) hinv
    have hnn : 0 ≤ (Fscale 15 16 (Finv (pointFix p q))).lo := by
      unfold Fscale
      apply Int.ediv_nonneg
      · apply Int.mul_nonneg
        · exact Finv_lo_nonneg _ (pointFix_hi_pos p q hq hp4)
        · norm_num
      · norm_num
    have hpow := powLo_sound p q hp hq
    have hpow' : FSound (powLo p q) ((1 - ((p:ℚ)/q)^2/2/200)^200) := by
      simpa only [expNegLoQ, if_pos hx200] using hpow
    have hmul := FmulNN_sound hpow' hscale15 (powLo_lo_nonneg p q hp hq) hnn
    have hscale := Fscale_sound (p := 2*398941) (q := 1000000)
      (by norm_num) (by norm_num) hmul
    have hval2 : ((1 - ((p:ℚ)/q)^2/2/200)^200) * ((15/16) * ((p:ℚ)/q)⁻¹) * ((2*398941:ℚ)/1000000)
        = 2 * (398941/1000000) * ((1 - ((p:ℚ)/q)^2/2/200)^200) * ((15/16 : ℚ)/((p:ℚ)/q)) := by
      rw [div_eq_mul_inv]
      ring
    rw [← hval2]
    simpa only [Int.cast_mul, Int.cast_ofNat] using hscale.1
  · have hx200 : ¬ ((p:ℚ)/q)^2/2 < 200 := by
      intro hc
      apply h200
      have hq2 : (0:ℚ) < (q:ℚ)^2 := by positivity
      have h1 : ((p:ℚ)/q)^2 < 400 := by nlinarith
      rw [div_pow, div_lt_iff₀ hq2] at h1
      have h2 : ((p*p : ℤ) : ℚ) < ((200*(2*q*q) : ℤ) : ℚ) := by
        push_cast
        nlinarith
      exact_mod_cast h2
    have hfix0 : (tailLoFix p q).lo = 0 := by
      rw [tailLoFix, if_neg hp4q]
      have hpow0 : powLo p q = ⟨0, 0⟩ := by
        unfold powLo
        rw [if_neg h200]
      rw [hpow0]
      simp [FmulNN, Fscale]
    rw [hfix0, tailLo, if_neg hr4, expNegLoQ, if_neg hx200]
    norm_num

/-- **Real lower bound (both regimes)**: `tailLoFix.lo/D ≤ gaussTailAbs (p/q)`. -/
theorem tailLoFix_le_gaussTail (p q : ℤ) (hp : 0 ≤ p) (hq : 0 < q) :
    ((((tailLoFix p q).lo : ℚ) / (fixD : ℚ) : ℚ) : ℝ)
      ≤ gaussTailAbs ((((p:ℚ)/q : ℚ)) : ℝ) := by
  have hr0 : (0:ℚ) ≤ (p:ℚ)/q := by positivity
  have h1 : ((tailLo ((p:ℚ)/q) : ℚ) : ℝ) ≤ gaussTailAbs ((((p:ℚ)/q : ℚ)) : ℝ) :=
    (gaussTail_bounds ((p:ℚ)/q) hr0).1
  have h2 : ((tailLoFix p q).lo : ℚ)/(fixD:ℚ) ≤ tailLo ((p:ℚ)/q) := by
    by_cases h : p ≤ 4*q
    · exact tailLoFix_le_tailLo_of_le p q hp hq h
    · exact tailLo_le_tailLoFix_of_ge p q hp hq (by omega)
  have h2R : ((((tailLoFix p q).lo : ℚ) / (fixD : ℚ) : ℚ) : ℝ) ≤ ((tailLo ((p:ℚ)/q) : ℚ) : ℝ) := by
    exact_mod_cast h2
  exact h2R.trans h1

end SteinGate
