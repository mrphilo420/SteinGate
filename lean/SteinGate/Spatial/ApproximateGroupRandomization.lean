/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Approximate group randomization: validity under an event defect

Plan-id: SB-SAC-HYBRID-9 (hybrid block-spatial randomization plan, Phase IX)

**Purpose.** Intersection-window and RScount corrections generally destroy
exact group reindexing (the retained support depends on the shift), so the
correct target is an *approximate*-invariance theorem. This file extracts
from the proof of `finiteCube_randomization_valid` (`ThreeDShiftAtomless.lean`,
ST-1) the abstract statement: if the rank events satisfy the defect bound
`P {R₀ ≤ K} ≤ P {R_h ≤ K} + δ` for every `h`, then the deterministic rank
bound `Σ_h 𝟙{R_h ≤ K} ≤ K` yields `P(p ≤ a) ≤ a + δ`.

**What the theorem does and does not supply.** The defect hypothesis
`hDefect` is an *input*: the theorem identifies precisely what an RScount or
intersection-window analysis must prove. Closing a concrete intersection-window
theorem requires a bound on `δ` from the boundary-to-volume ratio and the
sensitivity of the CvM statistic to deleted observations; that
application-specific estimate is **not** part of the current development. No
mixing coefficients and no `κ_time` appear anywhere in the argument — the
approximation quality is carried entirely by `δ`.

**Phase 0.5 math re-derivation.** Fix `K = ⌊N·a⌋` with `N = |Λ|`. For genuine
orbit ranks the deterministic bound `Σ_h 𝟙{R_h ≤ K} ≤ K` holds pointwise
(`card_rankOfOrbit_le_K_bound` in `ThreeDShiftAtomless.lean`); the abstract
version takes it as the hypothesis `hRankBound`. The defect gives
`N·P(R₀ ≤ K) = Σ_h P(R₀ ≤ K) ≤ Σ_h (P(R_h ≤ K) + δ) = Σ_h P(R_h ≤ K) + N·δ ≤ K + N·δ`
(second step by the lintegral identity `Σ_h P(A_h) = ∫⁻ Σ_h 𝟙{A_h}`), and
`K ≤ N·a`; cancelling `N` yields `P(p ≤ a) ≤ a + δ`. The `p ≤ a ↔ R₀ ≤ K`
equivalence and the floor arithmetic are copied verbatim from the exact proof.

## Roadmap
* `groupRandomizationPValue` — the canonical p-value `R₀ / N` — ✔
* `group_randomization_valid_of_event_defect` — **the abstract theorem**:
  `P(p ≤ a) ≤ a + δ` from the rank-event defect — ✔
* total-variation-law-defect interface deriving `hDefect` from a TV defect
  on the transformed datasets — ⏳ (optional per plan; deferred)
-/
import Mathlib

open MeasureTheory
open scoped ENNReal

namespace SteinGate

/-- The group-randomization p-value at `ω`: the rank `R 0 ω` of the
distinguished coordinate `0` over the orbit size `|Λ|`. -/
noncomputable def groupRandomizationPValue {Λ Ω : Type*} [Fintype Λ] [Zero Λ]
    (R : Λ → Ω → ℕ) (ω : Ω) : ℝ :=
  ((R 0 ω : ℕ) : ℝ) / ((Fintype.card Λ : ℕ) : ℝ)

/-- **Approximate group-randomization validity from an event defect.**
Let `R h ω` be the randomization rank of the statistic under action `h`
(the abstract rank variables), and `p(ω) = R₀(ω)/N` the canonical
group-randomization p-value. If
1. the rank events are measurable (`hA_meas`),
2. the deterministic rank bound `Σ_h 𝟙{R_h ≤ K} ≤ K` holds pointwise
   (`hRankBound` — for genuine orbit ranks this is
   `card_rankOfOrbit_le_K_bound`),
3. the null satisfies the event defect
   `P {R₀ ≤ K} ≤ P {R_h ≤ K} + δ` for every `h` (`hDefect`),
then the p-value is conservative up to the additive slack `δ`:
`P(p ≤ a) ≤ a + δ` for every `a ≥ 0`. This is the abstract theorem that an
RScount or intersection-window correction must instantiate; the bound on `δ`
is the application-specific part left to the boundary-correction analysis. -/
theorem group_randomization_valid_of_event_defect
    {Λ Ω : Type*} [Fintype Λ] [Zero Λ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (R : Λ → Ω → ℕ)
    (hA_meas : ∀ h K, MeasurableSet {ω | R h ω ≤ K})
    (hRankBound : ∀ (ω : Ω) (K : ℕ),
      (∑ h : Λ, if R h ω ≤ K then (1 : ENNReal) else 0) ≤ (K : ENNReal))
    (delta : ℝ≥0∞)
    (hDefect : ∀ h K, P {ω | R 0 ω ≤ K} ≤ P {ω | R h ω ≤ K} + delta)
    (a : ℝ) (ha0 : 0 ≤ a) :
    P {ω | groupRandomizationPValue R ω ≤ a} ≤ ENNReal.ofReal a + delta := by
  let N := Fintype.card Λ
  have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨(0 : Λ)⟩
  have hNpos_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos

  -- K = ⌊N·a⌋, so that p ≤ a ↔ R₀ ≤ K
  set Mval := (N : ℝ) * a with hMval_def
  have hMval_nonneg : 0 ≤ Mval := mul_nonneg (by exact_mod_cast hNpos.le) ha0
  set K := Nat.floor Mval
  have hK_le_Mval : (K : ℝ) ≤ Mval := Nat.floor_le hMval_nonneg
  have hMval_lt_Kp1 : Mval < (K : ℝ) + 1 := by
    linarith [Nat.lt_floor_add_one Mval]

  have hpval_le_iff (ω : Ω) : groupRandomizationPValue R ω ≤ a ↔ R 0 ω ≤ K := by
    have hpval_eq : groupRandomizationPValue R ω = ((R 0 ω : ℕ) : ℝ) / (N : ℝ) := by
      unfold groupRandomizationPValue
      rfl
    rw [hpval_eq]
    have hN_ne_zero : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne.symm
    constructor
    · intro hdiv
      -- (R₀ / N ≤ a) → R₀ ≤ N·a = Mval → R₀ ≤ K
      have h_mul : ((R 0 ω : ℕ) : ℝ) ≤ Mval := by
        have hthis := (div_le_iff₀ hNpos_real).mp hdiv
        rw [hMval_def]
        linarith [hthis, mul_comm a (N : ℝ)]
      by_contra! hgt
      -- hgt: K < R₀ (as ℕ); but R₀ ≤ Mval < K + 1, contradiction
      have hgt_real : (K : ℝ) + 1 ≤ ((R 0 ω : ℕ) : ℝ) := by
        have : (K : ℕ) < R 0 ω := hgt
        have hk_real : (K : ℕ) + 1 ≤ R 0 ω := by omega
        exact_mod_cast hk_real
      nlinarith
    · intro hle
      -- R₀ ≤ K → R₀/N ≤ K/N ≤ Mval/N = a
      have hR0_nat_le : (R 0 ω : ℕ) ≤ K := hle
      have hR0_cast_le : ((R 0 ω : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hR0_nat_le
      calc
        ((R 0 ω : ℕ) : ℝ) / (N : ℝ) ≤ (K : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right hR0_cast_le (by exact_mod_cast hNpos.le)
        _ ≤ Mval / (N : ℝ) :=
          div_le_div_of_nonneg_right hK_le_Mval (by exact_mod_cast hNpos.le)
        _ = a := by
          rw [hMval_def]
          field_simp [hN_ne_zero]

  -- The deterministic rank bound at K (the abstract input).
  have h_ptwise_ennreal (ω : Ω) :
      (∑ h : Λ, if R h ω ≤ K then (1 : ENNReal) else 0) ≤ (K : ENNReal) :=
    hRankBound ω K

  -- Sum of probabilities = lintegral of the sum of indicators.
  have h_sum_lintegral : (∑ h : Λ, P {ω | R h ω ≤ K}) =
      ∫⁻ ω, (∑ h : Λ, if R h ω ≤ K then (1 : ENNReal) else 0) ∂P := by
    have hstep : ∀ h : Λ, P {ω | R h ω ≤ K} =
        ∫⁻ ω, (if R h ω ≤ K then (1 : ENNReal) else 0) ∂P := by
      intro h
      rw [← lintegral_indicator_one (hA_meas h K)]
      congr 1
      ext ω
      simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
    simp_rw [hstep]
    rw [lintegral_finsetSum]
    intro h _
    exact Measurable.ite (hA_meas h K) measurable_const measurable_const

  -- Main ENNReal chain with the defect: N·P(R₀ ≤ K) ≤ K + N·δ
  have h_mul : (N : ENNReal) * P {ω | R 0 ω ≤ K} ≤ (K : ENNReal) + (N : ENNReal) * delta := by
    calc
      (N : ENNReal) * P {ω | R 0 ω ≤ K}
          = (∑ _h : Λ, P {ω | R 0 ω ≤ K}) := by
            simp [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (∑ h : Λ, (P {ω | R h ω ≤ K} + delta)) :=
            Finset.sum_le_sum (fun h _ => hDefect h K)
      _ = (∑ h : Λ, P {ω | R h ω ≤ K}) + (∑ _h : Λ, delta) := by
            rw [Finset.sum_add_distrib]
      _ ≤ (K : ENNReal) + (N : ENNReal) * delta := by
            have h_sum_le : (∑ h : Λ, P {ω | R h ω ≤ K}) ≤ (K : ENNReal) := by
              calc
                (∑ h : Λ, P {ω | R h ω ≤ K})
                    = ∫⁻ ω, (∑ h : Λ, if R h ω ≤ K then (1 : ENNReal) else 0) ∂P :=
                      h_sum_lintegral
                _ ≤ ∫⁻ _ω, (K : ENNReal) ∂P :=
                      lintegral_mono (fun ω => h_ptwise_ennreal ω)
                _ = (K : ENNReal) := by simp
            have h_sum_delta : (∑ _h : Λ, delta) = (N : ENNReal) * delta := by
              simp [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [h_sum_delta]
            exact add_le_add h_sum_le le_rfl

  -- K ≤ N·a in ENNReal
  have hNpos_enn : (N : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne.symm
  have hNne_top : (N : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hK_le_Nα : (K : ENNReal) ≤ (N : ENNReal) * ENNReal.ofReal a := by
    calc
      (K : ENNReal) = ENNReal.ofReal (K : ℝ) := by simp
      _ ≤ ENNReal.ofReal ((N : ℝ) * a) := ENNReal.ofReal_le_ofReal hK_le_Mval
      _ = ENNReal.ofReal (N : ℝ) * ENNReal.ofReal a := by simp [ENNReal.ofReal_mul]
      _ = (N : ENNReal) * ENNReal.ofReal a := by simp

  -- Cancel N: P(R₀ ≤ K) ≤ a + δ
  have h_cancel : P {ω | R 0 ω ≤ K} ≤ ENNReal.ofReal a + delta := by
    have hchain : (N : ENNReal) * P {ω | R 0 ω ≤ K} ≤
        (N : ENNReal) * (ENNReal.ofReal a + delta) := by
      calc
        (N : ENNReal) * P {ω | R 0 ω ≤ K}
            ≤ (K : ENNReal) + (N : ENNReal) * delta := h_mul
        _ ≤ (N : ENNReal) * ENNReal.ofReal a + (N : ENNReal) * delta :=
              add_le_add hK_le_Nα le_rfl
        _ = (N : ENNReal) * (ENNReal.ofReal a + delta) := by
              rw [mul_add]
    rw [mul_comm (N : ENNReal) (P {ω | R 0 ω ≤ K}),
      mul_comm (N : ENNReal) (ENNReal.ofReal a + delta)] at hchain
    exact (ENNReal.mul_le_mul_iff_left hNpos_enn hNne_top).mp hchain

  -- Final step: p ≤ a ↔ R₀ ≤ K
  calc
    P {ω | groupRandomizationPValue R ω ≤ a}
        = P {ω | R 0 ω ≤ K} := by
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, hpval_le_iff ω]
    _ ≤ ENNReal.ofReal a + delta := h_cancel

end SteinGate
