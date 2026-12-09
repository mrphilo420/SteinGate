/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# d=2 full regression against Zimmerman (1993) ω̄² (paper #11, Part I)

**Purpose.** `D2ZimmermanRegressionTheorem.lean` (Part VI) found that
Zimmerman's (1993) 4-corner origin-invariant statistic ω̄² averages over the
rotation group C4, while `omegaBarSqD` at `d = 2` averages over the
independent-axis-reflection group `(ℤ/2)²`; it left open whether the two
non-matching corners are genuinely inequivalent, or whether some other
relation holds — flagged in `evidence_map.md` as "no clean scalar or
algebraic correction relates them term-by-term."

**Correction, this session.** That "genuinely different" framing is wrong.
Zimmerman's rotation corners `F̂*_{n,2}`/`F̂*_{n,4}` swap the roles of `u_i`
and `v_i` inside his eq. (2)-shaped single-corner formula (his corner `m=2`
uses argument pair `(v_i, 1-u_i)`; corner `m=4` uses `(1-v_i, u_i)`). But the
eq. (2) formula
`ω²(p,q) = (1/n)ΣΣ{1-max(pᵢ,pⱼ)}{1-max(qᵢ,qⱼ)} - (1/2)Σ(1-pᵢ²)(1-qᵢ²) + n/9`
is *symmetric under swapping the whole argument pair*, `ω²(p,q) = ω²(q,p)`
— trivially, by commutativity of real multiplication applied inside each
sum (`mul_comm`, nothing deeper). This project's "reflect-`u`-only" corner
uses argument pair `(1-u_i, v_i)`; Zimmerman's `m=2` uses `(v_i, 1-u_i)` —
the same pair, swapped. So `ω²_2 = ω²_reflectU` *exactly*, for every finite
sample, and symmetrically `ω²_4 = ω²_reflectV`. Averaging all four corners:
Zimmerman's ω̄² and `omegaBarSqD` at `d=2` are the *same statistic*, not
merely related on 2 of 4 corners. Verified independently, before
formalizing: symbolically (the `mul_comm` argument above) and numerically
(concrete 1- and 3-point samples, both giving exact floating-point equality
to machine precision).

**What this file proves.** The clean route avoids re-deriving the
rotation-vs-reflection correspondence corner-by-corner: `omegaBarSqD`'s own
assembled computing formula (`omegaBarSqD_computing_formula`,
`GeneralDCvMOmegaBarComputingFormula.lean`) is evaluated directly at `d=2`
by summing the 4 explicit corners of `Corner 2 = Fin 2 → Bool`, and the
resulting closed form is shown to match Zimmerman's own already-assembled
eq. (3) computing formula (p.47) term for term:

  `ω̄² = (1/(4n)) ΣΣᵢⱼ (1-|uᵢ-uⱼ|)(1-|vᵢ-vⱼ|)
        - (1/2) Σᵢ(uᵢ²-uᵢ-1/2)(vᵢ²-vᵢ-1/2) + n/9`.

**Main result.** `omegaBarSqD_eq_zimmerman_eq3` — `n · omegaBarSqD X`
(the `d=2` case, `n`-scaled to match Zimmerman's own convention, as in
`D2ZimmermanRegressionTheorem.lean`'s two partial theorems) equals eq. (3)
exactly, for every sample in the unit square. This supersedes and fully
closes the "d=2 regression theorem" row of paper #11's hypothesis ledger:
what was scoped as a partial 2-of-4-corner result is in fact a full
equivalence. -/
import Mathlib
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.GeneralDCvMComputingFormula
import SteinGate.CvM.GeneralDCvMGeneralCorner
import SteinGate.CvM.GeneralDCvMOmegaBarComputingFormula
import SteinGate.CvM.D2ZimmermanRegressionTheorem

open MeasureTheory intervalIntegral SteinGate

namespace SteinGate

/-- The "reflect coordinate 0 only" corner of `Corner 2`. -/
def cReflU : Corner 2 := ![true, false]

/-- The "reflect coordinate 1 only" corner of `Corner 2`. -/
def cReflV : Corner 2 := ![false, true]

private lemma cReflU_zero : cReflU 0 = true := rfl
private lemma cReflU_one : cReflU 1 = false := rfl
private lemma cReflV_zero : cReflV 0 = false := rfl
private lemma cReflV_one : cReflV 1 = true := rfl

/-- `Corner 2` has exactly the four elements `c0 2`, `cReflU`, `cReflV`,
    `cBoth 2` — the two single-axis reflections together with the identity
    and the double reflection already named in
    `D2ZimmermanRegressionTheorem.lean`. -/
private lemma corner2_univ :
    (Finset.univ : Finset (Corner 2)) = {c0 2, cReflU, cReflV, cBoth 2} := by
  decide

/-- `pairFactorAvg` at `d=2`, explicit closed form: the average of the four
    corners' `pairFactorGen` collapses to the product of two independent
    per-coordinate `(1-max+min)/2 = (1-|·|)/2` averages, since `Corner 2`'s
    four elements independently range over the two coordinates. -/
private lemma pairFactorAvg_d2 (a b : Fin 2 → ℝ) :
    pairFactorAvg a b = (1 - |a 0 - b 0|) * (1 - |a 1 - b 1|) / 4 := by
  have hmaxmin : ∀ x y : ℝ, 1 - max (1 - x) (1 - y) = min x y := by
    intro x y
    rcases le_total x y with h | h
    · rw [min_eq_left h, show max (1-x) (1-y) = 1 - x from by rw [max_eq_left]; linarith]; ring
    · rw [min_eq_right h, show max (1-x) (1-y) = 1 - y from by rw [max_eq_right]; linarith]; ring
  have habs : ∀ x y : ℝ, (1 - max x y) + min x y = 1 - |x - y| := by
    intro x y
    rcases le_total x y with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]; ring
  unfold pairFactorAvg
  rw [corner2_univ]
  have h04 : (2:ℝ)^2 = 4 := by norm_num
  rw [h04]
  have hc0 : pairFactorGen (c0 2) a b = (1 - max (a 0) (b 0)) * (1 - max (a 1) (b 1)) := by
    have e0 : reflectCoord (c0 2) a 0 = a 0 := by unfold reflectCoord c0; rfl
    have e0' : reflectCoord (c0 2) b 0 = b 0 := by unfold reflectCoord c0; rfl
    have e1 : reflectCoord (c0 2) a 1 = a 1 := by unfold reflectCoord c0; rfl
    have e1' : reflectCoord (c0 2) b 1 = b 1 := by unfold reflectCoord c0; rfl
    unfold pairFactorGen
    rw [Fin.prod_univ_two, e0, e0', e1, e1']
  have hcU : pairFactorGen cReflU a b = (min (a 0) (b 0)) * (1 - max (a 1) (b 1)) := by
    have e0 : reflectCoord cReflU a 0 = 1 - a 0 := by unfold reflectCoord cReflU; rfl
    have e0' : reflectCoord cReflU b 0 = 1 - b 0 := by unfold reflectCoord cReflU; rfl
    have e1 : reflectCoord cReflU a 1 = a 1 := by unfold reflectCoord cReflU; rfl
    have e1' : reflectCoord cReflU b 1 = b 1 := by unfold reflectCoord cReflU; rfl
    unfold pairFactorGen
    rw [Fin.prod_univ_two, e0, e0', e1, e1', hmaxmin (a 0) (b 0)]
  have hcV : pairFactorGen cReflV a b = (1 - max (a 0) (b 0)) * (min (a 1) (b 1)) := by
    have e0 : reflectCoord cReflV a 0 = a 0 := by unfold reflectCoord cReflV; rfl
    have e0' : reflectCoord cReflV b 0 = b 0 := by unfold reflectCoord cReflV; rfl
    have e1 : reflectCoord cReflV a 1 = 1 - a 1 := by unfold reflectCoord cReflV; rfl
    have e1' : reflectCoord cReflV b 1 = 1 - b 1 := by unfold reflectCoord cReflV; rfl
    unfold pairFactorGen
    rw [Fin.prod_univ_two, e0, e0', e1, e1', hmaxmin (a 1) (b 1)]
  have hcBoth : pairFactorGen (cBoth 2) a b = (min (a 0) (b 0)) * (min (a 1) (b 1)) := by
    have e0 : reflectCoord (cBoth 2) a 0 = 1 - a 0 := by unfold reflectCoord cBoth; rfl
    have e0' : reflectCoord (cBoth 2) b 0 = 1 - b 0 := by unfold reflectCoord cBoth; rfl
    have e1 : reflectCoord (cBoth 2) a 1 = 1 - a 1 := by unfold reflectCoord cBoth; rfl
    have e1' : reflectCoord (cBoth 2) b 1 = 1 - b 1 := by unfold reflectCoord cBoth; rfl
    unfold pairFactorGen
    rw [Fin.prod_univ_two, e0, e0', e1, e1', hmaxmin (a 0) (b 0), hmaxmin (a 1) (b 1)]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hc0, hcU, hcV, hcBoth]
  have key0 := habs (a 0) (b 0)
  have key1 := habs (a 1) (b 1)
  have hfactor : (1 - max (a 0) (b 0)) * (1 - max (a 1) (b 1))
      + (min (a 0) (b 0) * (1 - max (a 1) (b 1))
        + ((1 - max (a 0) (b 0)) * min (a 1) (b 1) + min (a 0) (b 0) * min (a 1) (b 1)))
      = ((1 - max (a 0) (b 0)) + min (a 0) (b 0)) * ((1 - max (a 1) (b 1)) + min (a 1) (b 1)) := by
    ring
  rw [hfactor, key0, key1]

/-- `crossFactorAvg` at `d=2`, explicit closed form: analogous to
    `pairFactorAvg_d2`, collapsing to the product of two independent
    per-coordinate averages `(1+2x-2x²)/4 = -(x²-x-1/2)/2`. -/
private lemma crossFactorAvg_d2 (a : Fin 2 → ℝ) :
    crossFactorAvg a = (a 0 ^ 2 - a 0 - 1/2) * (a 1 ^ 2 - a 1 - 1/2) / 4 := by
  unfold crossFactorAvg
  rw [corner2_univ]
  have h04 : (2:ℝ)^2 = 4 := by norm_num
  rw [h04]
  have hc0 : crossFactorGen (c0 2) a = (1 - (a 0)^2) * (1 - (a 1)^2) / 4 := by
    have e0 : reflectCoord (c0 2) a 0 = a 0 := by unfold reflectCoord c0; rfl
    have e1 : reflectCoord (c0 2) a 1 = a 1 := by unfold reflectCoord c0; rfl
    unfold crossFactorGen
    rw [Fin.prod_univ_two, e0, e1]; ring
  have hcU : crossFactorGen cReflU a = (1 - (1 - a 0)^2) * (1 - (a 1)^2) / 4 := by
    have e0 : reflectCoord cReflU a 0 = 1 - a 0 := by unfold reflectCoord cReflU; rfl
    have e1 : reflectCoord cReflU a 1 = a 1 := by unfold reflectCoord cReflU; rfl
    unfold crossFactorGen
    rw [Fin.prod_univ_two, e0, e1]; ring
  have hcV : crossFactorGen cReflV a = (1 - (a 0)^2) * (1 - (1 - a 1)^2) / 4 := by
    have e0 : reflectCoord cReflV a 0 = a 0 := by unfold reflectCoord cReflV; rfl
    have e1 : reflectCoord cReflV a 1 = 1 - a 1 := by unfold reflectCoord cReflV; rfl
    unfold crossFactorGen
    rw [Fin.prod_univ_two, e0, e1]; ring
  have hcBoth : crossFactorGen (cBoth 2) a = (1 - (1 - a 0)^2) * (1 - (1 - a 1)^2) / 4 := by
    have e0 : reflectCoord (cBoth 2) a 0 = 1 - a 0 := by unfold reflectCoord cBoth; rfl
    have e1 : reflectCoord (cBoth 2) a 1 = 1 - a 1 := by unfold reflectCoord cBoth; rfl
    unfold crossFactorGen
    rw [Fin.prod_univ_two, e0, e1]; ring
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hc0, hcU, hcV, hcBoth]
  ring

/-- **Full d=2 regression theorem.** `n · omegaBarSqD X` (Zimmerman's own
    `n`-scaling convention, matching `D2ZimmermanRegressionTheorem.lean`'s
    partial theorems) equals Zimmerman's (1993) eq. (3) computing formula
    for ω̄² *exactly*, for any `n` sample points in the unit square. This is
    a full equivalence, not merely a match on 2 of the 4 corners: Zimmerman's
    rotation-group-averaged ω̄² and this project's reflection-group-averaged
    `omegaBarSqD` are the *same statistic* at `d=2`, despite averaging over
    different-looking corner constructions — see the file docstring for why
    (the eq.-(2) single-corner formula is symmetric under swapping its two
    coordinate arguments, which is exactly what reconciles Zimmerman's
    rotation corners with this project's reflection corners). -/
theorem omegaBarSqD_eq_zimmerman_eq3 {n : ℕ} (X : Fin n → Fin 2 → ℝ)
    (hX : InCube X) :
    (n:ℝ) * omegaBarSqD X =
      (1/(4*(n:ℝ))) * ∑ i : Fin n, ∑ j : Fin n,
        (1 - |X i 0 - X j 0|) * (1 - |X i 1 - X j 1|)
      - (1/2) * ∑ i : Fin n, (X i 0 ^ 2 - X i 0 - 1/2) * (X i 1 ^ 2 - X i 1 - 1/2)
      + (n:ℝ)/9 := by
  have hcf := omegaBarSqD_computing_formula X hX
  rw [hcf]
  simp_rw [pairFactorAvg_d2, crossFactorAvg_d2]
  have h9 : ((1:ℝ)/3)^2 = 1/9 := by norm_num
  rw [h9]
  have hsum1 : ∑ i : Fin n, ∑ j : Fin n,
      (1 - |X i 0 - X j 0|) * (1 - |X i 1 - X j 1|) / 4
      = (∑ i : Fin n, ∑ j : Fin n, (1 - |X i 0 - X j 0|) * (1 - |X i 1 - X j 1|)) / 4 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_div]
  have hsum2 : ∑ i : Fin n,
      (X i 0 ^ 2 - X i 0 - 1/2) * (X i 1 ^ 2 - X i 1 - 1/2) / 4
      = (∑ i : Fin n, (X i 0 ^ 2 - X i 0 - 1/2) * (X i 1 ^ 2 - X i 1 - 1/2)) / 4 := by
    rw [Finset.sum_div]
  rw [hsum1, hsum2]
  by_cases hn : n = 0
  · subst hn; simp
  · have hnR : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp
    ring

end SteinGate
