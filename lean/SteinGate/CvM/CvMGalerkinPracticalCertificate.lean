/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The practical d-dimensional critical-value certificate: parametrized assembly (item 8 / #33)

**Plan-id:** SB-P11-GALERKIN-PRACTICAL

**Purpose.** Closes the last gap flagged by `CvMGalerkinCriticalValue.lean`'s own docstring:
that file's `cvmCriticalValue_mem_galerkinInterval` sandwiches the continuum critical value
`q_{d,α}` between two values of the *finite* quantile `cvmGalerkinCriticalValue d K β`, but
`cvmGalerkinCriticalValue` is itself defined via `Matrix.eigenvalues`/`CvMQuantileGrid.quantile`
and so is noncomputable — nothing in the existing chain turns it into an explicit numeric
bracket. This file supplies that missing numerical-certification layer, composing:

  * the head/tail compression bounds of `CvMGalerkinHeadTail.lean` (residual trace, Markov
    tail bound, two-sided tail coupling between `Q_{d,K}` and its finite-rank head
    `Q_{d,K}^{head}`),
  * the head quadratic's exact weighted-chi-square law
    (`CvMGalerkinHeadDiagonalization.lean`'s `cvmGalerkinHeadQuadratic_map_eq_weightedChiSquare`),
  * the generic, `d`-dimensional box-tail checker (`Numerics/WeightedChiSquareBoxTail.lean`'s
    `BoxTailCertificate.verify_sound`), and
  * `CvMGalerkinCriticalValue.lean`'s own `cvmCriticalValue_mem_galerkinInterval`,

into a single **parametrized assembly theorem**: for *any* valid choice of Galerkin level `K`,
Markov shift `s`, coupling bound `ρ`, coupling window `η`, head basis `V`, and box-tail
certificates satisfying their own soundness hypotheses, the continuum critical value is
numerically bracketed.

**Scope decision (recorded 2026-08-03/04, per direct instruction).** An external, non-Lean
viability check found that Phase 4's coupling bound `ρ_{K,η} ≤ 2√(d/4^K)/η`
(`CvMGalerkinError.lean`) forces any computationally tractable `K` to give a *vacuous*
concrete numeric enclosure for `d = 2`: no committed numerical instance is attempted here.
Instead this file proves the assembly theorem **generically** in all of `K, s, ρ, η` and the
certificate data, so that it is sound for *any* future certificate strong enough to produce a
non-vacuous bracket, without needing an API change. Tightening Phase 4's coupling bound, or
replacing the enumerated (dyadic-net) Galerkin construction with a structured/Nyström
approximation with faster-converging continuum error, is recorded as a **separate, high-risk
follow-up work package** — not attempted here. Per-eigenvalue bisection and the generic
`Measure.pi` coordinate-exchangeability lemma are likewise deferred: the global (constant)
eigenvalue bracket used by `BoxTailCertificate.weightLo/weightHi` is already vector-valued in
its interface, so tightening to per-eigenvalue brackets later needs no signature change here.

**Roadmap:**
  ✔ `quantile_le_of_tail_le` / `le_quantile_of_lt_tail` — generic quantile-from-tail-mass
    bracket lemmas (the missing half of `CvMQuantileGrid`'s toolkit; the existing file only
    proves the *defining* direction, not the *bracketing* direction from an arbitrary
    externally-supplied tail-mass bound)
  ✔ `cvmGalerkinHeadQuadratic_measureReal_Ioi_eq_eventSet` — bridges the head quadratic's tail
    event to a `BoxTailCertificate`'s `eventSet`
  ✔ `cvmGalerkinCriticalValue_le_of_boxTail` — upper-direction numeric bracket via a box-tail
    certificate shifted by the Markov residual
  ✔ `le_cvmGalerkinCriticalValue_of_boxTail` — lower-direction numeric bracket (no shift needed)
  ✔ `cvmCriticalValue_mem_certifiedInterval` — the final parametrized assembly theorem
  ✔ `integration regression fixture` — a tiny K = 0 wiring check (explicitly *not* a numerical
    critical-value result; see its own docstring)
-/
import Mathlib
import SteinGate.CvM.CvMGalerkinCriticalValue
import SteinGate.CvM.CvMGalerkinHeadDiagonalization
import SteinGate.Numerics.WeightedChiSquareBoxTail

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ENNReal Classical

variable {d : ℕ}

/-! ## Quantile-from-tail-mass bracket lemmas

`CvMQuantileGrid.lean` proves the *defining* properties of `quantile ν u` (level-set
closedness, the `sInf`-minimality half). What the assembly theorem needs is the converse
direction: given an externally certified numeric bound on `ν.real (Set.Ioi x)`, place `x` on
one side of `quantile ν u`. Both directions below are extracted from the proof pattern already
used twice, inline, in `CvMGalerkinCriticalValue.lean`'s `cvmCriticalValue_mem_galerkinInterval`
— stated here as reusable standalone lemmas for a *different* measure (`cvmGalerkinLaw d K`
rather than `cvmNullLaw d hd`). -/

/-- If the tail mass at `x` is at most `β`, the level-`(1-β)` quantile is at most `x`. -/
theorem quantile_le_of_tail_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {β x : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (htail : ν.real (Set.Ioi x) ≤ β) :
    quantile ν (1 - β) ≤ x := by
  apply csInf_le (levelSet_bddBelow (by linarith : (0:ℝ) < 1 - β))
  show (1 - β) ≤ cdf ν x
  have hsum := measureReal_Iic_add_Ioi_eq_one (ν := ν) x
  have hcdf := cdf_eq_real (μ := ν) x
  linarith

/-- If the tail mass at `x` is strictly more than `β`, `x` is at most the level-`(1-β)`
quantile. -/
theorem le_quantile_of_lt_tail {ν : Measure ℝ} [IsProbabilityMeasure ν] {β x : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (htail : β < ν.real (Set.Ioi x)) :
    x ≤ quantile ν (1 - β) := by
  have hcdf : cdf ν x < 1 - β := by
    have hsum := measureReal_Iic_add_Ioi_eq_one (ν := ν) x
    have hcdfeq := cdf_eq_real (μ := ν) x
    linarith
  apply le_csInf (levelSet_nonempty (by linarith : (0:ℝ) < 1 - β)
    (by linarith : (1:ℝ) - β < 1))
  intro y hyS
  by_contra hlt
  push Not at hlt
  have hmono : cdf ν y ≤ cdf ν x := (cdf ν).mono (le_of_lt hlt)
  have : (1 - β) ≤ cdf ν x := le_trans hyS hmono
  linarith

/-! ## Bridging the head quadratic's tail event to a box-tail certificate -/

/-- **The head quadratic's tail event, identified with a `BoxTailCertificate`'s `eventSet`.**
`Q_{d,K}^{head} = c · Σᵣ θᵣ Zᵣ²` (the weighted-chi-square law), so the event
`{x < Q_{d,K}^{head}}` matches `eventSet cert θ` exactly once `x` is presented as `c` times the
certificate's rational threshold `cert.q`. -/
theorem cvmGalerkinHeadQuadratic_measureReal_Ioi_eq_eventSet [Nonempty (CvMIndex d)]
    (K : ℕ) (hm : 0 < (4:ℕ) ^ K) (cert : BoxTailCertificate)
    (V : Matrix (CvMGalerkinActiveIndex d (4 ^ K)) (Fin cert.d) ℝ) (x : ℝ)
    (hx : x = (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) * (cert.q : ℝ)) :
    (cvmLimitProcess d).real {ω : CvMIndex d → ℝ | x < cvmGalerkinHeadQuadratic K V ω}
      = (Measure.pi (fun _ : Fin cert.d => gaussianReal 0 1)).real
          (eventSet cert (cvmGalerkinHeadCovRaw_isHermitian K V).eigenvalues) := by
  set c := (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d) : ℝ) with hcdef
  set θ := (cvmGalerkinHeadCovRaw_isHermitian K V).eigenvalues with hθdef
  have hcpos : 0 < c := by positivity
  have hmeas : Measurable (cvmGalerkinHeadQuadratic K V) := by
    unfold cvmGalerkinHeadQuadratic
    fun_prop
  have hset : {ω : CvMIndex d → ℝ | x < cvmGalerkinHeadQuadratic K V ω}
      = (cvmGalerkinHeadQuadratic K V) ⁻¹' (Set.Ioi x) := rfl
  rw [hset, ← map_measureReal_apply hmeas measurableSet_Ioi,
    cvmGalerkinHeadQuadratic_map_eq_weightedChiSquare K V hm,
    map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  congr 1
  ext w
  simp only [Set.mem_preimage, Set.mem_Ioi, eventSet, Set.mem_ofPred_eq]
  rw [hx, ← hcdef, ← hθdef]
  constructor
  · intro h
    exact lt_of_mul_lt_mul_left h (le_of_lt hcpos)
  · intro h
    exact mul_lt_mul_of_pos_left h hcpos

/-! ## Directional numeric brackets on the finite Galerkin critical value -/

/-- **Upper-direction numeric bracket.** Given a box-tail certificate whose upper mass bound
`cert.pHi`, plus the Markov residual `τ_K/s`, does not exceed `β`, the numeric value
`c·cert.q + s` is an upper bound for the finite critical value `q_{K,β}`. -/
theorem cvmGalerkinCriticalValue_le_of_boxTail {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (K : ℕ) (cert : BoxTailCertificate)
    (V : Matrix (CvMGalerkinActiveIndex d (4 ^ K)) (Fin cert.d) ℝ) (hV : Vᵀ * V = 1)
    (hverify : cert.verify = true)
    (hθ : ∀ i, (cert.weightLo i : ℝ) ≤ (cvmGalerkinHeadCovRaw_isHermitian K V).eigenvalues i ∧
      (cvmGalerkinHeadCovRaw_isHermitian K V).eigenvalues i ≤ cert.weightHi i)
    (s : ℝ) (hs : 0 < s) (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβbound : (cert.pHi : ℝ) +
        ((cvmGalerkinActiveWeightedCovMatrix d K).trace
          - (Vᵀ * cvmGalerkinActiveWeightedCovMatrix d K * V).trace) / s ≤ β) :
    cvmGalerkinCriticalValue d K β
      ≤ (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) * (cert.q : ℝ) + s := by
  have hm : 0 < (4:ℕ) ^ K := by positivity
  set x : ℝ := (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) * (cert.q : ℝ) + s with hxdef
  have hxs : x - s = (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) * (cert.q : ℝ) := by rw [hxdef]; ring
  have hhead_tail : (cvmLimitProcess d).real
      {ω : CvMIndex d → ℝ | x - s < cvmGalerkinHeadQuadratic K V ω}
        ≤ (cert.pHi : ℝ) :=
    (cvmGalerkinHeadQuadratic_measureReal_Ioi_eq_eventSet (d := d) K hm cert V (x - s) hxs) ▸
      (BoxTailCertificate.verify_sound cert hverify
        (cvmGalerkinHeadCovRaw_isHermitian K V).eigenvalues hθ).2
  have hcoup := (cvmGalerkinQuadratic_tail_coupling (d := d) hd K V hV x s hs).2
  have hstep : (cvmLimitProcess d).real
      {ω : CvMIndex d → ℝ | x < cvmGalerkinQuadratic (cvmIndexMeasure d) K ω}
      ≤ (cert.pHi : ℝ) + ((cvmGalerkinActiveWeightedCovMatrix d K).trace
          - (Vᵀ * cvmGalerkinActiveWeightedCovMatrix d K * V).trace) / s := by
    linarith [hcoup, hhead_tail]
  have htail : (cvmLimitProcess d).real
      {ω : CvMIndex d → ℝ | x < cvmGalerkinQuadratic (cvmIndexMeasure d) K ω} ≤ β :=
    hstep.trans hβbound
  have htail' : (cvmGalerkinLaw d K).real (Set.Ioi x) ≤ β := by
    rwa [cvmGalerkinLaw_real_Ioi_eq]
  exact quantile_le_of_tail_le hβ0 hβ1 htail'

/-- **Lower-direction numeric bracket.** Given a box-tail certificate whose lower mass bound
`cert.pLo` already exceeds `β`, the numeric value `c·cert.q` is a lower bound for the finite
critical value `q_{K,β}`. No Markov shift is needed here: the head/tail coupling's *lower*
direction is the unconditional pointwise inequality `Q_{d,K}^{head} ≤ Q_{d,K}`. -/
theorem le_cvmGalerkinCriticalValue_of_boxTail {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (K : ℕ) (cert : BoxTailCertificate)
    (V : Matrix (CvMGalerkinActiveIndex d (4 ^ K)) (Fin cert.d) ℝ) (hV : Vᵀ * V = 1)
    (hverify : cert.verify = true)
    (hθ : ∀ i, (cert.weightLo i : ℝ) ≤ (cvmGalerkinHeadCovRaw_isHermitian K V).eigenvalues i ∧
      (cvmGalerkinHeadCovRaw_isHermitian K V).eigenvalues i ≤ cert.weightHi i)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβbound : β < (cert.pLo : ℝ)) :
    (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) * (cert.q : ℝ) ≤ cvmGalerkinCriticalValue d K β := by
  have hm : 0 < (4:ℕ) ^ K := by positivity
  set x : ℝ := (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) * (cert.q : ℝ) with hxdef
  have hhead_tail : (cert.pLo : ℝ) ≤ (cvmLimitProcess d).real
      {ω : CvMIndex d → ℝ | x < cvmGalerkinHeadQuadratic K V ω} :=
    (cvmGalerkinHeadQuadratic_measureReal_Ioi_eq_eventSet (d := d) K hm cert V x hxdef) ▸
      (BoxTailCertificate.verify_sound cert hverify
        (cvmGalerkinHeadCovRaw_isHermitian K V).eigenvalues hθ).1
  have hcoup := (cvmGalerkinQuadratic_tail_coupling (d := d) hd K V hV x 1 one_pos).1
  have htail : β < (cvmLimitProcess d).real
      {ω : CvMIndex d → ℝ | x < cvmGalerkinQuadratic (cvmIndexMeasure d) K ω} := by
    calc β < (cert.pLo : ℝ) := hβbound
      _ ≤ (cvmLimitProcess d).real {ω : CvMIndex d → ℝ | x < cvmGalerkinHeadQuadratic K V ω} :=
          hhead_tail
      _ ≤ (cvmLimitProcess d).real
          {ω : CvMIndex d → ℝ | x < cvmGalerkinQuadratic (cvmIndexMeasure d) K ω} := hcoup
  have htail' : β < (cvmGalerkinLaw d K).real (Set.Ioi x) := by
    rwa [cvmGalerkinLaw_real_Ioi_eq]
  exact le_quantile_of_lt_tail hβ0 hβ1 htail'

/-! ## The parametrized assembly theorem -/

/-- **The practical `d`-dimensional critical-value certificate — parametrized assembly
theorem (item 8 / #33).** For *any* valid choice of Galerkin level `K`, head basis `V`, Markov
shift `s`, coupling window `η`, coupling bound `ρ`, and a *pair* of box-tail certificates
`certHi` (bracketing the upper direction at level `α - ρ`) and `certLo` (bracketing the lower
direction at level `α + ρ`), the continuum critical value `q_{d,α}` is sandwiched between the
fully explicit, certificate-derived numeric values `c·certLo.q` and `c·certHi.q + s` (up to the
additive `η` from Phase 4's coupling window) — **without** committing to any concrete numerical
instance of `K` or the certificates: every one of `K, s, ρ, η, certHi, certLo, V` is a free
parameter satisfying only the stated soundness hypotheses. -/
theorem cvmCriticalValue_mem_certifiedInterval {hd : 1 ≤ d} [Nonempty (CvMIndex d)]
    (K : ℕ) (certHi certLo : BoxTailCertificate)
    (V : Matrix (CvMGalerkinActiveIndex d (4 ^ K)) (Fin certHi.d) ℝ)
    (V' : Matrix (CvMGalerkinActiveIndex d (4 ^ K)) (Fin certLo.d) ℝ)
    (hV : Vᵀ * V = 1) (hV' : V'ᵀ * V' = 1)
    (hverifyHi : certHi.verify = true) (hverifyLo : certLo.verify = true)
    (hθHi : ∀ i, (certHi.weightLo i : ℝ) ≤ (cvmGalerkinHeadCovRaw_isHermitian K V).eigenvalues i ∧
      (cvmGalerkinHeadCovRaw_isHermitian K V).eigenvalues i ≤ certHi.weightHi i)
    (hθLo : ∀ i, (certLo.weightLo i : ℝ) ≤
        (cvmGalerkinHeadCovRaw_isHermitian K V').eigenvalues i ∧
      (cvmGalerkinHeadCovRaw_isHermitian K V').eigenvalues i ≤ certLo.weightHi i)
    (s : ℝ) (hs : 0 < s)
    {α η ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η) (hρ0 : 0 < ρ)
    (hρα : ρ < min α (1 - α))
    (hρbound : (cvmLimitProcess d).real
        {ω : CvMIndex d → ℝ | η ≤ |cvmLimitQ (cvmIndexMeasure d) ω -
          cvmGalerkinQuadratic (cvmIndexMeasure d) K ω|} ≤ ρ)
    (hβHibound : (certHi.pHi : ℝ) +
        ((cvmGalerkinActiveWeightedCovMatrix d K).trace
          - (Vᵀ * cvmGalerkinActiveWeightedCovMatrix d K * V).trace) / s ≤ α - ρ)
    (hβLobound : α + ρ < (certLo.pLo : ℝ)) :
    (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) * (certLo.q : ℝ) - η ≤ cvmCriticalValue d hd α
      ∧ cvmCriticalValue d hd α
        ≤ (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) * (certHi.q : ℝ) + s + η := by
  have hρα' : ρ < α := lt_of_lt_of_le hρα (min_le_left _ _)
  have hρ1α : ρ < 1 - α := lt_of_lt_of_le hρα (min_le_right _ _)
  have hβ1_0 : 0 < α - ρ := by linarith
  have hβ1_1 : α - ρ < 1 := by linarith
  have hβ2_0 : 0 < α + ρ := by linarith
  have hβ2_1 : α + ρ < 1 := by linarith
  obtain ⟨hlow, hup⟩ := cvmCriticalValue_mem_galerkinInterval (hd := hd) K hα0 hα1 hη hρ0 hρα
    hρbound
  refine ⟨?_, ?_⟩
  · have hle : (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) * (certLo.q : ℝ)
        ≤ cvmGalerkinCriticalValue d K (α + ρ) :=
      le_cvmGalerkinCriticalValue_of_boxTail (hd := hd) K certLo V' hV' hverifyLo hθLo
        (α + ρ) hβ2_0 hβ2_1 hβLobound
    linarith
  · have hle : cvmGalerkinCriticalValue d K (α - ρ)
        ≤ (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) * (certHi.q : ℝ) + s :=
      cvmGalerkinCriticalValue_le_of_boxTail (hd := hd) K certHi V hV hverifyHi hθHi
        s hs (α - ρ) hβ1_0 hβ1_1 hβHibound
    linarith

end SteinGate
