/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# The Chazottes–Collet–Külske–Redig martingale-difference covariance route (M2c)

**Goal.** *Formalize the finite-index martingale-difference / coupling route to the
`FoellmerCovarianceHypothesis`-shaped covariance bound, following Chazottes, Collet, Külske,
Redig (2007), "Concentration inequalities for random fields via coupling," Probab. Theory
Relat. Fields 137, 201–225 — an alternative to `FoellmerEstimate.lean`'s DLR-tower-property
route (Föllmer 1982's own argument).*

## Why this route, and what it buys

For `Cov_p(f, g)` (not the harder single-function concentration question), the martingale
telescoping decomposition `g − E_p[g] = Σᵢ Vᵢ` (Doob decomposition along an enumeration of the
sites) gives, via **orthogonality of martingale differences** (no coupling needed for this part —
pure tower property + the conditional-expectation pull-out property):

    Cov_p(f, g) = Σᵢ E_p[Vᵢᶠ · Vᵢᵍ]

so `|Cov_p(f,g)| ≤ Σᵢ ‖Vᵢᶠ‖∞ · ‖Vᵢᵍ‖∞`, and Chazottes et al.'s coupling-matrix bound
`|Vᵢ| ≤ (D·∇g)ᵢ` (their eqs 2–5) then gives the Efron–Stein/Föllmer-shaped conclusion
`|Cov_p(f,g)| ≤ Σᵢ (D∇f)ᵢ(D∇g)ᵢ` — reached via coupling instead of Föllmer's Lemma 2.3
DLR-tower induction.

This file builds the **always-true skeleton** (works for *any* finite, strictly-positive density
`p`, no Gibbs/coupling content needed yet): the multi-site conditional-expectation operator
`avgOver`, its one-step and general tower properties, the martingale decomposition along an
enumeration of a finite index set, and the resulting telescoping identity. This mirrors
`FoellmerEstimate.lean`'s own scope-building pattern (build the general mechanism first, isolate
the genuinely deep Gibbs-specific estimate as a clearly-flagged separate piece).

## What is NOT yet in this file (honest scope boundary)

The **per-site coupling bound** `|Vᵢ| ≤ (D·∇g)ᵢ` (Chazottes et al.'s eqs 2–5, using a maximal
coupling of two conditional distributions differing at one site) and the resulting
**orthogonality-based covariance bound** are not yet built here. For a finite alphabet the
maximal coupling needed is elementary (`1 − Σₛ min(P s, Q s)`, no Strassen/Kantorovich–Rubinstein
machinery required), but is left for a follow-up pass. This file's payoff is the martingale
skeleton (decomposition + orthogonality), which is unconditionally true and does not depend on
any Gibbs-specific structure of `p` at all.

**Reference.** J.-R. Chazottes, P. Collet, C. Külske, F. Redig (2007), "Concentration
inequalities for random fields via coupling," *Probab. Theory Relat. Fields* **137**, 201–225.
-/
import Mathlib
import SteinGate.Coupling.FoellmerEstimate

namespace SteinGate

open scoped Classical BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {S : Type*} [Fintype S] [Nonempty S]

section AvgOver

variable (p : FinConfig ι S → ℝ)

/-- **`y` agrees with `x` off the finset `K`**: every coordinate of `y` outside `K` matches `x`'s.
`K` is thought of as the "free"/averaged-over sites; `Kᶜ` is the conditioned-on ("past") part. -/
def AgreesOff (K : Finset ι) (x y : FinConfig ι S) : Prop := ∀ j, j ∉ K → y j = x j

/-- **The unnormalized `p`-mass of configurations agreeing with `x` off `K`, at `y`.** -/
noncomputable def avgWeight (K : Finset ι) (x y : FinConfig ι S) : ℝ :=
  if AgreesOff K x y then p y else 0

/-- **The `p`-mass of the "off-`K` fixed at `x`" fiber.** -/
noncomputable def avgNorm (K : Finset ι) (x : FinConfig ι S) : ℝ :=
  ∑ y : FinConfig ι S, avgWeight p K x y

/-- **The multi-site conditional expectation**: the `p`-average of `g` over configurations
agreeing with `x` off `K` (i.e., conditioning on the off-`K` part of `x`, averaging over the
`K`-part). `K = univ` gives the unconditional expectation; `K = ∅` gives `g x` itself. -/
noncomputable def avgOver (K : Finset ι) (x : FinConfig ι S) (g : FinConfig ι S → ℝ) : ℝ :=
  (∑ y : FinConfig ι S, avgWeight p K x y * g y) / avgNorm p K x

theorem agreesOff_refl (K : Finset ι) (x : FinConfig ι S) : AgreesOff K x x := fun _ _ => rfl

/-- **`avgWeight`/`avgNorm`/`avgOver` depend on `x` only through its off-`K` part.** -/
theorem avgWeight_indep_of_agree (K : Finset ι) (x x' y : FinConfig ι S)
    (hxx' : ∀ j, j ∉ K → x j = x' j) : avgWeight p K x y = avgWeight p K x' y := by
  unfold avgWeight AgreesOff
  have heq : (∀ j, j ∉ K → y j = x j) ↔ (∀ j, j ∉ K → y j = x' j) := by
    constructor
    · intro h j hj; rw [h j hj, hxx' j hj]
    · intro h j hj; rw [h j hj, ← hxx' j hj]
  by_cases h : ∀ j, j ∉ K → y j = x j
  · rw [ite_eq_left h, ite_eq_left (heq.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (heq.mpr h'))]

theorem avgNorm_indep_of_agree (K : Finset ι) (x x' : FinConfig ι S)
    (hxx' : ∀ j, j ∉ K → x j = x' j) : avgNorm p K x = avgNorm p K x' := by
  unfold avgNorm
  exact Finset.sum_congr rfl fun y _ => avgWeight_indep_of_agree p K x x' y hxx'

theorem avgOver_indep_of_agree (K : Finset ι) (x x' : FinConfig ι S)
    (hxx' : ∀ j, j ∉ K → x j = x' j) (g : FinConfig ι S → ℝ) :
    avgOver p K x g = avgOver p K x' g := by
  unfold avgOver
  rw [avgNorm_indep_of_agree p K x x' hxx']
  congr 1
  exact Finset.sum_congr rfl fun y _ => by
    rw [avgWeight_indep_of_agree p K x x' y hxx']

theorem avgWeight_nonneg (hp_pos : ∀ x, 0 < p x) (K : Finset ι) (x y : FinConfig ι S) :
    0 ≤ avgWeight p K x y := by
  unfold avgWeight; split_ifs; · exact (hp_pos y).le
  · exact le_refl 0

theorem avgNorm_pos (hp_pos : ∀ x, 0 < p x) (K : Finset ι) (x : FinConfig ι S) :
    0 < avgNorm p K x := by
  unfold avgNorm
  have hx : AgreesOff K x x := agreesOff_refl K x
  calc (0:ℝ) < avgWeight p K x x := by unfold avgWeight; rw [ite_eq_left hx]; exact hp_pos x
    _ ≤ ∑ y : FinConfig ι S, avgWeight p K x y :=
      Finset.single_le_sum (fun y _ => avgWeight_nonneg p hp_pos K x y) (Finset.mem_univ x)

/-! ## Boundary cases: `K = ∅` and `K = univ` -/

theorem agreesOff_empty_iff (x y : FinConfig ι S) : AgreesOff (∅ : Finset ι) x y ↔ y = x := by
  unfold AgreesOff
  constructor
  · intro h; funext j; exact h j (Finset.notMem_empty j)
  · intro h j _; rw [h]

theorem avgOver_empty (hp_pos : ∀ x, 0 < p x) (x : FinConfig ι S) (g : FinConfig ι S → ℝ) :
    avgOver p ∅ x g = g x := by
  unfold avgOver avgNorm avgWeight
  have hnum : ∀ y : FinConfig ι S, (if AgreesOff ∅ x y then p y else 0) * g y
      = if y = x then p y * g y else 0 := by
    intro y
    by_cases h : y = x
    · rw [ite_eq_left ((agreesOff_empty_iff x y).mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((agreesOff_empty_iff x y).mp h')), ite_eq_right h, zero_mul]
  have hden : ∀ y : FinConfig ι S, (if AgreesOff ∅ x y then p y else 0)
      = if y = x then p y else 0 := by
    intro y
    by_cases h : y = x
    · rw [ite_eq_left ((agreesOff_empty_iff x y).mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((agreesOff_empty_iff x y).mp h')), ite_eq_right h]
  rw [Finset.sum_congr rfl (fun y _ => hnum y), Finset.sum_congr rfl (fun y _ => hden y)]
  rw [Finset.sum_ite_eq' Finset.univ x (fun y => p y * g y),
    Finset.sum_ite_eq' Finset.univ x (fun y => p y)]
  simp only [Finset.mem_univ, ite_true]
  rw [mul_comm (p x) (g x), mul_div_assoc, div_self (hp_pos x).ne', mul_one]

theorem agreesOff_univ_iff (x y : FinConfig ι S) : AgreesOff (Finset.univ : Finset ι) x y := by
  intro j hj; exact absurd (Finset.mem_univ j) hj

theorem avgOver_univ (hp_sum : ∑ x : FinConfig ι S, p x = 1) (x : FinConfig ι S)
    (g : FinConfig ι S → ℝ) : avgOver p Finset.univ x g = ∑ y : FinConfig ι S, p y * g y := by
  unfold avgOver avgNorm avgWeight
  simp only [agreesOff_univ_iff, ite_true]
  rw [hp_sum, div_one]

/-! ## The one-step tower property

Removing a single site `j` from the free set `K` and re-averaging recovers the same value:
`avgOver p K x (fun y => avgOver p (K.erase j) y g) = avgOver p K x g`. This is the elementary
"average of an average" step the whole multi-step tower property (and hence the martingale
decomposition) is built from. -/

/-- **Splitting `AgreesOff` across an erase**: given `j ∈ K` and `AgreesOff K x y`, agreeing with
`y` off `K.erase j` is the same as agreeing with `x` off `K` *and* matching `y` at site `j`. -/
theorem agreesOff_erase_iff (K : Finset ι) (j : ι) (hj : j ∈ K) (x y z : FinConfig ι S)
    (hxy : AgreesOff K x y) :
    AgreesOff (K.erase j) y z ↔ AgreesOff K x z ∧ z j = y j := by
  unfold AgreesOff
  constructor
  · intro h
    refine ⟨fun i hi => ?_, h j (by simp)⟩
    have hiK : i ∉ K.erase j := fun hi' => hi (Finset.mem_of_mem_erase hi')
    rw [h i hiK, hxy i hi]
  · rintro ⟨h, hzj⟩ i hi
    rw [Finset.mem_erase] at hi
    push Not at hi
    by_cases hiK : i ∈ K
    · have hij : i = j := by by_contra hne; exact absurd hiK (hi hne)
      rw [hij]; exact hzj
    · rw [h i hiK, hxy i hiK]

/-- **The one-step tower property**: removing one site `j ∈ K` from the free set and re-averaging
recovers the same value as averaging over `K` directly. -/
theorem avgOver_erase_tower (hp_pos : ∀ x, 0 < p x) (K : Finset ι) (j : ι) (hj : j ∈ K)
    (x : FinConfig ι S) (g : FinConfig ι S → ℝ) :
    avgOver p K x (fun y => avgOver p (K.erase j) y g) = avgOver p K x g := by
  show (∑ y : FinConfig ι S, avgWeight p K x y * avgOver p (K.erase j) y g) / avgNorm p K x
      = (∑ y : FinConfig ι S, avgWeight p K x y * g y) / avgNorm p K x
  congr 1
  set A : Finset (FinConfig ι S) := Finset.univ.filter (fun y => AgreesOff K x y) with hA_def
  have hweight_eq : ∀ y : FinConfig ι S, avgWeight p K x y
      = if y ∈ A then p y else 0 := by
    intro y
    unfold avgWeight
    by_cases h : AgreesOff K x y
    · rw [ite_eq_left h, ite_eq_left (by simp [hA_def, h])]
    · rw [ite_eq_right h, ite_eq_right (by simp [hA_def, h])]
  have hmem_A : ∀ y : FinConfig ι S, y ∈ A ↔ AgreesOff K x y := by
    intro y; simp [hA_def]
  have hnum_eq : ∑ y : FinConfig ι S, avgWeight p K x y * avgOver p (K.erase j) y g
      = ∑ y ∈ A, p y * avgOver p (K.erase j) y g := by
    have step : ∀ y : FinConfig ι S, avgWeight p K x y * avgOver p (K.erase j) y g
        = if y ∈ A then p y * avgOver p (K.erase j) y g else 0 := by
      intro y; rw [hweight_eq y]; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun y _ => step y), ← Finset.sum_filter, Finset.filter_univ_mem]
  have hnum_eq' : ∑ y : FinConfig ι S, avgWeight p K x y * g y
      = ∑ y ∈ A, p y * g y := by
    have step : ∀ y : FinConfig ι S, avgWeight p K x y * g y
        = if y ∈ A then p y * g y else 0 := by
      intro y; rw [hweight_eq y]; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun y _ => step y), ← Finset.sum_filter, Finset.filter_univ_mem]
  rw [hnum_eq, hnum_eq']
  -- For `y ∈ A`, `avgOver p (K.erase j) y g` depends only on `y j`; group by that value.
  have hval : ∀ y ∈ A, ∀ z : FinConfig ι S,
      avgWeight p (K.erase j) y z = if z ∈ A ∧ z j = y j then p z else 0 := by
    intro y hyA z
    unfold avgWeight
    have hxy : AgreesOff K x y := (hmem_A y).mp hyA
    rw [agreesOff_erase_iff K j hj x y z hxy]
    by_cases h : AgreesOff K x z ∧ z j = y j
    · rw [ite_eq_left h, ite_eq_left ⟨(hmem_A z).mpr h.1, h.2⟩]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨(hmem_A z).mp h'.1, h'.2⟩)]
  have hD_eq : ∀ y ∈ A, avgNorm p (K.erase j) y
      = ∑ z ∈ A.filter (fun z => z j = y j), p z := by
    intro y hyA
    unfold avgNorm
    have step : ∀ z : FinConfig ι S, avgWeight p (K.erase j) y z
        = if z ∈ A.filter (fun z => z j = y j) then p z else 0 := by
      intro z; rw [hval y hyA z]; simp only [Finset.mem_filter]
    rw [Finset.sum_congr rfl (fun z _ => step z), ← Finset.sum_filter, Finset.filter_univ_mem]
  have hN_eq : ∀ y ∈ A, ∑ z : FinConfig ι S, avgWeight p (K.erase j) y z * g z
      = ∑ z ∈ A.filter (fun z => z j = y j), p z * g z := by
    intro y hyA
    have step : ∀ z : FinConfig ι S, avgWeight p (K.erase j) y z * g z
        = if z ∈ A.filter (fun z => z j = y j) then p z * g z else 0 := by
      intro z; rw [hval y hyA z]; simp only [Finset.mem_filter]; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun z _ => step z), ← Finset.sum_filter, Finset.filter_univ_mem]
  have hD_pos : ∀ y ∈ A, 0 < avgNorm p (K.erase j) y :=
    fun y hyA => avgNorm_pos p hp_pos (K.erase j) y
  have hAO_eq : ∀ y ∈ A, avgOver p (K.erase j) y g
      = (∑ z ∈ A.filter (fun z => z j = y j), p z * g z)
        / (∑ z ∈ A.filter (fun z => z j = y j), p z) := by
    intro y hyA
    unfold avgOver
    rw [hN_eq y hyA, hD_eq y hyA]
  -- Group the outer sum over `A` by the value of `y j`, via `Finset.sum_fiberwise`.
  have hfiber : ∀ s : S, ∑ y ∈ A.filter (fun y => y j = s), p y * avgOver p (K.erase j) y g
      = ∑ y ∈ A.filter (fun y => y j = s), p y * g y := by
    intro s
    rcases (A.filter (fun y => y j = s)).eq_empty_or_nonempty with hempty | ⟨y0, hy0⟩
    · rw [hempty]; simp
    · have hy0A : y0 ∈ A := (Finset.mem_filter.mp hy0).1
      have hy0s : y0 j = s := (Finset.mem_filter.mp hy0).2
      set D : ℝ := ∑ z ∈ A.filter (fun z => z j = s), p z with hD_def
      set N : ℝ := ∑ z ∈ A.filter (fun z => z j = s), p z * g z with hN_def
      have hDpos : 0 < D := by
        rw [hD_def]
        calc (0:ℝ) < p y0 := hp_pos y0
          _ ≤ ∑ z ∈ A.filter (fun z => z j = s), p z := Finset.single_le_sum
              (fun z _ => (hp_pos z).le) hy0
      have hconst : ∀ y ∈ A.filter (fun y => y j = s),
          avgOver p (K.erase j) y g = N / D := by
        intro y hy
        have hyA : y ∈ A := (Finset.mem_filter.mp hy).1
        have hys : y j = s := (Finset.mem_filter.mp hy).2
        rw [hAO_eq y hyA, hys]
      calc ∑ y ∈ A.filter (fun y => y j = s), p y * avgOver p (K.erase j) y g
          = ∑ y ∈ A.filter (fun y => y j = s), p y * (N / D) :=
            Finset.sum_congr rfl fun y hy => by rw [hconst y hy]
        _ = (∑ y ∈ A.filter (fun y => y j = s), p y) * (N / D) := by rw [Finset.sum_mul]
        _ = D * (N / D) := by rw [← hD_def]
        _ = N := by field_simp
        _ = ∑ y ∈ A.filter (fun y => y j = s), p y * g y := hN_def
  have hstep : ∑ y ∈ A, p y * avgOver p (K.erase j) y g = ∑ y ∈ A, p y * g y := by
    rw [← Finset.sum_fiberwise A (fun y => y j) (fun y => p y * avgOver p (K.erase j) y g),
      ← Finset.sum_fiberwise A (fun y => y j) (fun y => p y * g y)]
    exact Finset.sum_congr rfl fun s _ => hfiber s
  rw [hstep]

/-! ## The general (multi-step) tower property

For `K' ⊆ K`, averaging over `K'` first and then re-averaging the result over `K` recovers
averaging over `K` directly — the same content as the one-step lemma, but for an arbitrary
number of removed sites. Proved by induction on `K \ K'`, peeling one site off at a time via
`avgOver_erase_tower`. -/

theorem avgOver_tower_aux (hp_pos : ∀ x, 0 < p x) (K : Finset ι) (x : FinConfig ι S) :
    ∀ D : Finset ι, D ⊆ K → ∀ g : FinConfig ι S → ℝ,
      avgOver p K x (fun y => avgOver p (K \ D) y g) = avgOver p K x g := by
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro _ g
    rw [Finset.sdiff_empty]
    show (∑ y : FinConfig ι S, avgWeight p K x y * avgOver p K y g) / avgNorm p K x
        = (∑ y : FinConfig ι S, avgWeight p K x y * g y) / avgNorm p K x
    have hDpos := avgNorm_pos p hp_pos K x
    congr 1
    have hL : ∑ y : FinConfig ι S, avgWeight p K x y * avgOver p K y g
        = avgOver p K x g * avgNorm p K x := by
      have step : ∀ y : FinConfig ι S, avgWeight p K x y * avgOver p K y g
          = avgWeight p K x y * avgOver p K x g := by
        intro y
        by_cases h : AgreesOff K x y
        · rw [avgOver_indep_of_agree p K y x h g]
        · unfold avgWeight; rw [ite_eq_right h, zero_mul, zero_mul]
      rw [Finset.sum_congr rfl (fun y _ => step y), ← Finset.sum_mul]
      unfold avgNorm; ring
    have hR : ∑ y : FinConfig ι S, avgWeight p K x y * g y = avgOver p K x g * avgNorm p K x := by
      unfold avgOver
      rw [div_mul_cancel₀]
      exact hDpos.ne'
    rw [hL, hR]
  | insert j D' hjD' ih =>
    intro hDK g
    have hjK : j ∈ K := hDK (Finset.mem_insert_self j D')
    have hD'K : D' ⊆ K := fun i hi => hDK (Finset.mem_insert_of_mem hi)
    have hjKD' : j ∈ K \ D' := Finset.mem_sdiff.mpr ⟨hjK, hjD'⟩
    have hone_step : ∀ y : FinConfig ι S,
        avgOver p (K \ D') y (fun z => avgOver p ((K \ D').erase j) z g)
          = avgOver p (K \ D') y g :=
      fun y => avgOver_erase_tower p hp_pos (K \ D') j hjKD' y g
    have heq1 := ih hD'K (fun z => avgOver p ((K \ D').erase j) z g)
    have heq2 := ih hD'K g
    have heq3 : avgOver p K x
        (fun y => avgOver p (K \ D') y (fun z => avgOver p ((K \ D').erase j) z g))
        = avgOver p K x (fun y => avgOver p (K \ D') y g) :=
      congrArg (avgOver p K x) (funext hone_step)
    have hKD : K \ insert j D' = (K \ D').erase j := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
      tauto
    rw [hKD, ← heq1, heq3, heq2]

/-- **The general tower property**: for `K' ⊆ K`, conditioning on the coarser `K` after
already conditioning on the finer `K'` recovers the coarser conditional expectation directly. -/
theorem avgOver_tower (hp_pos : ∀ x, 0 < p x) (K K' : Finset ι) (hK'K : K' ⊆ K)
    (x : FinConfig ι S) (g : FinConfig ι S → ℝ) :
    avgOver p K x (fun y => avgOver p K' y g) = avgOver p K x g := by
  have hKK' : K \ (K \ K') = K' := Finset.sdiff_sdiff_eq_self hK'K
  have := avgOver_tower_aux p hp_pos K x (K \ K') Finset.sdiff_subset g
  rwa [hKK'] at this

/-! ## Linearity of `avgOver` in its test function -/

theorem avgOver_sub (K : Finset ι) (x : FinConfig ι S) (f g : FinConfig ι S → ℝ) :
    avgOver p K x (fun y => f y - g y) = avgOver p K x f - avgOver p K x g := by
  unfold avgOver
  rw [← sub_div]
  congr 1
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem avgOver_const_mul (K : Finset ι) (x : FinConfig ι S) (c : ℝ) (g : FinConfig ι S → ℝ) :
    avgOver p K x (fun y => c * g y) = c * avgOver p K x g := by
  show (∑ y : FinConfig ι S, avgWeight p K x y * (c * g y)) / avgNorm p K x
      = c * ((∑ y : FinConfig ι S, avgWeight p K x y * g y) / avgNorm p K x)
  have hnum : ∑ y : FinConfig ι S, avgWeight p K x y * (c * g y)
      = c * ∑ y : FinConfig ι S, avgWeight p K x y * g y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hnum, mul_div_assoc]

/-- **`avgOver p K' · h` is constant on the fiber of `avgOver p K ·`'s own average**, whenever
`K' ⊆ K`: if `w` agrees with `z` off `K'`, the two agree with `x`'s off-`K` part identically. More
directly useful form: if `w` agrees with `z` off `K'`, then any function depending on `w` only
through its off-`K'` part (in particular `avgOver p K'' w h` for `K' ⊆ K''`... ) is unaffected.
This lemma packages the special case needed for the martingale-difference orthogonality: a
difference of two `avgOver`s at levels `K₁ ⊇ K₂ ⊇ K'` is constant across the `K'`-fiber. -/
theorem avgOver_diff_indep_of_agree (K₁ K₂ K' : Finset ι) (hK₂K₁ : K₂ ⊆ K₁) (hK'K₂ : K' ⊆ K₂)
    (z w : FinConfig ι S) (hzw : AgreesOff K' z w) (h : FinConfig ι S → ℝ) :
    avgOver p K₁ w h - avgOver p K₂ w h = avgOver p K₁ z h - avgOver p K₂ z h := by
  have hzw₁ : ∀ i, i ∉ K₁ → w i = z i := fun i hi => hzw i (fun hi' => hi (hK'K₂.trans hK₂K₁ hi'))
  have hzw₂ : ∀ i, i ∉ K₂ → w i = z i := fun i hi => hzw i (fun hi' => hi (hK'K₂ hi'))
  rw [avgOver_indep_of_agree p K₁ w z hzw₁ h, avgOver_indep_of_agree p K₂ w z hzw₂ h]

/-- **`avgOver` only sees `f` on the support of `avgWeight`**: if two test functions agree
wherever `AgreesOff K x ·` holds, `avgOver` can't tell them apart. -/
theorem avgOver_congr (K : Finset ι) (x : FinConfig ι S) (f1 f2 : FinConfig ι S → ℝ)
    (hfg : ∀ w, AgreesOff K x w → f1 w = f2 w) : avgOver p K x f1 = avgOver p K x f2 := by
  unfold avgOver
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold avgWeight
  by_cases h : AgreesOff K x w
  · rw [hfg w h]
  · rw [ite_eq_right h, zero_mul, zero_mul]

end AvgOver

/-! ## The martingale sequence along an enumeration

Fix an enumeration `e : Fin n ≃ ι` of the (finite) index set (`n := Fintype.card ι`). The "free
set at step `k`" is the image of the sites at position `≥ k`; it starts at `univ` (`k = 0`,
nothing conditioned) and shrinks to `∅` (`k = n`, everything conditioned). The martingale
sequence `E_k[g](x) := avgOver p (freeSet e k) x g` is Doob's decomposition of `g` along the
filtration generated by revealing one coordinate at a time, in the order `e 0, e 1, …, e (n-1)`. -/

section Martingale

variable (p : FinConfig ι S → ℝ) {n : ℕ} (e : Fin n ≃ ι)

/-- **The free set at step `k`**: the image under `e` of positions `≥ k`. Decreasing in `k`,
from `univ` (`k = 0`) to `∅` (`k = n`). -/
noncomputable def freeSet (k : ℕ) : Finset ι :=
  (Finset.univ.filter (fun i : Fin n => k ≤ (i : ℕ))).image e

theorem freeSet_zero : freeSet e 0 = Finset.univ := by
  unfold freeSet
  have heq : Finset.univ.filter (fun i : Fin n => (0:ℕ) ≤ (i : ℕ)) = Finset.univ := by
    ext i; simp
  rw [heq]
  exact Finset.image_univ_equiv e

theorem freeSet_eq_empty_of_ge (k : ℕ) (hk : n ≤ k) : freeSet e k = ∅ := by
  unfold freeSet
  have heq : Finset.univ.filter (fun i : Fin n => k ≤ (i : ℕ)) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact not_le.mpr (lt_of_lt_of_le i.isLt hk)
  rw [heq]; simp

theorem freeSet_antitone {k k' : ℕ} (hkk' : k ≤ k') : freeSet e k' ⊆ freeSet e k := by
  unfold freeSet
  intro a ha
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  obtain ⟨i, hi, hia⟩ := ha
  exact ⟨i, le_trans hkk' hi, hia⟩

theorem freeSet_subset_univ (k : ℕ) : freeSet e k ⊆ Finset.univ := Finset.subset_univ _

/-- **The martingale sequence**: `E_k[g](x) := avgOver p (freeSet e k) x g`, the conditional
expectation of `g` given the first `k` revealed coordinates (in the order `e 0, …, e (k-1)`). -/
noncomputable def martExp (k : ℕ) (x : FinConfig ι S) (g : FinConfig ι S → ℝ) : ℝ :=
  avgOver p (freeSet e k) x g

/-- **The martingale difference** `V_k(x) := E_{k+1}[g](x) - E_k[g](x)`. -/
noncomputable def martDiff (k : ℕ) (x : FinConfig ι S) (g : FinConfig ι S → ℝ) : ℝ :=
  martExp p e (k + 1) x g - martExp p e k x g

theorem martExp_zero (x : FinConfig ι S) (hp_sum : ∑ y : FinConfig ι S, p y = 1)
    (g : FinConfig ι S → ℝ) : martExp p e 0 x g = ∑ y : FinConfig ι S, p y * g y := by
  unfold martExp; rw [freeSet_zero]; exact avgOver_univ p hp_sum x g

theorem martExp_n (x : FinConfig ι S) (hp_pos : ∀ x, 0 < p x) (g : FinConfig ι S → ℝ) :
    martExp p e n x g = g x := by
  unfold martExp; rw [freeSet_eq_empty_of_ge e n (le_refl n)]; exact avgOver_empty p hp_pos x g

/-- **The telescoping identity**: `g x` minus its unconditional expectation is the sum of the
martingale differences. -/
theorem martDiff_telescope (x : FinConfig ι S) (hp_pos : ∀ x, 0 < p x)
    (hp_sum : ∑ y : FinConfig ι S, p y = 1) (g : FinConfig ι S → ℝ) :
    g x - (∑ y : FinConfig ι S, p y * g y) = ∑ k ∈ Finset.range n, martDiff p e k x g := by
  have := Finset.sum_range_sub (fun k => martExp p e k x g) n
  rw [martExp_n p e x hp_pos g, martExp_zero p e x hp_sum g] at this
  exact this.symm

/-- **Martingale-difference orthogonality**: for `i < j`, the differences built from two
(possibly different) test functions `f`, `g` are `p`-orthogonal. This is the key structural fact
behind the covariance identity `Cov_p(f,g) = Σₖ E_p[Vₖᶠ·Vₖᵍ]` — no coupling/Gibbs content needed,
only the tower property and linearity already established. -/
theorem martDiff_orthogonal (hp_pos : ∀ x, 0 < p x) (hp_sum : ∑ y : FinConfig ι S, p y = 1)
    {i j : ℕ} (hij : i < j) (f g : FinConfig ι S → ℝ) :
    ∑ x : FinConfig ι S, p x * (martDiff p e i x f * martDiff p e j x g) = 0 := by
  obtain ⟨x0⟩ := (inferInstance : Nonempty (FinConfig ι S))
  -- `E_p[h] = avgOver p univ x0 h` for any `h`, by `avgOver_univ`.
  have hE : ∑ x : FinConfig ι S, p x * (martDiff p e i x f * martDiff p e j x g)
      = avgOver p Finset.univ x0 (fun x => martDiff p e i x f * martDiff p e j x g) :=
    (avgOver_univ p hp_sum x0 _).symm
  rw [hE]
  -- Step 1: tower down to `freeSet e (i+1)`.
  have hstep1 : avgOver p Finset.univ x0 (fun x => martDiff p e i x f * martDiff p e j x g)
      = avgOver p Finset.univ x0 (fun x =>
          avgOver p (freeSet e (i + 1)) x (fun w => martDiff p e i w f * martDiff p e j w g)) :=
    (avgOver_tower p hp_pos Finset.univ (freeSet e (i + 1))
      (freeSet_subset_univ e (i + 1)) x0 _).symm
  rw [hstep1]
  -- Step 2: within `freeSet e (i+1)`, `martDiff p e i` is constant, `martDiff p e j` averages to 0.
  have hzero_inner : ∀ x : FinConfig ι S,
      avgOver p (freeSet e (i + 1)) x (fun w => martDiff p e i w f * martDiff p e j w g) = 0 := by
    intro x
    have hconst : ∀ w : FinConfig ι S, AgreesOff (freeSet e (i + 1)) x w →
        martDiff p e i w f = martDiff p e i x f := by
      intro w hw
      have hraw := avgOver_diff_indep_of_agree p (freeSet e i) (freeSet e (i + 1))
        (freeSet e (i + 1)) (freeSet_antitone e (by omega)) (Finset.Subset.refl _) x w hw f
      unfold martDiff martExp
      linarith [hraw]
    have hcong : avgOver p (freeSet e (i + 1)) x
        (fun w => martDiff p e i w f * martDiff p e j w g)
        = avgOver p (freeSet e (i + 1)) x (fun w => martDiff p e i x f * martDiff p e j w g) :=
      avgOver_congr p (freeSet e (i + 1)) x _ _ (fun w hw => by rw [hconst w hw])
    rw [hcong, avgOver_const_mul]
    have hzero : avgOver p (freeSet e (i + 1)) x (fun w => martDiff p e j w g) = 0 := by
      unfold martDiff martExp
      rw [avgOver_sub]
      have h1 : avgOver p (freeSet e (i + 1)) x (fun w => avgOver p (freeSet e (j + 1)) w g)
          = avgOver p (freeSet e (i + 1)) x g :=
        avgOver_tower p hp_pos (freeSet e (i + 1)) (freeSet e (j + 1))
          (freeSet_antitone e (by omega)) x g
      have h2 : avgOver p (freeSet e (i + 1)) x (fun w => avgOver p (freeSet e j) w g)
          = avgOver p (freeSet e (i + 1)) x g :=
        avgOver_tower p hp_pos (freeSet e (i + 1)) (freeSet e j)
          (freeSet_antitone e (by omega)) x g
      rw [h1, h2, sub_self]
    rw [hzero, mul_zero]
  have hfun : (fun x => avgOver p (freeSet e (i + 1)) x
      (fun w => martDiff p e i w f * martDiff p e j w g)) = (fun _ => (0:ℝ)) :=
    funext hzero_inner
  rw [hfun]
  unfold avgOver
  simp

/-- **The quadratic-variation identity** (Chazottes, Collet, Külske, Redig (2007), "Concentration
inequalities for random fields via coupling," Theorem 2 / §2.3 — the unconditionally-true first
step of their argument, *before* their Cauchy-Schwarz + coupling-matrix bound): the `p`-variance
of `g` decomposes exactly into the sum of the second moments of its martingale differences,
`Var_p(g) = Σₖ E_p[Vₖ²]`. This is the discrete "ANOVA"/orthogonal-increments decomposition,
proved from nothing beyond `martDiff_telescope` (squaring the sum of differences) and
`martDiff_orthogonal` (killing every off-diagonal cross term) — no coupling or Gibbs structure of
`p` needed. Chazottes et al.'s Theorem 2 continues from here via Cauchy-Schwarz and their
coupling-matrix bound `|Vₖ| ≤ (D∇g)ₖ` (eq. 5) to reach `Var_p(g) ≤ ‖D^(2)‖²·‖∇g‖²`; that half is
**not** attempted here — it needs the maximal-coupling construction this project's own
`ChazottesCoupling.lean`/`ChazottesCouplingBound.lean` docstrings flag as not yet built (a
substantial further increment generalizing `FoellmerEstimate.lean`'s single-site resampling
machinery to condition on an arbitrary prefix of sites). -/
theorem martDiff_variance_identity (hp_pos : ∀ x, 0 < p x)
    (hp_sum : ∑ y : FinConfig ι S, p y = 1) (g : FinConfig ι S → ℝ) :
    ∑ x : FinConfig ι S, p x * (g x - ∑ y : FinConfig ι S, p y * g y) ^ 2
      = ∑ k ∈ Finset.range n, ∑ x : FinConfig ι S, p x * (martDiff p e k x g) ^ 2 := by
  have hsq : ∀ x : FinConfig ι S,
      (g x - ∑ y : FinConfig ι S, p y * g y) ^ 2
        = ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
            martDiff p e k x g * martDiff p e l x g := by
    intro x
    rw [martDiff_telescope p e x hp_pos hp_sum g, sq, Finset.sum_mul_sum]
  have hstep1 : ∑ x : FinConfig ι S, p x * (g x - ∑ y : FinConfig ι S, p y * g y) ^ 2
      = ∑ x : FinConfig ι S, ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
          p x * (martDiff p e k x g * martDiff p e l x g) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hsq x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [sq]
  · intro l _ hlk
    rcases lt_or_gt_of_ne hlk with hlt | hgt
    · have hkey := martDiff_orthogonal p e hp_pos hp_sum hlt g g
      have heq : (fun x => p x * (martDiff p e k x g * martDiff p e l x g))
          = (fun x => p x * (martDiff p e l x g * martDiff p e k x g)) :=
        funext fun x => by ring
      calc ∑ x : FinConfig ι S, p x * (martDiff p e k x g * martDiff p e l x g)
          = ∑ x : FinConfig ι S, p x * (martDiff p e l x g * martDiff p e k x g) := by
            rw [heq]
        _ = 0 := hkey
    · exact martDiff_orthogonal p e hp_pos hp_sum hgt g g
  · intro hkn
    exact absurd hk hkn

end Martingale

end SteinGate
