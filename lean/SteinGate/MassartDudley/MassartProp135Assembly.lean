/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Proposition 1.35 (Smirnov): assembling `I_j`, `J_j` into `p_{λ,n}(j)`

R.M. Dudley, *Uniform Central Limit Theorems* (2nd ed.), §1.5, Proposition 1.35, computes
`Pr(τₙ = ε+j/n)` for `j = 1,…,J` via the chain

```
  Pr(τₙ = ε+j/n) = n!/(n-j-1)! · I_j · J_j     [an un-numbered equation, printed p. 42]
                 = p_{λ,n}(j)                   [Proposition 1.35's own closed form, eq. 1.104]
```

where `I_j` (eq. 1.107, `lean/SteinGate/MassartIntegralIj.lean`) and `J_j` (eq. 1.106, corrected
exponent, `lean/SteinGate/MassartIntegralJj.lean`) are BOTH already closed sorry-free. What remains is
(a) the ALGEBRAIC identity `n!/(n-j-1)!·I_j·J_j = p_{λ,n}(j)` given their closed forms — closed in
full in this file (`massart_prob135_algebra`), independently cross-verified via `/math-olympiad`
before formalizing — and (b) the genuinely deep measure-theoretic content, that the *probability*
of the hitting-event `{ω | A'_0,…,A'_{j-1} hold, A'_j fails}` (Dudley's own event, matching
`lean/SteinGate/OrderStatistics.lean`'s `hittingEvent`, and equal to `{τₙ=ε+j/n}` via the
already-closed `levelCrossingTime_eq_iff`) equals `n!/(n-j-1)!·I_j·J_j` in the first place.

**Honest scope on (b).** This is Dudley's own derivation (printed pp. 41-42): the joint density
of the order statistics `X_(1),…,X_(j+1)` is `n!(1-x_{j+1})^{n-j-1}/(n-j-1)!` (via a
sequential/Markov conditional-density argument he gives directly — X_(1)'s density, then
X_(i+1)|X_(i) is the min of `n-i` iid `U[X_(i),1]` variables, iterated), and integrating this
density over the hitting-event's region gives exactly `n!/(n-j-1)!·I_j·J_j`. Formalizing this
needs either (i) that sequential-conditional-density argument directly (Mathlib has no
order-statistics/regular-conditional-probability API built for this shape), or (ii) marginalizing
the ALREADY-PROVED full-tuple order-statistics fact `orderStat_measureReal_eq`
(`lean/SteinGate/OrderStatisticsDensity.lean`) over the "tail" coordinates `X_(j+2),…,X_(n)` via
Fubini for `MeasureTheory.Measure.pi`, using the new `lean/SteinGate/OrderedSimplexVolume.lean`
(`orderedSimplexVol_closed`, `Vol{a≤y_1≤⋯≤y_m≤1}=(1-a)^m/m!`) as the tail-collapse ingredient —
a real, substantial measure-theory undertaking (wiring a non-rectangular staircase region through
`Measure.pi`'s Fubini machinery) not attempted here. Taken as the named interface hypothesis
`ProbToIjJj` below, matching this project's standard pattern (`DudleyTheorem117`,
`FoellmerCovarianceHypothesis`, `BracketResidualHypothesis`) for a genuinely deep, cited result
not yet formalized — NOT a gap introduced casually, but the honest state of the art on this
thread as of this session.
-/
import SteinGate.MassartDudley.MassartIntegralIj
import SteinGate.MassartDudley.MassartIntegralJj
import SteinGate.MassartDudley.MassartProp136Eq1116
import SteinGate.OrderStatistics.OrderStatistics
import SteinGate.OrderStatistics.OrderStatisticsDensity
import SteinGate.OrderStatistics.OrderedSimplexVolume

namespace SteinGate

open MeasureTheory ProbabilityTheory

/-! ## Part 1: the algebra `n!/(n-j-1)!·I_j·J_j = p_{λ,n}(j)` -/

/-- **The algebraic assembly**: given `I_j`'s and `J_j`'s closed forms, the combination
`n!/(n-j-1)!·I_j·J_j` collapses exactly to Dudley's `p_{λ,n}(j)` (eq. 1.104,
`massartPLambdaN`) — the content independently verified via `/math-olympiad` triangulation
against eq. (1.104) before this session formalized `J_j`'s corrected exponent. -/
theorem massart_prob135_algebra (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j < n) (ε : ℝ) (hε : 0 < ε)
    (hlo : (0 : ℝ) ≤ ε + (j : ℝ) / n) (hhi : ε + (j : ℝ) / n ≤ 1) :
    (Nat.factorial n : ℝ) / (Nat.factorial (n - j - 1) : ℝ) * massartI n j ε
        * (∫ x in (ε + (j : ℝ) / n)..1, (1 - x) ^ (n - j - 1))
      = massartPLambdaN n j ε := by
  -- Substitute `j = k+1`, `n = k+m+2` (both valid since `1 ≤ j < n`) so that every `Nat`
  -- subtraction appearing below (`n-j`, `n-j-1`, `n-(k+1)`, …) reduces to a PLAIN ADDITION in
  -- `k, m` via `omega`/`simp`, avoiding the `Nat.cast_sub`-atom mismatches that a reactive
  -- `n - (k+1)`-style approach kept hitting.
  obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, n = k + m + 2 := ⟨n - k - 2, by omega⟩
  subst hk; subst hm
  have hj_eq : k + 1 - 1 = k := by omega
  have hnj_eq : k + m + 2 - (k + 1) = m + 1 := by omega
  have hnj1_eq : k + m + 2 - (k + 1) - 1 = m := by omega
  simp only [hnj_eq, Nat.add_sub_cancel] at hlo hhi ⊢
  have hIj := massartI_closed (k + m + 2) (by omega) k ε hε.le
  have hJj := massart_Jj (k + m + 2) (k + 1) (by omega) ε hlo hhi
  simp only [hnj_eq, Nat.add_sub_cancel] at hJj
  -- Clear the `(k+1)/n` denominators out of the power BASES first (before any `push_cast`
  -- distributes an `n⁻¹` factor into them, which would block `ring`'s final atom-matching) —
  -- convert `A/n + ε` to `(A + n·ε)/n` and split via `div_pow`, so every remaining power has a
  -- pure-polynomial base.
  have hbase1 : ((k : ℝ) + 1) / ((k : ℝ) + m + 2) + ε
      = ((k : ℝ) + 1 + ((k : ℝ) + m + 2) * ε) / ((k : ℝ) + m + 2) := by
    field_simp
  have hbase2 : (1 : ℝ) - ε - ((k : ℝ) + 1) / ((k : ℝ) + m + 2)
      = (((k : ℝ) + m + 2) - ((k : ℝ) + 1) - ((k : ℝ) + m + 2) * ε) / ((k : ℝ) + m + 2) := by
    field_simp; ring
  push_cast at hIj hJj hbase1 hbase2 ⊢
  rw [hbase1, div_pow] at hIj
  rw [hbase2, div_pow] at hJj
  rw [hIj, hJj]
  unfold massartPLambdaN
  simp only [hj_eq, hnj_eq]
  push_cast
  -- Everything is now a polynomial/exponent identity purely in `k, m : ℕ`, `ε : ℝ` — no more
  -- `Nat`-subtraction casts anywhere. Clear denominators and reduce to `ring` + two supporting
  -- facts: the choose-factorial identity and the power-of-`n` exponent sum.
  have hncast : ((k : ℝ) + m + 2) - (k + 1) = (m : ℝ) + 1 := by ring
  rw [hncast]
  have hchoose : ((k + m + 2).choose (k + 1) : ℝ)
      = (Nat.factorial (k + m + 2) : ℝ)
          / ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (m + 1) : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial
      (show k + 1 ≤ k + m + 2 from by omega)
    rw [show k + m + 2 - (k + 1) = m + 1 from by omega] at hnat
    have hfacne1 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (k + 1)).ne'
    have hfacne2 : (Nat.factorial (m + 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (m + 1)).ne'
    rw [eq_div_iff (mul_ne_zero hfacne1 hfacne2), ← mul_assoc]
    exact_mod_cast hnat
  have hfacm1 : (Nat.factorial (m + 1) : ℝ) = ((m : ℝ) + 1) * (Nat.factorial m : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpown : ((k : ℝ) + m + 2) * ((k : ℝ) + m + 2) ^ k * ((k : ℝ) + m + 2) ^ (m + 1)
      = ((k : ℝ) + m + 2) ^ (k + m + 2) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  rw [hchoose, hfacm1]
  have hfacne0 : (Nat.factorial m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos m).ne'
  have hfacnek1 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (k + 1)).ne'
  have hnR : (0 : ℝ) < (k : ℝ) + m + 2 := by positivity
  have hnpowne : ((k : ℝ) + m + 2) ^ (m + 1) ≠ 0 := by positivity
  have hnpowne2 : ((k : ℝ) + m + 2) ^ k ≠ 0 := by positivity
  field_simp
  rw [← hpown]
  ring

/-! ## Part 2: the probability-to-integral interface hypothesis, and the full assembly -/

open MeasureTheory ProbabilityTheory

/-- **`ProbToIjJj`**: the named interface hypothesis for Dudley's probability-to-integral
reduction (printed pp. 41-42) — see the module docstring for exactly what remains to formalize
this from scratch. For an iid `Fin n → Ω → ℝ` family `X` with common law `uniformOnUnitInterval`
and `1 ≤ j < n`, the probability of the hitting-event `(∀ k<j, hittingEvent (X·ω) ε k) ∧
¬hittingEvent (X·ω) ε ⟨j,hjn⟩` — Dudley's own event, matching `lean/SteinGate/OrderStatistics.lean`'s
`hittingEvent`, and equal to `{τₙ=ε+j/n}` via the already-closed `levelCrossingTime_eq_iff` — is
`n!/(n-j-1)!·I_j·J_j`. -/
def ProbToIjJj : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (X : Fin n → Ω → ℝ) (_hX_indep : iIndepFun X μ) (_hX_meas : ∀ i, Measurable (X i))
    (_hX_law : ∀ i, μ.map (X i) = uniformOnUnitInterval)
    (j : ℕ) (_hj1 : 1 ≤ j) (hjn : j < n) (ε : ℝ) (_hε : 0 < ε)
    (_hlo : (0 : ℝ) ≤ ε + (j : ℝ) / n) (_hhi : ε + (j : ℝ) / n ≤ 1),
    μ.real {ω | (∀ k : Fin n, (k : ℕ) < j → hittingEvent (fun i => X i ω) ε k)
        ∧ ¬ hittingEvent (fun i => X i ω) ε ⟨j, hjn⟩}
      = (Nat.factorial n : ℝ) / (Nat.factorial (n - j - 1) : ℝ) * massartI n j ε
          * (∫ x in (ε + (j : ℝ) / n)..1, (1 - x) ^ (n - j - 1))

/-- **Proposition 1.35, assembled**: given `ProbToIjJj`, the hitting-event's probability equals
`p_{λ,n}(j)` (Dudley's own closed form, eq. 1.104) exactly. This is the full content of
Proposition 1.35 for `j ≥ 1`, modulo the named interface hypothesis. -/
theorem massart_prob135_assembled (hyp : ProbToIjJj)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (X : Fin n → Ω → ℝ) (hX_indep : iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, μ.map (X i) = uniformOnUnitInterval)
    (j : ℕ) (hj1 : 1 ≤ j) (hjn : j < n) (ε : ℝ) (hε : 0 < ε)
    (hlo : (0 : ℝ) ≤ ε + (j : ℝ) / n) (hhi : ε + (j : ℝ) / n ≤ 1) :
    μ.real {ω | (∀ k : Fin n, (k : ℕ) < j → hittingEvent (fun i => X i ω) ε k)
        ∧ ¬ hittingEvent (fun i => X i ω) ε ⟨j, hjn⟩}
      = massartPLambdaN n j ε := by
  have hp := @hyp Ω _ μ _ n X hX_indep hX_meas hX_law j hj1 hjn ε hε hlo hhi
  rw [hp]
  exact massart_prob135_algebra n j hj1 hjn ε hε hlo hhi

/-! ## Part 3: the bridge to `levelCrossingTime`, i.e. `Pr(τₙ = ε+j/n)` literally

Combines the already-closed `ae_injective_of_atomless` (a.e. injectivity for any atomless law,
so in particular `uniformOnUnitInterval`) with the already-closed `levelCrossingTime_eq_iff`
(both directions of Dudley's Claim) to show the hitting-event's probability, computed by
`massart_prob135_assembled` above, is literally `Pr(τₙ=ε+j/n)` — turning the abstract
hitting-event statement into Proposition 1.35 exactly as Dudley states it.

**One further explicit hypothesis, `hex_ae`.** `levelCrossingTime_eq_iff`'s *reverse* direction
(`hittingEvent_of_levelCrossingTime`) needs, for the specific sample `f`, `∃ k, ¬hittingEvent f
ε k` — i.e. *some* order statistic fails its check. This can genuinely fail for some samples
(e.g. if `ε` is large relative to `n`, every order statistic can satisfy every check with
positive probability), so it is not automatic from a.e. injectivity alone; it is not itself a
gap introduced here, but Dudley's own ambient hypothesis in this part of §1.5 — his `D_n^->λ`
conditioning (Proposition 1.34, not yet in this project) guarantees it holds on exactly the
event being decomposed. Stated here as an explicit a.e. hypothesis `hex_ae` rather than derived
from `D_n^->λ` machinery this project does not yet have. -/

/-- **Proposition 1.35, in its literal `levelCrossingTime` form.** Given `ProbToIjJj` and the
mild a.e. non-degeneracy hypothesis `hex_ae` (see the module docstring above this section),
`Pr(τₙ=ε+j/n) = p_{λ,n}(j)` exactly, for `X` iid `uniformOnUnitInterval`. -/
theorem massart_prob135_levelCrossing (hyp : ProbToIjJj)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 0 < n) (X : Fin n → Ω → ℝ) (hX_indep : iIndepFun X μ)
    (hX_meas : ∀ i, Measurable (X i)) (hX_law : ∀ i, μ.map (X i) = uniformOnUnitInterval)
    (j : ℕ) (hj1 : 1 ≤ j) (hjn : j < n) (ε : ℝ) (hε : 0 < ε)
    (hlo : (0 : ℝ) ≤ ε + (j : ℝ) / n) (hhi : ε + (j : ℝ) / n ≤ 1)
    (hbound : ε + ((n : ℝ) - 1) / n ≤ 1)
    (hex_ae : ∀ᵐ ω ∂μ, ∃ k : Fin n, ¬ hittingEvent (fun i => X i ω) ε k) :
    μ.real {ω | levelCrossingTime (fun i => X i ω) ε = ε + (j : ℝ) / n}
      = massartPLambdaN n j ε := by
  have hinj : ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω) :=
    ae_injective_of_atomless hX_indep hX_meas hX_law
  have hset : {ω | levelCrossingTime (fun i => X i ω) ε = ε + (j : ℝ) / n}
      =ᵐ[μ] {ω | (∀ k : Fin n, (k : ℕ) < j → hittingEvent (fun i => X i ω) ε k)
          ∧ ¬ hittingEvent (fun i => X i ω) ε ⟨j, hjn⟩} := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hinj, hex_ae] with ω hω hexω
    exact levelCrossingTime_eq_iff hω hn ε hε j hjn hhi hbound hexω
  rw [measureReal_congr hset]
  exact massart_prob135_assembled hyp μ n X hX_indep hX_meas hX_law j hj1 hjn ε hε hlo hhi

/-! ## Part 4: narrowing `ProbToIjJj` to a pure product-measure volume computation

`ProbToIjJj` reduces, via the already-proved `orderStat_measureReal_eq` (the `n!`-density fact,
`lean/SteinGate/OrderStatisticsDensity.lean`) and the iid-tuple-joint-law identity
(`iIndepFun_iff_map_fun_eq_pi_map`), to computing the volume of a single concrete region under
the product Lebesgue measure `Measure.pi (fun _ => uniformOnUnitInterval)` — no probability
theory left, a pure geometry/Fubini fact. This is the genuinely deep residual that remains: the
final Fubini step (peeling the tail coordinates `x_{j+2},…,x_n` via `orderedSimplexVol_closed`)
still needs `MeasureTheory.Measure.pi`'s Fubini machinery for a non-rectangular region — real,
substantial work (this project's own `EfronSteinBoundedDifference.lean` flags the SAME
`measurePreserving_piFinSuccAbove`-based peeling technique as "left for a future session" for an
unrelated, simpler identity), not attempted here — but the reduction to EXACTLY this single fact
is now itself fully machine-checked. -/

/-- **Dudley's hitting-event region**, translated to a subset of `Fin n → ℝ` (rather than a
`Prop` about a sample function) so it can be fed to `orderStat_measureReal_eq`. Matches
`hittingEvent`'s conjunction exactly, plus the (automatic, for `orderStat` outputs) `Monotone`
conjunct `orderStat_measureReal_eq`'s hypothesis needs. -/
def hittingRegion (n j : ℕ) (hjn : j < n) (ε : ℝ) : Set (Fin n → ℝ) :=
  {v | Monotone v ∧ (∀ k : Fin n, (k : ℕ) < j → v k ≤ ε + (k : ℝ) / n)
      ∧ ¬ (v ⟨j, hjn⟩ ≤ ε + (j : ℝ) / n)}

theorem measurableSet_hittingRegion (n j : ℕ) (hjn : j < n) (ε : ℝ) :
    MeasurableSet (hittingRegion n j hjn ε) := by
  change MeasurableSet
    ({v : Fin n → ℝ | Monotone v}
      ∩ ({v : Fin n → ℝ | ∀ k : Fin n, (k : ℕ) < j → v k ≤ ε + (k : ℝ) / n}
        ∩ {v : Fin n → ℝ | ¬ (v ⟨j, hjn⟩ ≤ ε + (j : ℝ) / n)}))
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · have hset_eq : {v : Fin n → ℝ | Monotone v}
        = ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≤ j), {v : Fin n → ℝ | v i ≤ v j} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
    rw [hset_eq]
    exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
      MeasurableSet.iInter (fun _ =>
        measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))))
  · have hset_eq : {v : Fin n → ℝ | ∀ k : Fin n, (k : ℕ) < j → v k ≤ ε + (k : ℝ) / n}
        = ⋂ k : Fin n, ⋂ (_ : (k : ℕ) < j), {v : Fin n → ℝ | v k ≤ ε + (k : ℝ) / n} := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hset_eq]
    exact MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ =>
      measurableSet_le (measurable_pi_apply k) measurable_const))
  · exact (measurableSet_le
      (measurable_pi_apply (⟨j, hjn⟩ : Fin n)) measurable_const).compl

/-- **`Monotone (Fin.cons x w')` splits cleanly**: prepending `x` to a tuple `w'` keeps the whole
tuple monotone iff `x` is a lower bound for every entry of `w'` and `w'` is itself monotone. This
is the key Fin-bookkeeping lemma the `VolumeOfHittingRegion` induction (see below) needs to relate
the front region at `j+1` coordinates to the front region at `j` coordinates after peeling the
first one off — proved directly via `Fin.cases` + `Fin.cons_zero`/`Fin.cons_succ`, no monotonicity
API beyond `Fin.succ_le_succ_iff`/`Fin.zero_le`. -/
theorem monotone_cons_iff {j : ℕ} (x : ℝ) (w' : Fin j → ℝ) :
    Monotone (Fin.cons x w' : Fin (j + 1) → ℝ) ↔ (∀ k, x ≤ w' k) ∧ Monotone w' := by
  constructor
  · intro hmono
    refine ⟨fun k => ?_, fun a b hab => ?_⟩
    · have := hmono (Fin.zero_le (Fin.succ k))
      simpa using this
    · have := hmono (Fin.succ_le_succ_iff.mpr hab)
      simpa using this
  · rintro ⟨hx, hw'⟩ a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => simp
      | succ b' => simpa using hx b'
    | succ a' =>
      induction b using Fin.cases with
      | zero =>
        exfalso
        simp only [Fin.le_def, Fin.val_succ, Fin.val_zero] at hab
        omega
      | succ b' =>
        have hab' : a' ≤ b' := Fin.succ_le_succ_iff.mp hab
        simpa using hw' hab'

/-- **The narrower interface hypothesis**: `ProbToIjJj` reduces to exactly this — the volume of
`hittingRegion` under the product Lebesgue measure `Measure.pi (fun _ => uniformOnUnitInterval)`,
`(n-j-1)!`-rescaled so it matches the `Iⱼ·Jⱼ` shape the Fubini tail-collapse
(`orderedSimplexVol_closed`) produces.

**2026-07-14 investigation (still open, but substantially de-risked — not attempted blind).**
The region factors into three independent blocks: a "front" (`k<j`, matching `massartI n j ε`
exactly — cross-checked numerically against `massartI`'s own `I₂` value), a "pivot" (index `j`,
integrating independently of the front since `ε+(j-1)/n < ε+j/n` makes the monotonicity
constraint between them automatic), and a "tail" (`k>j`, exactly `orderedSimplexVol (n-j-1) x`
given pivot value `x` — already closed via `orderedSimplexVol_closed`). The genuinely new
ingredient needed is an inductive "front-region = `massartI`" identity, peeled one coordinate at a
time via `Mathlib.MeasureTheory.Measure.pi`'s `measurePreserving_piFinSuccAbove`
(`Mathlib/MeasureTheory/Constructions/Pi.lean:811`, confirmed present, NOT yet used anywhere in
this codebase — only cited in docstrings until now). The key found identity that makes the
induction go through: `Measure.pi (fun _ => uniformOnUnitInterval) = (Measure.pi (fun _ =>
volume)).restrict (Set.univ.pi fun _ => Set.Icc 0 1)`, via Mathlib's `restrict_pi_pi`
(`Pi.lean:421`) with `uniformOnUnitInterval = volume.restrict (Icc 0 1)`
(`OrderStatistics.lean:351`) — this converts the whole problem to *unrestricted* n-dimensional
Lebesgue `volume`, which genuinely is translation-invariant (unlike the restricted probability
measure `uniformOnUnitInterval` itself, which is NOT globally shift-invariant — the naive
"just translate by the peeled coordinate's value" argument fails at exactly this point if
attempted directly against `uniformOnUnitInterval`). Once in `volume`-land, Dudley's own
substitution `ξᵢ = xᵢ − x₁` (this file's own earlier reference to it) becomes a literal
per-coordinate `measurePreserving_add_right`, matching `massartI`'s recursive definition
`massartI n (j+1) ε = ∫₀^ε massartI n j (ε−x+1/n) dx` term-for-term. This full chain (peel via
`measurePreserving_piFinSuccAbove` → convert to `volume` via `restrict_pi_pi` → translate via
`measurePreserving_add_right` → recognize the recursive match with `massartI_succ`) was verified
mathematically correct but NOT yet formalized in Lean — assembling it (the induction on `j`,
carrying the `0 ≤ δ ≤ 1` side-conditions through each recursive step, then the final pivot+tail
Fubini assembly) is a genuinely substantial multi-lemma construction, left for a dedicated future
session rather than attempted partially here. This narrows "real, substantial work" (the original
assessment) to a precise, concrete plan rather than an open-ended one.

**Second pass (2026-07-14, later same day): the chain above was actually attempted in Lean, not
just planned.** All three prerequisite tools were confirmed to elaborate exactly as hoped
(`measurePreserving_pi` composed with `measurePreserving_add_right` gives the whole-tuple
translation; `measurePreserving_piFinSuccAbove` peels a coordinate; `Measure.restrict_pi_pi`
converts to unrestricted `volume`, all tested standalone against this project's own Mathlib
build). A genuinely new, tested, sorry-free helper landed in this file — `monotone_cons_iff`
(above) — the Fin-bookkeeping fact needed to relate `Monotone` on `Fin (j+1) → ℝ` to a lower-bound
condition plus `Monotone` on the peeled `Fin j → ℝ` tail. The full induction was **not** completed
sorry-free, but its exact remaining shape is now pinned down precisely, as a 7-step chain (the
inductive step, `j → j+1`, peeling coordinate `0`):
1. Convert `(Measure.pi (fun _=>uniformOnUnitInterval)).real (frontRegion (j+1) δ)` to
   `(uniformOnUnitInterval.prod (Measure.pi (fun _:Fin j=>uniformOnUnitInterval))).real T` via the
   `piFinSuccAbove 0`/`Fin.cons` bijection, where `T` is the image of the front region under that
   bijection — `monotone_cons_iff` turns `T`'s defining condition into
   `x ≤ δ ∧ (∀k,x≤w'k) ∧ Monotone w' ∧ ∀k',w'k'≤(δ+1/n)+k'/n`.
2. Rewrite the LHS as `∫ z, T.indicator 1 z ∂(μ.prod ν)` and apply `MeasureTheory.integral_prod`
   (Bochner Fubini — the SAME lemma `EfronSteinBoundedDifference.lean`'s
   `covariance_prod_law_of_total` already used this session; indicator of a measurable set under a
   probability measure is trivially integrable) to get `∫ x, (∫ w', T.indicator 1 (x,w') ∂ν) ∂μ`.
3. The inner integral is `ν.real (Prod.mk x ⁻¹' T)` (integral of an indicator = measure of the
   set).
4. For `x > δ` the slice is empty (measure `0`, since `T` requires `x ≤ δ` unconditionally); for
   `0 ≤ x ≤ δ` the slice is `R(x) := {w' | ∀k,x≤w'k, Monotone w', w'k'≤(δ+1/n)+k'/n}`.
5. **The crux geometric step**: `μ_j.real (R(x)) = μ_j.real (frontRegion j (δ+1/n-x))`, via the
   translation `w' ↦ w' - x` (measure-preserving for *unrestricted* `volume`, via
   `restrict_pi_pi` + `measurePreserving_pi`/`measurePreserving_add_right` as above). The subtlety
   already flagged in the first pass — the translated domain is `[-x,1-x]^j` not `[0,1]^j`, and
   `R(x)`'s own `∀k,x≤w'k` constraint (translating to `∀k,0≤ξ k`) combined with monotonicity
   forces the translated region into `[0,1-x]^j`, not literally `[0,1]^j` — is resolved by the
   ambient hypothesis `δ+(j+1)/n≤1`: it guarantees the polynomial upper bound
   `(δ+1/n-x)+k/n ≤ 1-x` already holds for every relevant `k`, so the `[0,1-x]^j` vs `[0,1]^j`
   cutoff is never actually binding and the two sets coincide.
6. Apply the induction hypothesis: `μ_j.real (frontRegion j (δ+1/n-x)) = massartI n j (δ+1/n-x)`
   (valid since `0 ≤ δ+1/n-x` — because `x≤δ<δ+1/n` — and `(δ+1/n-x)+j/n ≤ 1` follows from the
   ambient `δ+(j+1)/n≤1` since `x≥0`).
7. Assemble: the outer integral over `uniformOnUnitInterval` (= `volume` restricted to `[0,1]`,
   itself restricted further to `[0,δ]` where the integrand is nonzero) needs converting to a
   literal `intervalIntegral` `∫ x in 0..δ, massartI n j (δ-x+1/n) dx`, which is then *exactly*
   `massartI n (j+1) δ` by `massartI`'s own recursive definition (`massartI_succ`) — no further
   content once the conversion is made, but the restricted-measure-to-`intervalIntegral` conversion
   itself is a genuine (if mechanical) piece not yet written.

None of these 7 steps is individually mathematically in doubt — each was checked carefully by
hand this session — but assembling all 7 (each needing its own Lean incantations: `integral_prod`
integrability side-conditions, the slice-membership case split at `x=δ`, the translation argument
for step 5, and the measure-restriction-to-intervalIntegral conversion for step 7) is a genuinely
large single sitting, and was not completed. This is now a *fully de-risked, shovel-ready* plan —
every remaining step is "apply a known technique," not "find the right mathematical idea" — left
for a dedicated future session. -/
def VolumeOfHittingRegion : Prop :=
  ∀ (n j : ℕ) (hjn : j < n) (ε : ℝ) (_hj1 : 1 ≤ j) (_hε : 0 < ε)
    (_hlo : (0 : ℝ) ≤ ε + (j : ℝ) / n) (_hhi : ε + (j : ℝ) / n ≤ 1),
    (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)).real (hittingRegion n j hjn ε)
      = massartI n j ε * (∫ x in (ε + (j : ℝ) / n)..1, (1 - x) ^ (n - j - 1))
          / (Nat.factorial (n - j - 1) : ℝ)

/-- **`ProbToIjJj` reduces to `VolumeOfHittingRegion`.** Combines `orderStat_measureReal_eq`
(the `n!`-density fact) with the iid-tuple joint-law identity to peel off the probabilistic
content entirely, leaving exactly the product-measure volume computation
`VolumeOfHittingRegion` names. -/
theorem probToIjJj_of_volumeOfHittingRegion (hvol : VolumeOfHittingRegion) : ProbToIjJj := by
  intro Ω _ μ _ n X hX_indep hX_meas hX_law j hj1 hjn ε hε hlo hhi
  have hset_eq : {ω | (∀ k : Fin n, (k : ℕ) < j → hittingEvent (fun i => X i ω) ε k)
        ∧ ¬ hittingEvent (fun i => X i ω) ε ⟨j, hjn⟩}
      = {ω | (fun i => orderStat (fun j => X j ω) i) ∈ hittingRegion n j hjn ε} := by
    ext ω
    unfold hittingRegion hittingEvent
    simp only [Set.mem_ofPred_eq]
    have hmono : Monotone (fun i => orderStat (fun j => X j ω) i) :=
      Tuple.monotone_sort (fun j => X j ω)
    exact ⟨fun ⟨hB, hAc⟩ => ⟨hmono, hB, hAc⟩, fun ⟨_, hB, hAc⟩ => ⟨hB, hAc⟩⟩
  rw [hset_eq]
  have hinj : ∀ᵐ ω ∂μ, Function.Injective (fun i => X i ω) :=
    ae_injective_of_atomless hX_indep hX_meas hX_law
  have hmeas := measurableSet_hittingRegion n j hjn ε
  have hmono : hittingRegion n j hjn ε ⊆ {v : Fin n → ℝ | Monotone v} := fun v hv => hv.1
  rw [orderStat_measureReal_eq hX_indep hX_meas hX_law hinj (hittingRegion n j hjn ε) hmeas hmono]
  have hprodlaw : μ.map (fun ω i => X i ω)
      = Measure.pi (fun _ : Fin n => uniformOnUnitInterval) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX_meas i).aemeasurable)).mp hX_indep]
    congr 1; funext i; exact hX_law i
  rw [hprodlaw, hvol n j hjn ε hj1 hε hlo hhi]
  have hfacne : (Nat.factorial (n - j - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (n - j - 1)).ne'
  field_simp

end SteinGate
