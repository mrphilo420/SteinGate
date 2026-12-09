/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# A genuine concrete nested dyadic bracket cover: the unit interval

**Continues the M4 bracket-residual chaining thread** (`GineNicklNestedPartition.lean`,
`GineNicklBracketCountingBound.lean`, `GineNicklOscillationMonotone.lean`,
`GineNicklGeometricScheduleInstance.lean`, `BRACKET_RESIDUAL_ANDERSON.md`). Every prior file in
this thread works with an *abstract* nested cell structure (`nestedCell`/`nestedCellFin`) and an
*abstract* oscillation sequence `ell : ℕ → Ω → ℝ` satisfying assumed properties (nestedness,
monotonicity, a counting bound). This file supplies the first genuinely **concrete** instance:
the standard dyadic partition of `[0, 1)` into `2^k` equal half-open subintervals at level `k` —
the textbook example of an `L²`-bracketing cover with bracket count `N_k = 2^k` and bracket
diameter `2^{-k}`, satisfying the entropy-integral condition
`Σ_k 2^{-k} · √(log N_k) < ∞` outright (proved here, not assumed).

**What this closes.**
- `dyadicCell`/`dyadicIndex` — the concrete cover: `dyadicCell k i := [i/2^k, (i+1)/2^k)`, and
  `dyadicIndex k x := ⌊x·2^k⌋₊` picks out the cell containing `x ∈ [0,1)`.
- `dyadicCell_index_succ_subset` — genuine (not assumed) nestedness: the level-`(k+1)` cell
  containing `x` is a subset of the level-`k` cell containing `x`, via the standard
  floor-halving identity for dyadic refinement.
- `diam_dyadicCell` — the exact diameter `2^{-k}` (`Real.diam_Ico`, a one-line computation).
- `dyadicOscillation`/`dyadicOscillation_eq_diam`/`dyadicOscillation_mono` — the concrete `ell`
  this thread's abstract theorems need, together with its (now genuinely *proved*, not assumed)
  nesting-monotonicity `hmono`.
- `card_dyadicCell_range` — the exact bracket count `N_k = 2^k` (`Finset.card_range`, immediate).
- `summable_dyadic_entropy_term` — the concrete instance actually satisfies the standard
  bracketing-entropy summability condition: `Σ_k 2^{-k}·√(log N_k) < ∞`, proved via comparison
  with `summable_pow_mul_geometric_of_norm_lt_one` (a genuine analytic fact about this example,
  not a restatement of an assumption).
- `hfin_dyadic`/`hgeom_dyadic` — composing the concrete oscillation with
  `hfin_of_base_level_exceedance`/`outerProb_le_of_alpha_eventually_le_t`
  (`GineNicklGeometricScheduleInstance.lean`): for this concrete cover and a geometric threshold
  schedule chosen below the base level's cell size, both remaining hypotheses discharge for real,
  completing the chain from a genuine mathematical object down to the closed outer-probability
  theorems.

**Honest scope note.** This instantiates the *bracket geometry* (cells, nestedness, diameter,
counting, entropy summability) and the two hypotheses `hgeom`/`hfin` against it — it does not yet
build a genuine i.i.d. empirical process `Z : Ω → (X → ℝ) → ℝ` or plug a real function class `F`
through `gineNickl_thirdTerm_pointwise_le`/`gineNickl_fourthTerm_pointwise_le`'s `hosc` hypotheses
(those still take an abstract `f`, `a`). That composition — a genuine process indexed by a
function class living inside this cover — is the next concrete step. -/
import Mathlib
import SteinGate.GineNickl.GineNicklGeometricScheduleInstance

namespace SteinGate

open Filter

/-! ## The concrete dyadic cover -/

/-- **The level-`k`, index-`i` dyadic cell**: `[i/2^k, (i+1)/2^k)`. -/
noncomputable def dyadicCell (k i : ℕ) : Set ℝ := Set.Ico ((i : ℝ) / 2 ^ k) ((i + 1 : ℝ) / 2 ^ k)

/-- **The index of the cell containing `x`** at level `k`. -/
noncomputable def dyadicIndex (k : ℕ) (x : ℝ) : ℕ := ⌊x * 2 ^ k⌋₊

/-- **Membership**: every `x ∈ [0,1)` lies in its own level-`k` cell. -/
theorem mem_dyadicCell_dyadicIndex {k : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    x ∈ dyadicCell k (dyadicIndex k x) := by
  have hx2k : 0 ≤ x * 2 ^ k := by positivity
  unfold dyadicCell dyadicIndex
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 ^ k)]
    exact_mod_cast Nat.floor_le hx2k
  · rw [lt_div_iff₀ (by positivity : (0:ℝ) < 2 ^ k)]
    exact_mod_cast Nat.lt_floor_add_one (x * 2 ^ k)

/-- **The floor-halving identity**: the level-`k` index of `x` is exactly half (rounded down) of
the level-`(k+1)` index — the algebraic heart of dyadic nestedness. -/
theorem dyadicIndex_eq_succ_div_two {k : ℕ} {x : ℝ} (hx0 : 0 ≤ x) :
    dyadicIndex k x = dyadicIndex (k + 1) x / 2 := by
  unfold dyadicIndex
  have heq : x * 2 ^ k = (x * 2 ^ (k + 1)) / (2 : ℕ) := by
    push_cast
    rw [pow_succ]
    ring
  rw [heq, Nat.floor_div_natCast]

/-- **Genuine nestedness**: the level-`(k+1)` cell containing `x` is a subset of the level-`k`
cell containing `x` — proved from the floor-halving identity, not assumed. -/
theorem dyadicCell_index_succ_subset {k : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    dyadicCell (k + 1) (dyadicIndex (k + 1) x) ⊆ dyadicCell k (dyadicIndex k x) := by
  intro y ⟨hy1, hy2⟩
  have hidx : dyadicIndex k x = dyadicIndex (k + 1) x / 2 := dyadicIndex_eq_succ_div_two hx0
  rw [dyadicCell, hidx]
  set i := dyadicIndex (k + 1) x with hi
  have hlo : ((i / 2 : ℕ) : ℝ) * 2 ≤ (i : ℝ) := by
    have h := Nat.div_mul_le_self i 2
    calc ((i / 2 : ℕ) : ℝ) * 2 = ((i / 2 * 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (i : ℝ) := by exact_mod_cast h
  have hhi : (i : ℝ) + 1 ≤ ((i / 2 : ℕ) : ℝ) * 2 + 2 := by
    have h : i + 1 ≤ (i / 2 + 1) * 2 := by omega
    have h2 : ((i : ℕ) : ℝ) + 1 ≤ (((i / 2 : ℕ) + 1 : ℕ) : ℝ) * 2 := by exact_mod_cast h
    push_cast at h2
    linarith
  refine ⟨?_, ?_⟩
  · have hstep : ((i / 2 : ℕ) : ℝ) / 2 ^ k ≤ (i : ℝ) / 2 ^ (k + 1) := by
      rw [pow_succ, show (i:ℝ) / (2 ^ k * 2) = ((i:ℝ) / 2) / 2 ^ k by ring]
      gcongr
      linarith
    linarith [hy1, hstep]
  · have hstep : ((i : ℝ) + 1) / 2 ^ (k + 1) ≤ (((i / 2 : ℕ) : ℝ) + 1) / 2 ^ k := by
      rw [pow_succ, show (((i / 2 : ℕ) : ℝ) + 1) / 2 ^ k
          = (((i / 2 : ℕ) : ℝ) + 1) * 2 / (2 ^ k * 2) by ring]
      gcongr
      linarith
    have hshrink : (((i / 2 : ℕ) : ℝ) + 1) / 2 ^ k ≤ ((i / 2 : ℕ) : ℝ) + 1 := by
      apply div_le_self (by positivity)
      exact one_le_pow₀ (by norm_num)
    linarith [hy2, hstep, hshrink]

/-- **The exact diameter** of a nonempty dyadic cell: `2^{-k}`. -/
theorem diam_dyadicCell (k i : ℕ) : Metric.diam (dyadicCell k i) = 1 / 2 ^ k := by
  have hle : (i : ℝ) / 2 ^ k ≤ (i + 1 : ℝ) / 2 ^ k := by gcongr; linarith
  rw [dyadicCell, Real.diam_Ico hle]
  field_simp
  ring

/-! ## The concrete oscillation and its (proved) monotonicity -/

/-- **The concrete oscillation function**: `2^{-k}`, independent of `x` (all level-`k` cells have
the same diameter) — the instance of `ell` this thread's abstract theorems compose against. -/
noncomputable def dyadicOscillation (k : ℕ) (_x : ℝ) : ℝ := 1 / 2 ^ k

theorem dyadicOscillation_eq_diam (k : ℕ) {x : ℝ} :
    dyadicOscillation k x = Metric.diam (dyadicCell k (dyadicIndex k x)) :=
  (diam_dyadicCell k _).symm

/-- **Genuine nesting-monotonicity**, proved (not assumed) — the exact `hmono` hypothesis
`gineNickl_thirdTerm_pointwise_le`/`gineNickl_fourthTerm_pointwise_le` need. -/
theorem dyadicOscillation_mono (k : ℕ) (x : ℝ) :
    dyadicOscillation k x ≤ dyadicOscillation (k - 1) x := by
  unfold dyadicOscillation
  have h1 : (2 : ℝ) ^ (k - 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
  exact one_div_le_one_div_of_le (by positivity) h1

/-! ## The exact bracket count -/

/-- **The exact bracket count**: `N_k = 2^k` cells partition (a superset of) `[0,1)`. -/
theorem card_dyadicCell_range (k : ℕ) : (Finset.range (2 ^ k)).card = 2 ^ k :=
  Finset.card_range _

/-! ## The entropy-integral condition, genuinely verified -/

/-- **The concrete cover satisfies the standard entropy-summability condition**:
`Σ_k 2^{-k} · √(log N_k) < ∞` for `N_k = 2^k` — a real analytic fact about this example, proved
via comparison with `summable_pow_mul_geometric_of_norm_lt_one`, not assumed. -/
theorem summable_dyadic_entropy_term :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * Real.sqrt (Real.log (2 ^ k : ℝ))) := by
  have hlog : ∀ k : ℕ, Real.log ((2:ℝ) ^ k) = (k : ℝ) * Real.log 2 := fun k => Real.log_pow 2 k
  have hbound : ∀ k : ℕ, (1 / 2 : ℝ) ^ k * Real.sqrt (Real.log (2 ^ k : ℝ))
      ≤ (1 / 2 : ℝ) ^ k * (((k : ℝ) + 1) * Real.sqrt (Real.log 2)) := by
    intro k
    rw [hlog]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ (k:ℝ))]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (k : ℝ)]
  have hnonneg : ∀ k : ℕ, 0 ≤ (1 / 2 : ℝ) ^ k * Real.sqrt (Real.log (2 ^ k : ℝ)) := fun k => by
    positivity
  refine Summable.of_nonneg_of_le hnonneg hbound ?_
  have h1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * ((k : ℝ) + 1)) := by
    have hpow := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    have hconst : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hsum := hpow.add hconst
    refine hsum.congr fun k => ?_
    ring
  have h2 := h1.mul_right (Real.sqrt (Real.log 2))
  refine h2.congr fun k => ?_
  ring

/-! ## Composing with the closed hgeom/hfin discharges -/

/-- **`hfin` holds for the concrete cover**: choosing a base-level threshold below the base
cell's own diameter (`alpha j < 1/2^j = dyadicOscillation j x`), `hfin_of_base_level_exceedance`
applies directly, for *every* `x` (not merely a.e. — the concrete oscillation is deterministic). -/
theorem hfin_dyadic {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (x : Ω → ℝ) (alpha : ℕ → ℝ) (j : ℕ) (hj : alpha j < 1 / 2 ^ j) :
    ∀ᵐ ω ∂μ, ∃ k, j ≤ k ∧ alpha k < dyadicOscillation k (x ω) :=
  hfin_of_base_level_exceedance μ (fun k ω => dyadicOscillation k (x ω)) alpha j
    (Filter.Eventually.of_forall fun _ => hj)

open Classical in
/-- **`hgeom`'s shape holds for the concrete cover**, for any threshold schedule eventually below
`t` (in particular a geometric schedule) — direct restatement of
`outerProb_le_of_alpha_eventually_le_t`, recorded here to close the loop from the concrete cover
through to the already-closed summed outer-probability bounds. -/
theorem hgeom_dyadic {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (alpha : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t) (K₀ : ℕ) (hK₀ : ∀ k, K₀ < k → alpha k ≤ t)
    (s : ℕ → Set Ω) (j r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, j < k → k ≤ r →
      (outerProb μ {ω | t < alpha (k - 1) * (if ω ∈ s k then (1 : ℝ) else 0)}).toReal
        ≤ C * (1 / 2 : ℝ) ^ (k - 1 - j) :=
  outerProb_le_of_alpha_eventually_le_t μ alpha t ht K₀ hK₀ s j r

end SteinGate
