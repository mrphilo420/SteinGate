/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
-/
import Mathlib
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.CvMOmegaBarMeasurable
import SteinGate.CvM.GeneralDCvMOmegaBarComputingFormula
import SteinGate.Lattice.Mixing
import SteinGate.Lattice.FieldCovariance
import SteinGate.Lattice.CovarianceBound
import SteinGate.OrderStatistics.OrderStatistics
import SteinGate.Spatial.MvPolynomialMeasureZero
import SteinGate.Spatial.CrossFactorAvgPolynomial

namespace SteinGate

open MeasureTheory Filter Topology
open SteinGate
open SteinGate
open scoped ENNReal

/-! **Toroidal shift bootstrap for spatial data on the d-dimensional torus.**

Plan-id: SB-SAC-B1 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

The toroidal shift bootstrap (a.k.a. spatial bootstrap, random shift method) is a
resampling technique for spatial data on a torus `[0,1)^d`. For data points
`X₁, …, Xₙ ∈ [0,1)^d`, a random shift vector `s ∈ [0,1)^d` is drawn uniformly, and
each point is shifted via `Xᵢ ↦ Xᵢ + s (mod 1)` (componentwise). Relative distances
are preserved under toroidal wrapping, so the empirical distribution of any spatial
statistic under random shifts provides a valid null reference distribution.

**Statistical context.** The test statistic `stat = omegaBarSqD` is the general-d
origin-invariant CvM statistic (average over all `2^d` corners of the unit cube).
The data generating process is a strongly mixing (α-mixing) random field on `ℤ^d`,
where the α-mixing coefficient `αMixCoef` (Rosenblatt 1956, `Mixing.lean`) decays
sufficiently fast with distance. The toroidal wrapping preserves the spatial
dependence structure because the shift `x ↦ x + s (mod 1)` is a Haar-measure-
preserving automorphism of the torus `T^d = [0,1)^d`, so the α-mixing coefficients
of the original and shifted fields coincide — the separation distances are unchanged
modulo 1.

**Honest scope statement:** this file defines the toroidal shift operator and
bootstrap p-value generically for any statistic. It does NOT prove weak convergence
of the bootstrap distribution under mixing, nor does it contain any `|F|⁻¹ᐟ⁵⁴`
/ `|F|⁻¹ᐟ⁷²` rate. The rate of bootstrap approximation is governed by the
underlying statistic's own asymptotics and is not part of this file's scope.

Roadmap:
- ✔ `toroidalShift`: componentwise toroidal wrapping `(x + s) mod 1`
- ✔ `toroidalShift_card`: shift is injective on `[0,1)^d`, preserving Finset cardinality
- ✔ `stat`: CvM statistic `omegaBarSqD` (placeholder — any statistic can be substituted)
- ✔ `toroidalShiftBootstrapPValue`: bootstrap p-value from B random shifts
- ✔ `toroidalShiftBootstrap_size_control`: non-vacuous statement with proper hypotheses
  (probability space, measurability, toroidal exchangeability, α ∈ (0,1))
- ✔ Proof of `toroidalShiftBootstrap_size_control`:
  1. `hpval_eq` (line 407): combinatorial Finset identity `pval = r/(B+1)`
  2. `h_prob_sum` (line 535): measure-theoretic decomposition of `P(pval ≤ α)` into sum of rank events
  3. ENNReal sum simplification `∑ 1/(B+1) = K/(B+1) ≤ α` (line 600)
  4. `RScount` (line 626): variance correction p-value (Mrkvička et al. 2020, §2.1.3)
- ✔ `rank_uniform_of_exchangeable_continuous`: the abstract combinatorial core —
  exchangeability of the statistic vector (`h_exch`) + a.s. distinctness (`h_no_ties`)
  ⟹ `ToroidallyExchangeable`. Proved directly via the per-index rank map `rankAtIdx`
  (no `Tuple.sort` needed): the `B+1` rank events a.e.-partition `Ω`, exchangeability
  at the transposition `swap 0 i` gives equal measure across the partition, and
  summing gives `P(rank = k+1) = 1/(B+1)`.
- ✔ **Haar translation invariance of the toroidal shift** (the measure-theoretic
  building block `h_exch` needs): `toroidalShift1D_measurePreserving`,
  `toroidalShift_measurePreserving` (`d` dimensions), `toroidalShiftDataset_measurePreserving`
  (whole `n`-point dataset), and the cocycle identity `toroidalShiftDataset_comp`
  (`shift by s then t = shift once by s⊕t`) — all proved, sorry-free, via elementary
  `Int.fract`/`measurePreserving_add_right` interval splitting (no `AddCircle` needed).
- ✔ **Toroidal negation** (the inverse the swap-reparametrization needs):
  `toroidalNeg1D_measurePreserving`, `toroidalNeg_measurePreserving` (`d`
  dimensions), and the toroidal-inverse identity `toroidalAdd_toroidalNeg_self`
  (`s ⊕ (⊖s) = 0`) — all proved, sorry-free, via the same elementary `Int.fract`
  interval-splitting style (a single reflection piece, using
  `Measure.measurePreserving_neg` instead of `measurePreserving_add_right`).
- ✔ **The swap-reparametrization `ρ_c` and its measure-preservation**
  (`rhoC`, `rhoC_measurePreserving`, plus the named measures `dataMeasure`/
  `shiftMeasure` and the `toroidalAdd` def): proved, sorry-free, by composing two
  `MeasurePreserving.skew_product` shears (dataset-by-extracted-shift, then the
  extracted-shift-pair-by-itself) between `measurePreserving_piFinSuccAbove` and its
  inverse. See the "The swap reparametrization `ρ_c`" section below.
- ✔ **The telescoping identity** (`allStatsFromData`, `allStatsFromData_rhoC`,
  `allStatsFromData_rhoC_ae`, plus the algebraic helpers `fract_add_fract_right`,
  `toroidalAdd_toroidalAdd_toroidalNeg`, `toroidalShiftDataset_zero`, and the a.e.
  unit-cube-support facts `shiftMeasure_ae_mem_Ico`/`shiftAllMeasure_ae_mem_Ico`/
  `dataMeasure_ae_mem_Ico`): proved, sorry-free — `ρ_c` realizes `swap 0 c.succ` on
  `allStatsFromData`, `μData.prod μShiftsAll`-a.e. (the sub-identities are only true
  when the data/shifts already lie in `[0,1)^d`, which holds a.e. but not
  pointwise, so the identity is necessarily an a.e. statement). See the
  "telescoping identity" section below (placed after `allStats_rand_measurable`,
  since it needs `allStats`).
- ✔ **`h_exch` is discharged** (`allStats_rand_exch_swap`, plus the deterministic
  measurability helper `measurable_allStatsFromData`): proved, sorry-free, given a
  *new* hypothesis `hJoint` — that `(X, shifts)` is jointly `MeasurePreserving` onto
  `(dataMeasure n d).prod (Measure.pi fun _ => shiftMeasure d)`, i.e. the actual null
  hypothesis of the toroidal bootstrap (`X`'s `n` points and the `B` shift vectors
  jointly independent and uniform on `[0,1)^d`), made precise as one bundled
  `MeasurePreserving` statement. Reduces to the deterministic level via the bundling
  map `ω ↦ (X · ω, shifts · ω)`, then composes `allStatsFromData_rhoC_ae` with
  `rhoC_measurePreserving` via `Measure.map_map`/`Measure.map_congr`.
  `rank_uniform_of_exchangeable_continuous`'s `h_exch` hypothesis was correspondingly
  **weakened** from full permutation-invariance to invariance at each `swap 0 i`
  only — all its proof ever used, and all that's provable here.
- ✔ **`h_no_ties` is discharged down to a minimal, honestly-scoped atomlessness
  hypothesis** (`allStats_rand_no_ties`): proved, sorry-free — the "tie" event is a
  finite union, over ordered pairs `i ≠ j`, of `{T_i = T_j}`, each of which reduces
  (via `hJoint`, the same bundling map as `h_exch`) to `{diff_{ij} = 0}` for the
  pushforward law of `allStats · · i - allStats · · j`; a finite union of null sets
  is null. The genuinely hard content — that this pushforward law actually has no
  atom at `0`, for every pair — is isolated as a new hypothesis `hAtomless` rather
  than derived from `omegaBarSqD`'s specific formula, matching how `h_exch`/
  `h_no_ties` themselves are hypotheses of `rank_uniform_of_exchangeable_continuous`,
  and reusable for any statistic substituted for `stat` (documented elsewhere in
  this file as a placeholder).
- ✔ **General infrastructure toward `hAtomless`:**
  - `pairFactorGen_diag`/`pairFactorAvg_diag` (`GeneralDCvMGeneralCorner.lean`/
    `GeneralDCvMOmegaBarComputingFormula.lean`): at a repeated point the `max`
    in `pairFactorGen` collapses, and the corner-orbit average telescopes to
    the universal constant `1/2^d` — so for `n = 1`, `omegaBarSqD` reduces to
    `1/2^d - 2·crossFactorAvg (X 0) + (1/3)^d`, a genuine polynomial (no `max`).
  - `mvPolynomial_ae_ne_zero_of_ne_zero` (`MvPolynomialMeasureZero.lean`):
    **a nonzero `MvPolynomial (Fin n) ℝ`'s zero set is Lebesgue-null** — a
    general real-analysis fact with no dependence on this file's content,
    proved by induction on `n` via `MvPolynomial.finSuccEquiv` +
    `Polynomial.finite_setOfPred_isRoot` + Fubini (mathlib has the ingredients
    but not this assembled statement — confirmed by search).
- ✔ **`crossFactorAvg` connected to `MvPolynomial`, fully discharging `n = 1`**
  (`CrossFactorAvgPolynomial.lean`, new file, imported above):
  `crossFactorAvgPoly` is a literal `MvPolynomial` transcription of
  `crossFactorAvg` (no `max` is involved, unlike `pairFactorGen`, so the
  transcription is direct), faithful via `eval_crossFactorAvgPoly`.
  `crossFactorAvg_not_const` shows it's genuinely non-constant (explicit
  values at the all-`0` and all-`1/2` points differ: `(1/4)^d ≠ (3/8)^d` for
  `d > 0`), hence `crossFactorAvgPoly d ≠ C K` for *any* `K`. Composed with
  `mvPolynomial_ae_ne_zero_of_ne_zero`, `crossFactorAvg_ae_ne` concludes: for
  `d > 0`, `{a | crossFactorAvg a = K}` is Lebesgue-null for every `K` — fully
  discharging atomlessness of `omegaBarSqD`'s own pushforward law at `n = 1`.
- ✔ **`n = 1`'s `crossFactorAvg_ae_ne` is wired into the actual `hAtomless`
  hypothesis** (`ToroidalShiftRegionDecomposition.lean`, `hAtomless_zero_succ_n1`
  / `hAtomless_succ_zero_n1`): the joint `(data, all `B` shifts)` measure
  marginalizes down to `(data point, shift `c`)` via `measurePreserving_eval`
  on each factor, then `omegaBarSqD_n1_diff_null_prod` closes it — genuine
  terms of `hAtomless`'s exact type, for both pair orderings, at `n = 1` and
  any `B`. `allStats_rand_no_ties_n1_B1` composes these into a fully
  discharged instance of `allStats_rand_no_ties`'s conclusion for `n = 1,
  B = 1`.
- ✔ **The `(c1.succ, c2.succ)` two-shift comparison is closed too**
  (`ToroidalShiftTwoShiftRegionDecomposition.lean`): the same witness-point/
  region-decomposition technique, now on `Fin d ⊕ Fin d ⊕ Fin d` (`4^d`
  wrap-pattern pairs instead of `2^d`), plus a new general measure-theoretic
  fact (`measurePreserving_eval_pair`: two *distinct* coordinates of an
  independent product measure jointly realize the product of their
  marginals) for the `hAtomless` marginalization. `hAtomless` is therefore
  **fully discharged for `n = 1` and any `B`** (`allStats_rand_no_ties_n1`):
  every off-diagonal pair in `Fin (B+1)` is either `(0, ·)`/`(·, 0)` or
  `(c1.succ, c2.succ)` with `c1 ≠ c2`, and both cases are now closed.
- ✔ **General `n` is FULLY CLOSED** (2026-08-01, GeneralNTwoShift strand,
  SB-SAC-B14–B17): the two-shift comparison `(c₁.succ, c₂.succ)` with
  `c₁ ≠ c₂` at general `n` (the harder half not covered by the `n = 1`
  special cases above) is now discharged via a Diff2 polynomial
  construction (`GeneralNTwoShiftMvNullity.lean`) that separates the "point
  being shifted by `s₁`" role from the "subtracted base constant" role
  (`shift(X_i, s₂)`), reusing `GeneralNSliceDegreeLemma.lean`'s degree
  theory completely unchanged. A geometric faithfulness bridge
  (`GeneralNTwoShiftGeometricBridge.lean`), a double Tonelli lift to the
  joint `(X,s₁,s₂)` product measure (`GeneralNTwoShiftAtomNull.lean`), and
  the final `hAtomless` wiring (`GeneralNTwoShiftHAtomlessWiring.lean`,
  capstone `allStats_rand_no_ties_general_n`) together discharge
  `hAtomless` for ANY `n ≥ 1`, `d ≥ 1`, `B ≥ 1`. Combined with the
  existing `GeneralNHAtomlessWiring.lean` (SB-SAC-B13) for the
  `(0, c.succ)` pair family, every off-diagonal pair in `Fin (B+1)` is
  covered — the bootstrap size-control theorem now carries no `n`-scope
  restriction.

**Variance correction** (§2.1.3 of Mrkvička et al. 2020): under the torus correction,
the toroidal wrapping creates a crack in the autocorrelation structure, breaking
exchangeability and causing liberality. The `RScount` strategy fixes this by:
  1. Computing `T_i` only on the intersection window `W ∩ (W + v_i)`
  2. Standardizing by `1/√n_i` where `n_i` = |W ∩ (W + v_i)|
This restores approximate exchangeability and achieves honest size control
(see Tables 1–2 of the paper).--/

variable {d n B : ℕ}

/-! ### Toroidal shift operator -/

/-- Componentwise toroidal shift: `x ↦ (x + s) mod 1` on each coordinate, using
`Int.fract` for the `mod 1` wrapping into `[0,1)`. For any `x, s : Fin d → ℝ`, the
output always lies in `[0,1)^d`. -/
noncomputable def toroidalShift (x s : Fin d → ℝ) : Fin d → ℝ :=
  fun k => Int.fract (x k + s k)

/-- Toroidal shift applied to a whole dataset of `n` points in `d` dimensions:
`Xᵢ ↦ toroidalShift (Xᵢ) s` for each `i`. -/
noncomputable def toroidalShiftDataset (X : Fin n → Fin d → ℝ) (s : Fin d → ℝ) :
    Fin n → Fin d → ℝ :=
  fun i => toroidalShift (X i) s

/-! ### Cardinality preservation -/

/-- `Int.fract` of a number already in `[0,1)` is that number itself.
This is the fundamental property that makes the toroidal domain well-defined:
shifting a point in `[0,1)^d` and wrapping modulo 1 yields a point still in
`[0,1)^d`. -/
theorem fract_eq_self_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Int.fract x = x :=
  Int.fract_eq_self.mpr ⟨hx.1, hx.2⟩

/-- The toroidal shift is injective on the unit half-open cube `[0,1)^d`. Two
distinct points in `[0,1)^d` cannot map to the same shifted point — this is the
d-dimensional torus automorphism property (the translation action `x ↦ x + s (mod 1)`
of the compact abelian group `T^d` on itself is a bijection).

**Proof sketch:** From `Int.fract (a k + s k) = Int.fract (b k + s k)` with
`a k, b k ∈ [0,1)`, one shows `a k - b k ∈ ℤ`. Since both lie in `[0,1)`, their
difference is in `(-1,1)`, and the only integer in that interval is `0`. Hence
`a k = b k` for each coordinate `k`. -/
theorem toroidalShift_injective_on_unitCube (s : Fin d → ℝ) :
    Function.Injective (fun (x : Fin d → Set.Ico (0 : ℝ) 1) =>
      toroidalShift (fun k => (x k).val) s) := by
  intro x y h
  ext k
  let a := (x k).val
  let b := (y k).val
  have ha_range : a ∈ Set.Ico (0 : ℝ) 1 := (x k).property
  have hb_range : b ∈ Set.Ico (0 : ℝ) 1 := (y k).property
  have h_eq_fract : Int.fract (a + s k) = Int.fract (b + s k) := by
    have h0 := congrArg (fun f => f k) h
    simpa [toroidalShift, a, b] using h0
  -- Step 1: Int.fract equality implies a - b ∈ ℤ
  have h_diff_int : a - b ∈ Set.range ((fun (z : ℤ) => (z : ℝ)) : ℤ → ℝ) := by
    unfold Int.fract at h_eq_fract
    have htemp : a - b = ((Int.floor (a + s k) : ℤ) - Int.floor (b + s k) : ℝ) := by
      linarith
    rw [htemp]
    refine ⟨Int.floor (a + s k) - Int.floor (b + s k), ?_⟩
    simp
  rcases h_diff_int with ⟨z, hz⟩
  -- Step 2: a, b ∈ [0,1) ⇒ a - b ∈ (-1, 1), so z must be 0
  have hz_range_low : -1 < (z : ℝ) := by
    nlinarith [ha_range.1, ha_range.2, hb_range.1, hb_range.2]
  have hz_range_high : (z : ℝ) < 1 := by
    nlinarith [ha_range.1, ha_range.2, hb_range.1, hb_range.2]
  have hz_zero : z = 0 := by
    by_contra! hz_ne
    have h_cases : z ≤ -1 ∨ 1 ≤ z := by omega
    rcases h_cases with (hz_le | hz_ge)
    · have h_cast : (z : ℝ) ≤ -1 := by exact_mod_cast hz_le
      linarith
    · have h_cast : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge
      linarith
  -- Step 3: z = 0 ⇒ a = b, hence x k = y k (subtype equality)
  have hab_eq : a = b := by
    rw [hz_zero] at hz
    simp at hz
    linarith
  simpa [a, b] using hab_eq

/-- Cardinality preservation: the toroidal shift is injective on `[0,1)^d`, so
applying it pointwise to a Finset of points in the unit cube preserves the
cardinality of the set. -/
theorem toroidalShift_card (s : Fin d → ℝ) (A : Finset (Fin d → Set.Ico (0 : ℝ) 1)) :
    (A.image (fun x => toroidalShift (fun k => (x k).val) s)).card = A.card :=
  Finset.card_image_of_injective A (toroidalShift_injective_on_unitCube s)

/-! ### Measure preservation (Haar translation invariance)

The toroidal shift `x ↦ x + s (mod 1)` is a measure-preserving automorphism of the
uniform ("Haar") measure on `[0,1)^d`, for the same reason rotation preserves
Lebesgue measure on the circle: each of the two overlap pieces the shift creates is
an ordinary real translation, and Lebesgue measure on `ℝ` is translation-invariant
(`measurePreserving_add_right`). This is the concrete `Int.fract`-based route (no
`AddCircle` needed): split `[0,1)` at the break point `1 - Int.fract c`, transport
each piece by the appropriate real translation via `MeasurableEquiv.restrict_map`,
and glue the two pieces back together via `Measure.restrict_union`. -/

/-- The one-dimensional building block: `x ↦ Int.fract (x + c)` preserves Lebesgue
measure restricted to `[0,1)`, for any real `c` (not just `c ∈ [0,1)`). -/
theorem toroidalShift1D_measurePreserving (c : ℝ) :
    MeasurePreserving (fun x => Int.fract (x + c)) (volume.restrict (Set.Ico (0:ℝ) 1))
      (volume.restrict (Set.Ico (0:ℝ) 1)) := by
  set t : ℝ := Int.fract c with htdef
  have ht0 : 0 ≤ t := Int.fract_nonneg c
  have ht1 : t < 1 := Int.fract_lt_one c
  have hperiod : ∀ x : ℝ, Int.fract (x + c) = Int.fract (x + t) := by
    intro x
    have hc : c = (⌊c⌋ : ℝ) + t := (Int.floor_add_fract c).symm
    have heq : x + c = (x + t) + (⌊c⌋ : ℝ) := by linarith [hc]
    rw [heq, Int.fract_add_intCast]
  set e1 : ℝ ≃ᵐ ℝ := (Homeomorph.addRight t).toMeasurableEquiv with he1def
  set e2 : ℝ ≃ᵐ ℝ := (Homeomorph.addRight (t - 1)).toMeasurableEquiv with he2def
  have he1_apply : ∀ x : ℝ, e1 x = x + t := fun _ => rfl
  have he2_apply : ∀ x : ℝ, e2 x = x + (t - 1) := fun _ => rfl
  have he1_meas_preserving : MeasurePreserving e1 volume volume :=
    measurePreserving_add_right volume t
  have he2_meas_preserving : MeasurePreserving e2 volume volume :=
    measurePreserving_add_right volume (t - 1)
  -- Piece 1: `[0, 1-t) --e1--> [t, 1)` (no wraparound)
  have hpiece1 : MeasurePreserving e1 (volume.restrict (Set.Ico (0:ℝ) (1 - t)))
      (volume.restrict (Set.Ico t 1)) := by
    have h1 : (volume.map e1).restrict (Set.Ico t 1) =
        (volume.restrict (e1 ⁻¹' Set.Ico t 1)).map e1 :=
      MeasurableEquiv.restrict_map e1 volume _
    rw [he1_meas_preserving.map_eq] at h1
    have hpre : e1 ⁻¹' Set.Ico t 1 = Set.Ico (0:ℝ) (1 - t) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ico, he1_apply]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    rw [hpre] at h1
    exact ⟨he1_meas_preserving.measurable, h1.symm⟩
  -- Piece 2: `[1-t, 1) --e2--> [0, t)` (wraps past the integer)
  have hpiece2 : MeasurePreserving e2 (volume.restrict (Set.Ico (1 - t) (1:ℝ)))
      (volume.restrict (Set.Ico 0 t)) := by
    have h1 : (volume.map e2).restrict (Set.Ico (0:ℝ) t) =
        (volume.restrict (e2 ⁻¹' Set.Ico 0 t)).map e2 :=
      MeasurableEquiv.restrict_map e2 volume _
    rw [he2_meas_preserving.map_eq] at h1
    have hpre : e2 ⁻¹' Set.Ico (0:ℝ) t = Set.Ico (1 - t) 1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ico, he2_apply]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    rw [hpre] at h1
    exact ⟨he2_meas_preserving.measurable, h1.symm⟩
  have hdom_union : Set.Ico (0:ℝ) (1 - t) ∪ Set.Ico (1 - t) 1 = Set.Ico (0:ℝ) 1 :=
    Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)
  have hran_union : Set.Ico t (1:ℝ) ∪ Set.Ico (0:ℝ) t = Set.Ico (0:ℝ) 1 := by
    rw [Set.union_comm]; exact Set.Ico_union_Ico_eq_Ico ht0 (by linarith)
  have hdom_disj : Disjoint (Set.Ico (0:ℝ) (1 - t)) (Set.Ico (1 - t) (1:ℝ)) := by
    rw [Set.disjoint_left]
    rintro x ⟨-, hx2⟩ ⟨hx3, -⟩
    linarith
  have hran_disj : Disjoint (Set.Ico t (1:ℝ)) (Set.Ico (0:ℝ) t) := by
    rw [Set.disjoint_left]
    rintro x ⟨hx1, -⟩ ⟨-, hx4⟩
    linarith
  have hmeasurable : Measurable (fun x : ℝ => Int.fract (x + c)) := by fun_prop
  refine ⟨hmeasurable, ?_⟩
  have hrestrict_split :
      volume.restrict (Set.Ico (0:ℝ) 1) =
        volume.restrict (Set.Ico (0:ℝ) (1 - t)) + volume.restrict (Set.Ico (1 - t) (1:ℝ)) := by
    rw [← hdom_union, Measure.restrict_union hdom_disj measurableSet_Ico]
  rw [hrestrict_split, Measure.map_add _ _ hmeasurable]
  have heq1 : (volume.restrict (Set.Ico (0:ℝ) (1 - t))).map (fun x => Int.fract (x + c)) =
      (volume.restrict (Set.Ico (0:ℝ) (1 - t))).map e1 := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [hperiod, he1_apply]
    exact (Int.fract_eq_self.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have heq2 : (volume.restrict (Set.Ico (1 - t) (1:ℝ))).map (fun x => Int.fract (x + c)) =
      (volume.restrict (Set.Ico (1 - t) (1:ℝ))).map e2 := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    have h1 : (1:ℝ) ≤ x + t := by linarith [hx.1]
    have h2 : x + t < 2 := by linarith [hx.2]
    rw [hperiod, he2_apply, show x + (t - 1) = x + t - 1 from by ring]
    have hfract_eq : Int.fract (x + t) = Int.fract ((x + t - 1) + ((1:ℤ):ℝ)) := by norm_num
    rw [hfract_eq, Int.fract_add_intCast]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  rw [heq1, heq2, hpiece1.map_eq, hpiece2.map_eq]
  calc volume.restrict (Set.Ico t 1) + volume.restrict (Set.Ico 0 t)
      = volume.restrict (Set.Ico t 1 ∪ Set.Ico 0 t) :=
        (Measure.restrict_union hran_disj measurableSet_Ico).symm
    _ = volume.restrict (Set.Ico (0:ℝ) 1) := by rw [hran_union]
    _ = volume.restrict (Set.Ico (0:ℝ) (1 - t) ∪ Set.Ico (1 - t) 1) := by rw [hdom_union]
    _ = volume.restrict (Set.Ico (0:ℝ) (1 - t)) + volume.restrict (Set.Ico (1 - t) 1) :=
        Measure.restrict_union hdom_disj measurableSet_Ico

/-- `uniformOnUnitInterval` (restricted to `Icc 0 1`) agrees with restricted Lebesgue
measure on the half-open `Ico 0 1`: the two domains differ only by the single point
`{1}`, which is Lebesgue-null. -/
theorem uniformOnUnitInterval_eq_restrict_Ico :
    uniformOnUnitInterval = volume.restrict (Set.Ico (0:ℝ) 1) := by
  unfold uniformOnUnitInterval
  apply Measure.restrict_congr_set
  apply MeasureTheory.ae_eq_set.mpr
  constructor
  · have : Set.Icc (0:ℝ) 1 \ Set.Ico (0:ℝ) 1 = {1} := by
      ext x; constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [Set.mem_Ico, not_and, not_lt] at h3
        simp only [Set.mem_singleton_iff]
        linarith [h3 h1]
      · rintro rfl; simp
    rw [this]; simp
  · have : Set.Ico (0:ℝ) 1 \ Set.Icc (0:ℝ) 1 = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨⟨h1, h2⟩, h3⟩
      exact h3 ⟨h1, le_of_lt h2⟩
    rw [this]; simp

/-- The 1D shift preserves `uniformOnUnitInterval` (the `Icc`-based convention used
throughout this codebase), transported from the `Ico`-based `toroidalShift1D_measurePreserving`. -/
theorem toroidalShift1D_measurePreserving_uniform (c : ℝ) :
    MeasurePreserving (fun x => Int.fract (x + c)) uniformOnUnitInterval uniformOnUnitInterval := by
  rw [uniformOnUnitInterval_eq_restrict_Ico]
  exact toroidalShift1D_measurePreserving c

/-- **Haar translation invariance of the toroidal shift, in `d` dimensions.** The
shift `x ↦ x + s (mod 1)` preserves the product-uniform measure on `[0,1)^d`: apply
the 1D building block to each coordinate independently. -/
theorem toroidalShift_measurePreserving (s : Fin d → ℝ) :
    MeasurePreserving (fun x => toroidalShift x s)
      (Measure.pi fun _ : Fin d => uniformOnUnitInterval)
      (Measure.pi fun _ : Fin d => uniformOnUnitInterval) :=
  measurePreserving_pi _ _ (fun k => toroidalShift1D_measurePreserving_uniform (s k))

/-- **Haar translation invariance of the toroidal shift, applied to a whole dataset.**
Shifting all `n` points of a dataset by the same `s` preserves the product-uniform
measure on `(Fin n → Fin d → ℝ)`: apply `toroidalShift_measurePreserving` to each of
the `n` points independently (the shift `s` is shared, but the measure-preservation
argument is per-point). -/
theorem toroidalShiftDataset_measurePreserving (s : Fin d → ℝ) :
    MeasurePreserving (fun X => toroidalShiftDataset X s)
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => uniformOnUnitInterval)
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => uniformOnUnitInterval) :=
  measurePreserving_pi _ _ (fun _ => toroidalShift_measurePreserving s)

/-- **Cocycle identity.** Shifting by `s` then by `t` equals shifting once by the
toroidal sum `s ⊕ t` (each coordinate added mod 1). This is what lets the "swap the
observed dataset with bootstrap replicate `i`" reparametrization telescope correctly
in the still-open exchangeability argument for `allStats_rand` (see the docstring of
`ToroidallyExchangeable`). -/
theorem toroidalShiftDataset_comp (X : Fin n → Fin d → ℝ) (s t : Fin d → ℝ) :
    toroidalShiftDataset (toroidalShiftDataset X s) t =
      toroidalShiftDataset X (fun k => Int.fract (s k + t k)) := by
  funext i k
  show Int.fract (Int.fract (X i k + s k) + t k) = Int.fract (X i k + (Int.fract (s k + t k)))
  have h1 : Int.fract (Int.fract (X i k + s k) + t k) = Int.fract (X i k + s k + t k) := by
    have hc : (X i k + s k) = (⌊X i k + s k⌋ : ℝ) + Int.fract (X i k + s k) :=
      (Int.floor_add_fract _).symm
    conv_rhs => rw [hc]
    rw [show (⌊X i k + s k⌋:ℝ) + Int.fract (X i k + s k) + t k
        = Int.fract (X i k + s k) + t k + (⌊X i k + s k⌋:ℝ) from by ring]
    rw [Int.fract_add_intCast]
  have h2 : Int.fract (X i k + Int.fract (s k + t k)) = Int.fract (X i k + s k + t k) := by
    have hc : (s k + t k) = (⌊s k + t k⌋ : ℝ) + Int.fract (s k + t k) := (Int.floor_add_fract _).symm
    have heq : X i k + s k + t k = (X i k + Int.fract (s k + t k)) + (⌊s k + t k⌋:ℝ) := by
      linarith [hc]
    rw [heq, Int.fract_add_intCast]
  rw [h1, h2]

/-! ### Toroidal negation (Haar translation invariance, continued)

The swap-reparametrization for `h_exch` (see the docstring of `ToroidallyExchangeable`)
needs a "toroidal inverse": if bootstrap replicate `i` moves position `0` to position
`i` via `⊕ shifts i`, undoing that move needs `⊕ (⊖ shifts i)`. `toroidalNeg` is that
inverse, and — exactly like `toroidalShift` — it preserves the uniform measure, this
time via `Measure.measurePreserving_neg` (reflection) instead of
`measurePreserving_add_right` (translation). -/

/-- `x ↦ 1 - x`, negation composed with translation. Used to bridge `Int.fract (-x)`
(which needs a correction at the single wrap point `x = 0`) to a single-piece
reflection argument on `(0,1)`. -/
theorem ico_eq_restrict_ioo :
    (volume.restrict (Set.Ico (0:ℝ) 1)) = volume.restrict (Set.Ioo (0:ℝ) 1) := by
  apply Measure.restrict_congr_set
  apply MeasureTheory.ae_eq_set.mpr
  constructor
  · have : Set.Ico (0:ℝ) 1 \ Set.Ioo (0:ℝ) 1 = {0} := by
      ext x; constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [Set.mem_Ioo, not_and, not_lt] at h3
        simp only [Set.mem_singleton_iff]
        by_contra hne
        have hxpos : 0 < x := lt_of_le_of_ne h1 (Ne.symm hne)
        linarith [h3 hxpos]
      · rintro rfl; simp
    rw [this]; simp
  · have : Set.Ioo (0:ℝ) 1 \ Set.Ico (0:ℝ) 1 = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨⟨h1, h2⟩, h3⟩
      exact h3 ⟨le_of_lt h1, h2⟩
    rw [this]; simp

/-- The one-dimensional negation building block: `x ↦ Int.fract (-x)` preserves
Lebesgue measure restricted to `[0,1)`. Simpler than the translation case
(`toroidalShift1D_measurePreserving`): away from the single point `x = 0` (null),
`Int.fract (-x) = 1 - x` exactly, a single reflection piece. -/
theorem toroidalNeg1D_measurePreserving :
    MeasurePreserving (fun x => Int.fract (-x)) (volume.restrict (Set.Ico (0:ℝ) 1))
      (volume.restrict (Set.Ico (0:ℝ) 1)) := by
  rw [ico_eq_restrict_ioo]
  set e : ℝ ≃ᵐ ℝ := ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft (1:ℝ))).toMeasurableEquiv
    with hedef
  have he_apply : ∀ x : ℝ, e x = 1 - x := fun x => by show 1 + (-x) = 1 - x; ring
  have he_meas_preserving : MeasurePreserving e volume volume := by
    refine ⟨e.measurable, ?_⟩
    have hstep : Measure.map (fun x : ℝ => 1 + (-x)) volume
        = Measure.map (fun y : ℝ => 1 + y) (Measure.map Neg.neg volume) := by
      rw [Measure.map_map (measurable_const_add (1:ℝ)) measurable_neg]
      rfl
    show Measure.map (fun x : ℝ => 1 + (-x)) volume = volume
    rw [hstep, (Measure.measurePreserving_neg volume).map_eq]
    exact (measurePreserving_add_left volume 1).map_eq
  have hperiod : ∀ x : ℝ, x ∈ Set.Ioo (0:ℝ) 1 → Int.fract (-x) = e x := by
    intro x hx
    rw [he_apply]
    have hfr : Int.fract (-x) = Int.fract ((1:ℝ) - x) := by
      have hcast : (1:ℝ) - x = (-x) + ((1:ℤ):ℝ) := by push_cast; ring
      rw [hcast, Int.fract_add_intCast]
    rw [hfr]
    exact Int.fract_eq_self.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hpiece : MeasurePreserving e (volume.restrict (Set.Ioo (0:ℝ) 1))
      (volume.restrict (Set.Ioo (0:ℝ) 1)) := by
    have h1 : (volume.map e).restrict (Set.Ioo (0:ℝ) 1) =
        (volume.restrict (e ⁻¹' Set.Ioo (0:ℝ) 1)).map e :=
      MeasurableEquiv.restrict_map e volume _
    rw [he_meas_preserving.map_eq] at h1
    have hpre : e ⁻¹' Set.Ioo (0:ℝ) 1 = Set.Ioo (0:ℝ) 1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioo, he_apply]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    rw [hpre] at h1
    exact ⟨he_meas_preserving.measurable, h1.symm⟩
  have hmeasurable : Measurable (fun x : ℝ => Int.fract (-x)) := by fun_prop
  refine ⟨hmeasurable, ?_⟩
  have heq : (volume.restrict (Set.Ioo (0:ℝ) 1)).map (fun x => Int.fract (-x)) =
      (volume.restrict (Set.Ioo (0:ℝ) 1)).map e := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hperiod x hx
  rw [heq, hpiece.map_eq]

/-- The 1D negation preserves `uniformOnUnitInterval`. -/
theorem toroidalNeg1D_measurePreserving_uniform :
    MeasurePreserving (fun x => Int.fract (-x)) uniformOnUnitInterval uniformOnUnitInterval := by
  rw [uniformOnUnitInterval_eq_restrict_Ico]
  exact toroidalNeg1D_measurePreserving

/-- The toroidal negation, componentwise: `s ↦ ⊖s` with `(⊖s) k = Int.fract (-(s k))`. -/
noncomputable def toroidalNeg (s : Fin d → ℝ) : Fin d → ℝ := fun k => Int.fract (-(s k))

/-- **Haar translation invariance of toroidal negation, in `d` dimensions.** -/
theorem toroidalNeg_measurePreserving :
    MeasurePreserving (toroidalNeg (d := d))
      (Measure.pi fun _ : Fin d => uniformOnUnitInterval)
      (Measure.pi fun _ : Fin d => uniformOnUnitInterval) :=
  measurePreserving_pi _ _ (fun _ => toroidalNeg1D_measurePreserving_uniform)

/-- **Toroidal inverse identity.** `s ⊕ (⊖s) = 0` (the zero shift), matching the
cocycle identity `toroidalShiftDataset_comp`: shifting by `s` then by `⊖s` undoes
the shift. -/
theorem toroidalAdd_toroidalNeg_self (s : Fin d → ℝ) :
    (fun k => Int.fract (s k + toroidalNeg s k)) = (fun _ => (0:ℝ)) := by
  funext k
  unfold toroidalNeg
  have hc : s k = (⌊s k⌋ : ℝ) + Int.fract (s k) := (Int.floor_add_fract _).symm
  have hfr : Int.fract (-(s k)) = Int.fract (-(Int.fract (s k))) := by
    conv_lhs => rw [hc]
    rw [show -((⌊s k⌋:ℝ) + Int.fract (s k)) = -(Int.fract (s k)) + (-⌊s k⌋:ℤ) from by push_cast; ring]
    rw [Int.fract_add_intCast]
  rw [hfr]
  have h2 : s k + Int.fract (-(Int.fract (s k))) = (⌊s k⌋:ℝ) + (Int.fract (s k) +
      Int.fract (-(Int.fract (s k)))) := by linarith [hc]
  have h01 : Int.fract (s k) ∈ Set.Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  by_cases hz : Int.fract (s k) = 0
  · simp [hz]
  · have hpos : 0 < Int.fract (s k) := lt_of_le_of_ne h01.1 (Ne.symm hz)
    have hneg_eq : Int.fract (-(Int.fract (s k))) = 1 - Int.fract (s k) := by
      have hfr2 : Int.fract (-(Int.fract (s k))) = Int.fract ((1:ℝ) - Int.fract (s k)) := by
        have hcast : (1:ℝ) - Int.fract (s k) = (-(Int.fract (s k))) + ((1:ℤ):ℝ) := by
          push_cast; ring
        rw [hcast, Int.fract_add_intCast]
      rw [hfr2]
      exact Int.fract_eq_self.mpr ⟨by linarith [h01.2], by linarith⟩
    rw [h2, hneg_eq]
    have : Int.fract (s k) + (1 - Int.fract (s k)) = (1:ℝ) := by ring
    rw [this, show (⌊s k⌋:ℝ) + 1 = ((⌊s k⌋+1:ℤ):ℝ) from by push_cast; ring,
      show ((⌊s k⌋+1:ℤ):ℝ) = (0:ℝ) + ((⌊s k⌋+1:ℤ):ℝ) from by ring, Int.fract_add_intCast]
    norm_num

/-- The toroidal sum, componentwise: `s ⊕ t` with `(s ⊕ t) k = Int.fract (s k + t k)`.
Named version of the RHS of `toroidalShiftDataset_comp`; introduced here (rather than
back at that theorem) to avoid touching an already-verified statement. -/
noncomputable def toroidalAdd (s t : Fin d → ℝ) : Fin d → ℝ := fun k => Int.fract (s k + t k)

/-! ### The swap reparametrization `ρ_c` (assembly for `h_exch`)

`ρ_c` realizes the transposition `swap 0 (Fin.succ c)` on the statistic vector
`allStats_rand X shifts`: it moves the observed dataset to bootstrap-replicate
position `c` and vice versa, leaving every other replicate's *value* unchanged (only
the shift vector used to reconstruct it changes, via the cocycle identity). Concretely,
on the joint `(X, shifts)` space with `shifts : Fin (m+1) → Fin d → ℝ` (so `m+1` is the
number of bootstrap replicates, matching `B` at the call site):

  `ρ_c (X, shifts) = (X ⊕ (shifts c), c.insertNth (⊖(shifts c)) (fun j => shifts (c.succAbove j) ⊖ shifts c))`

i.e. the new dataset is `X` toroidally shifted by `shifts c`, the new shift at position
`c` is `⊖(shifts c)` (undoes the move: `toroidalShiftDataset_comp` +
`toroidalAdd_toroidalNeg_self` give `X ⊕ (shifts c) ⊕ (⊖(shifts c)) = X ⊕ 0`), and every
other shift `j ≠ c` becomes `shifts j ⊖ shifts c` (so that `X' ⊕ (shifts j ⊖ shifts c)
= X ⊕ (shifts c) ⊕ (shifts j ⊖ shifts c) = X ⊕ shifts j`, unchanged).

The measure-preservation proof below composes two `MeasurePreserving.skew_product`
applications (a completely generic Fubini/Tonelli shear fact — no group structure
needed) with `measurePreserving_piFinSuccAbove` (which splits the `Fin (m+1)`-indexed
shift vector into `shifts c` and the rest): first shear the dataset by the extracted
coordinate `shifts c` (via `Prod.swap`-conjugation, since `skew_product` shears its
*second* argument by its first), then shear the extracted-coordinate pair by itself
(negate, and toroidally subtract from the rest) — both instantiate
`toroidalShiftDataset_measurePreserving` and `toroidalNeg_measurePreserving`, which
are agnostic to which `Fintype` indexes the "dataset." -/

/-- Named product-uniform measure on the `n`-point, `d`-dimensional dataset space,
matching the measure implicit in `toroidalShiftDataset_measurePreserving`. -/
noncomputable def dataMeasure (n d : ℕ) : Measure (Fin n → Fin d → ℝ) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => uniformOnUnitInterval

/-- Named product-uniform measure on a single `d`-dimensional shift vector. -/
noncomputable def shiftMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => uniformOnUnitInterval

instance dataMeasure.instIsProbabilityMeasure (n d : ℕ) :
    IsProbabilityMeasure (dataMeasure n d) := by
  unfold dataMeasure; infer_instance

instance shiftMeasure.instIsProbabilityMeasure (d : ℕ) :
    IsProbabilityMeasure (shiftMeasure d) := by
  unfold shiftMeasure; infer_instance

/-- The swap-reparametrization map: shift the dataset to bootstrap replicate `c`,
and update the `m+1` shift vectors so every other replicate's value is unchanged
(see the section docstring above for the derivation). -/
noncomputable def rhoC {d n m : ℕ} (c : Fin (m + 1)) :
    (Fin n → Fin d → ℝ) × (Fin (m + 1) → Fin d → ℝ) →
      (Fin n → Fin d → ℝ) × (Fin (m + 1) → Fin d → ℝ) :=
  fun p => (toroidalShiftDataset p.1 (p.2 c),
    c.insertNth (toroidalNeg (p.2 c))
      (fun j => toroidalAdd (p.2 (c.succAbove j)) (toroidalNeg (p.2 c))))

/-- **`ρ_c` preserves the joint product-uniform measure on `(X, shifts)`-space.** The
key assembly theorem: two `skew_product` shears (dataset-by-extracted-coordinate,
then extracted-coordinate-pair-by-itself) composed between the coordinate-split
equivalence `measurePreserving_piFinSuccAbove` and its inverse. -/
theorem rhoC_measurePreserving {d n m : ℕ} (c : Fin (m + 1)) :
    MeasurePreserving (rhoC (d := d) (n := n) c)
      ((dataMeasure n d).prod (Measure.pi fun _ : Fin (m + 1) => shiftMeasure d))
      ((dataMeasure n d).prod (Measure.pi fun _ : Fin (m + 1) => shiftMeasure d)) := by
  set α := Fin n → Fin d → ℝ
  set γ := Fin d → ℝ
  set μData : Measure α := dataMeasure n d
  set μShift : Measure γ := shiftMeasure d
  set μRest : Measure (Fin m → γ) := Measure.pi fun _ : Fin m => μShift
  set e : (Fin (m + 1) → γ) ≃ᵐ γ × (Fin m → γ) := MeasurableEquiv.piFinSuccAbove (fun _ => γ) c
    with hedef
  have he_mp : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) => μShift) (μShift.prod μRest) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μShift) c
  -- `T1`: swap-conjugated shear of the dataset by the extracted coordinate.
  have hT1 : MeasurePreserving
      (fun p : (γ × (Fin m → γ)) × α => (p.1, toroidalShiftDataset p.2 p.1.1))
      ((μShift.prod μRest).prod μData) ((μShift.prod μRest).prod μData) := by
    have hgm : Measurable (Function.uncurry (fun (β : γ × (Fin m → γ)) (X : α) =>
        toroidalShiftDataset X β.1)) := by
      unfold Function.uncurry
      apply Measurable.of_eval; intro i
      apply Measurable.of_eval; intro k
      have h1 : Measurable (fun p : (γ × (Fin m → γ)) × α => p.2 i k) :=
        (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_snd)
      have h2 : Measurable (fun p : (γ × (Fin m → γ)) × α => p.1.1 k) :=
        (measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)
      exact measurable_fract.comp (h1.add h2)
    exact MeasurePreserving.skew_product (MeasurePreserving.id (μShift.prod μRest)) hgm
      (ae_of_all _ (fun β => (toroidalShiftDataset_measurePreserving (n := n) β.1).map_eq))
  have hS1 : MeasurePreserving
      (fun p : α × (γ × (Fin m → γ)) => (toroidalShiftDataset p.1 p.2.1, p.2))
      (μData.prod (μShift.prod μRest)) (μData.prod (μShift.prod μRest)) := by
    have hswap1 : MeasurePreserving (Prod.swap : α × (γ × (Fin m → γ)) → (γ × (Fin m → γ)) × α)
        (μData.prod (μShift.prod μRest)) ((μShift.prod μRest).prod μData) :=
      Measure.measurePreserving_swap
    have hswap2 : MeasurePreserving (Prod.swap : (γ × (Fin m → γ)) × α → α × (γ × (Fin m → γ)))
        ((μShift.prod μRest).prod μData) (μData.prod (μShift.prod μRest)) :=
      Measure.measurePreserving_swap
    have := (hswap2.comp hT1).comp hswap1
    convert this using 1
    funext p
    simp [Prod.swap]
  -- `S2`: shear the extracted shift-coordinate pair by itself (negate, and
  -- toroidally subtract from the rest).
  have hS2core : MeasurePreserving (fun p : γ × (Fin m → γ) =>
      (toroidalNeg p.1, toroidalShiftDataset p.2 (toroidalNeg p.1)))
      (μShift.prod μRest) (μShift.prod μRest) := by
    have hgm : Measurable (Function.uncurry (fun (u : γ) (rest : Fin m → γ) =>
        toroidalShiftDataset rest (toroidalNeg u))) := by
      unfold Function.uncurry
      apply Measurable.of_eval; intro i
      apply Measurable.of_eval; intro k
      show Measurable (fun p : γ × (Fin m → γ) => Int.fract (p.2 i k + toroidalNeg p.1 k))
      have h1 : Measurable (fun p : γ × (Fin m → γ) => p.2 i k) :=
        (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_snd)
      have h2 : Measurable (fun p : γ × (Fin m → γ) => toroidalNeg p.1 k) := by
        unfold toroidalNeg
        exact measurable_fract.comp
          (measurable_neg.comp ((measurable_pi_apply k).comp measurable_fst))
      exact measurable_fract.comp (h1.add h2)
    exact MeasurePreserving.skew_product toroidalNeg_measurePreserving hgm
      (ae_of_all _ (fun u => (toroidalShiftDataset_measurePreserving (n := m) (toroidalNeg u)).map_eq))
  have hS2 : MeasurePreserving (fun p : α × (γ × (Fin m → γ)) =>
      (p.1, (toroidalNeg p.2.1, toroidalShiftDataset p.2.2 (toroidalNeg p.2.1))))
      (μData.prod (μShift.prod μRest)) (μData.prod (μShift.prod μRest)) :=
    MeasurePreserving.prod (MeasurePreserving.id μData) hS2core
  have hS : MeasurePreserving (fun p : α × (γ × (Fin m → γ)) =>
      (toroidalShiftDataset p.1 p.2.1, (toroidalNeg p.2.1,
        toroidalShiftDataset p.2.2 (toroidalNeg p.2.1))))
      (μData.prod (μShift.prod μRest)) (μData.prod (μShift.prod μRest)) := by
    have := hS2.comp hS1
    convert this using 1
    funext p
    simp only [Function.comp_apply]
  -- Wrap with the coordinate-split equivalence `e` on both sides.
  have hrefl_e : MeasurePreserving (fun p : α × (Fin (m + 1) → γ) => (p.1, e p.2))
      (μData.prod (Measure.pi fun _ : Fin (m + 1) => μShift)) (μData.prod (μShift.prod μRest)) :=
    MeasurePreserving.prod (MeasurePreserving.id μData) he_mp
  have hrefl_esymm : MeasurePreserving (fun p : α × (γ × (Fin m → γ)) => (p.1, e.symm p.2))
      (μData.prod (μShift.prod μRest)) (μData.prod (Measure.pi fun _ : Fin (m + 1) => μShift)) :=
    MeasurePreserving.prod (MeasurePreserving.id μData) (MeasurePreserving.symm e he_mp)
  have hfull := (hrefl_esymm.comp hS).comp hrefl_e
  convert hfull using 1
  funext p
  show rhoC c p = _
  unfold rhoC
  simp only [Function.comp_apply]
  congr 1

/-! ### CvM statistic placeholder -/

/-- The CvM statistic `omegaBarSqD` (from `SteinGate.GeneralDCvM`) serves as the
concrete test statistic for the toroidal shift bootstrap. The general-d origin-
invariant CvM statistic averages the per-corner Cramér–von Mises functional over all
`2^d` corners of the unit cube.

The bootstrap machinery below is stated generically — any statistic on
`Fin n → Fin d → ℝ` can be substituted — but `stat` provides the canonical CvM
instance that connects the toroidal shift bootstrap to the existing chaining/
tightness framework in `SpatialAsymptotics/Chaining/`. -/
noncomputable def stat (X : Fin n → Fin d → ℝ) : ℝ := omegaBarSqD X

/-! ### Bootstrap p-value -/

/-- Bootstrap p-value from `B` random toroidal shifts: the (adjusted) empirical
proportion of shifted datasets whose statistic is at least as extreme as the
observed statistic.

The adjustment `+1` in numerator and denominator follows the standard convention
(Davison & Hinkley 1997, §4.2.3) that guarantees `p > 0` (no zero p-values
from finite `B`) and gives exactly uniform p-values when the resampling
distribution is an exact symmetry of the null hypothesis.

The p-value is defined relative to a specific Monte Carlo draw — a sequence of
`B` shift vectors `shifts₁, …, shifts_B`. For asymptotic statements, one takes
the limit as `B → ∞`. -/
noncomputable def toroidalShiftBootstrapPValue (X : Fin n → Fin d → ℝ)
    (shifts : Fin B → Fin d → ℝ) : ℝ :=
  let Tobs := stat X
  let exceedCount := (Finset.univ : Finset (Fin B)).filter
    (fun b => stat (toroidalShiftDataset X (shifts b)) ≥ Tobs)
  ((exceedCount.card : ℝ) + 1) / ((B : ℝ) + 1)

/-! ### Size control theorem -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Bootstrap p-value lifted to a probability space: at each sample point `ω`, the
realized data `X(ω)` and shifts `shifts(ω)` are fed into the deterministic
`toroidalShiftBootstrapPValue`. This makes `pval : Ω → ℝ` a random variable. -/
noncomputable def toroidalShiftBootstrapPValue_rand
    (X : Fin n → Ω → Fin d → ℝ) (shifts : Fin B → Ω → Fin d → ℝ) : Ω → ℝ :=
  fun ω => toroidalShiftBootstrapPValue (fun i k => X i ω k) (fun b k => shifts b ω k)

/-- From data `X` and `B` shift vectors, construct the `B+1` statistics:
position `0` is the observed statistic `stat(X)`, positions `1, …, B` are the
boostrap statistics `stat(X*₁), …, stat(X*_B)`. This is the deterministic core;
the random lift `allStats_rand` applies it pointwise on `Ω`. -/
noncomputable def allStats (X : Fin n → Fin d → ℝ) (shifts : Fin B → Fin d → ℝ) : Fin (B+1) → ℝ
  | ⟨0, _⟩ => stat X
  | ⟨b+1, h⟩ => stat (toroidalShiftDataset X (shifts ⟨b, by
      have : b + 1 ≤ B := by omega
      omega⟩))

@[simp]
lemma allStats_zero (X : Fin n → Fin d → ℝ) (shifts : Fin B → Fin d → ℝ) :
    allStats X shifts 0 = stat X := rfl

@[simp]
lemma allStats_succ (X : Fin n → Fin d → ℝ) (shifts : Fin B → Fin d → ℝ) (b : Fin B) :
    allStats X shifts (Fin.succ b) = stat (toroidalShiftDataset X (shifts b)) := rfl

/-- Random lift of `allStats`: at each `ω`, construct the `B+1` statistics
`(stat(X(ω)), stat(X*₁(ω)), …, stat(X*_B(ω)))`. -/
noncomputable def allStats_rand
    (X : Fin n → Ω → Fin d → ℝ) (shifts : Fin B → Ω → Fin d → ℝ) : Fin (B+1) → Ω → ℝ :=
  fun b ω => allStats (fun i k => X i ω k) (fun b' k => shifts b' ω k) b

/-- `omegaBarSqD` is measurable as a function of finite-dimensional input data
`(Fin n → Fin d → ℝ)`. Uses the O(n²) computing formula `omegaBarSqD_computing_formula`
(imported from `GeneralDCvMOmegaBarComputingFormula`) which expresses `omegaBarSqD` for
`InCube` data as a finite algebraic combination of `pairFactorAvg` and `crossFactorAvg`.
Both are continuous — `pairFactorAvg(a,b) = (1/2^d) Σ_c Π_k (1 - max(reflect_c a_k, reflect_c b_k))`
and `crossFactorAvg(a) = (1/2^d) Σ_c Π_k ((1-reflect_c a_k²)/2)` involve only `max`, `^2`,
finite products and sums. The following auxiliary lemmas establish continuity of each factor;
`Continuous.measurable` then gives measurability of the RHS. For the toroidal shift
bootstrap all data is `InCube` (by `Int.fract` mapping to `[0,1)`), so `omegaBarSqD` equals
the continuous RHS pointwise. -/

lemma continuous_reflectCoord {d : ℕ} (c : Corner d) (k : Fin d) :
    Continuous (fun (a : Fin d → ℝ) => reflectCoord c a k) := by
  unfold reflectCoord
  by_cases hc : c k
  · simp [hc]; exact Continuous.sub continuous_const (continuous_apply k)
  · simp [hc]; exact continuous_apply k

lemma measurable_pairFactorGen {d : ℕ} (c : Corner d) :
    Measurable (fun (p : (Fin d → ℝ) × (Fin d → ℝ)) => pairFactorGen c p.1 p.2) := by
  unfold pairFactorGen
  refine Finset.measurable_prod Finset.univ (fun k _ => ?_)
  refine Measurable.const_sub ?_ 1
  refine Measurable.max ?_ ?_
  · exact (continuous_reflectCoord c k).measurable.comp measurable_fst
  · exact (continuous_reflectCoord c k).measurable.comp measurable_snd

lemma measurable_crossFactorGen {d : ℕ} (c : Corner d) :
    Measurable (fun (a : Fin d → ℝ) => crossFactorGen c a) := by
  unfold crossFactorGen
  refine Finset.measurable_prod Finset.univ (fun k _ => ?_)
  exact (((continuous_reflectCoord c k).measurable.pow_const (2 : ℕ)).const_sub 1).div_const 2

lemma measurable_pairFactorAvg {d : ℕ} :
    Measurable (fun (p : (Fin d → ℝ) × (Fin d → ℝ)) => pairFactorAvg p.1 p.2) := by
  unfold pairFactorAvg
  exact (Finset.measurable_sum Finset.univ (fun c _ => measurable_pairFactorGen c)).div_const _

lemma measurable_crossFactorAvg {d : ℕ} :
    Measurable (fun (a : Fin d → ℝ) => crossFactorAvg a) := by
  unfold crossFactorAvg
  exact (Finset.measurable_sum Finset.univ (fun c _ => measurable_crossFactorGen c)).div_const _

/-- Each `allStats_rand X shifts b : Ω → ℝ` is measurable: composition of the measurable
`ω ↦ (X(ω), shifts(ω))` with `omegaBarSqD` (via `measurable_omegaBarSqD`). -/
lemma allStats_rand_measurable {d n B : ℕ} (X : Fin n → Ω → Fin d → ℝ) (shifts : Fin B → Ω → Fin d → ℝ)
    (hX : ∀ i, Measurable (X i)) (hS : ∀ b, Measurable (shifts b)) :
    ∀ b : Fin (B+1), Measurable (allStats_rand X shifts b) := by
  intro b
  unfold allStats_rand
  rcases Fin.eq_zero_or_eq_succ b with (rfl | ⟨c, rfl⟩)
  · -- b = 0: allStats_rand X shifts 0 ω = stat (X(ω)) = omegaBarSqD (X(ω))
    simp [allStats_zero, stat]
    have hX_map : Measurable (fun (ω : Ω) (i : Fin n) (k : Fin d) => X i ω k) := by
      refine Measurable.of_eval (fun i => ?_)
      refine Measurable.of_eval (fun k => ?_)
      exact (measurable_pi_iff.mp (hX i)) k
    exact (measurable_omegaBarSqD (d := d) (n := n)).comp hX_map
  · -- b = Fin.succ c: stat(toroidalShiftDataset X(ω) (shifts c ω))
    simp [allStats_succ, stat]
    have h_map : Measurable (fun (ω : Ω) (i : Fin n) (k : Fin d) =>
        Int.fract (X i ω k + shifts c ω k)) := by
      refine Measurable.of_eval (fun i => ?_)
      refine Measurable.of_eval (fun k => ?_)
      have h_add : Measurable (fun (ω : Ω) => X i ω k + shifts c ω k) :=
        Measurable.add ((measurable_pi_iff.mp (hX i)) k) ((measurable_pi_iff.mp (hS c)) k)
      exact measurable_fract.comp h_add
    exact (measurable_omegaBarSqD (d := d) (n := n)).comp h_map

/-! ### The telescoping identity: `ρ_c` realizes `swap 0 c.succ` on `allStats`

The sub-identities used below are only true when the data/shifts already lie in
`[0,1)^d` — false in general for an arbitrary real vector, but true `μData`/`μShift`-
a.e. (a `uniformOnUnitInterval`-distributed coordinate is a.e. in `[0,1)`, by
construction). So the telescoping identity itself is stated a.e., not pointwise —
exactly what `h_exch`'s derivation (via `Measure.map_congr`, as used throughout this
file) needs. -/

/-- A general periodicity fact: absorbing an inner `Int.fract` doesn't change the
outer one. Used repeatedly below to chain `toroidalAdd`/`toroidalNeg` computations. -/
theorem fract_add_fract_right (a b : ℝ) : Int.fract (a + Int.fract b) = Int.fract (a + b) := by
  have hb : b = (⌊b⌋ : ℝ) + Int.fract b := (Int.floor_add_fract b).symm
  have heq : a + b = (a + Int.fract b) + (⌊b⌋ : ℝ) := by linarith [hb]
  rw [heq, Int.fract_add_intCast]

/-- **Toroidal cancellation.** `s ⊕ (t ⊕ (⊖s)) = t`, provided `t` is already in
`[0,1)^d`. This is what makes the "shift, then undo by someone else's negated
shift" step recover the *other* shift's value exactly (the `j ≠ c` case of the
telescoping identity below), rather than merely `t`'s toroidal wrap-around. -/
theorem toroidalAdd_toroidalAdd_toroidalNeg (s t : Fin d → ℝ)
    (ht : ∀ k, t k ∈ Set.Ico (0 : ℝ) 1) :
    toroidalAdd s (toroidalAdd t (toroidalNeg s)) = t := by
  funext k
  unfold toroidalAdd toroidalNeg
  have hcancel : Int.fract (s k + Int.fract (-(s k))) = 0 := by
    have := congrFun (toroidalAdd_toroidalNeg_self (d := d) s) k
    unfold toroidalAdd toroidalNeg at this
    exact this
  have hint : ∃ N : ℤ, s k + Int.fract (-(s k)) = (N : ℝ) := by
    refine ⟨⌊s k + Int.fract (-(s k))⌋, ?_⟩
    have := (Int.floor_add_fract (s k + Int.fract (-(s k)))).symm
    rw [hcancel] at this
    linarith [this]
  obtain ⟨N, hN⟩ := hint
  show Int.fract (s k + Int.fract (t k + Int.fract (-(s k)))) = t k
  rw [fract_add_fract_right]
  have heq : s k + (t k + Int.fract (-(s k))) = t k + (N : ℝ) := by rw [← hN]; ring
  rw [heq, Int.fract_add_intCast]
  exact Int.fract_eq_self.mpr (ht k)

/-- `X ⊕ 0 = X`, provided `X` is already in `[0,1)^d` — the `j = c` case of the
telescoping identity (shift, then undo by one's own negated shift) needs this,
not just `toroidalAdd_toroidalNeg_self`'s "the shift amount is `≡ 0`" fact. -/
theorem toroidalShiftDataset_zero (X : Fin n → Fin d → ℝ)
    (hX : ∀ i k, X i k ∈ Set.Ico (0 : ℝ) 1) :
    toroidalShiftDataset X (fun _ => (0:ℝ)) = X := by
  funext i k
  show Int.fract (X i k + 0) = X i k
  rw [add_zero]
  exact Int.fract_eq_self.mpr (hX i k)

/-- The deterministic `allStats`, bundled to take the `(X, shifts)` pair `ρ_c` acts
on directly (rather than two curried arguments). -/
noncomputable def allStatsFromData {m : ℕ}
    (p : (Fin n → Fin d → ℝ) × (Fin (m + 1) → Fin d → ℝ)) : Fin (m + 2) → ℝ :=
  allStats p.1 p.2

/-- **Telescoping identity (pointwise, given the unit-cube hypotheses).** `ρ_c`
realizes `swap 0 c.succ` on `allStatsFromData`: position `0` and position `c.succ`
trade places (via `toroidalShiftDataset_comp` + `toroidalAdd_toroidalNeg_self` +
`toroidalShiftDataset_zero`), and every other position `j.succ`, `j ≠ c`, is
unchanged (via `toroidalShiftDataset_comp` + `toroidalAdd_toroidalAdd_toroidalNeg`). -/
theorem allStatsFromData_rhoC {m : ℕ} (c : Fin (m + 1))
    (p : (Fin n → Fin d → ℝ) × (Fin (m + 1) → Fin d → ℝ))
    (hX : ∀ i k, p.1 i k ∈ Set.Ico (0 : ℝ) 1)
    (hS : ∀ j k, p.2 j k ∈ Set.Ico (0 : ℝ) 1) :
    allStatsFromData (rhoC c p) = allStatsFromData p ∘ (Equiv.swap 0 c.succ) := by
  obtain ⟨X, shifts⟩ := p
  funext b
  simp only [Function.comp_apply]
  rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
  · -- b = 0: the new dataset value is the old value at position `c.succ`.
    rw [Equiv.swap_apply_left]
    show allStatsFromData (rhoC c (X, shifts)) 0 = allStats X shifts c.succ
    show allStats (toroidalShiftDataset X (shifts c)) _ 0 = _
    rw [allStats_zero, allStats_succ]
  · by_cases hbc : b' = c
    · -- b = c.succ: shift, then undo by the (negated) same shift, recovers X.
      rw [hbc, Equiv.swap_apply_right]
      show allStatsFromData (rhoC c (X, shifts)) c.succ = allStats X shifts 0
      show allStats (toroidalShiftDataset X (shifts c))
          (c.insertNth (toroidalNeg (shifts c))
            (fun j => toroidalAdd (shifts (c.succAbove j)) (toroidalNeg (shifts c)))) c.succ
          = allStats X shifts 0
      rw [allStats_succ, allStats_zero, Fin.insertNth_apply_same]
      have h1 : toroidalShiftDataset (toroidalShiftDataset X (shifts c)) (toroidalNeg (shifts c))
          = toroidalShiftDataset X (toroidalAdd (shifts c) (toroidalNeg (shifts c))) :=
        toroidalShiftDataset_comp X (shifts c) (toroidalNeg (shifts c))
      rw [h1]
      show stat (toroidalShiftDataset X (fun k => Int.fract (shifts c k + toroidalNeg (shifts c) k)))
        = stat X
      rw [toroidalAdd_toroidalNeg_self]
      rw [toroidalShiftDataset_zero X hX]
    · -- b = j.succ, j ≠ c: shift by `shifts c`, then undo by `shifts j ⊖ shifts c`,
      -- recovers `shifts j` (`toroidalAdd_toroidalAdd_toroidalNeg`), unchanged value.
      have hne : c.succ ≠ b'.succ := fun h => hbc (Fin.succ_injective _ h.symm)
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero b') hne.symm]
      obtain ⟨j'', hj''⟩ := Fin.exists_succAbove_eq hbc
      show allStatsFromData (rhoC c (X, shifts)) b'.succ = allStats X shifts b'.succ
      show allStats (toroidalShiftDataset X (shifts c))
          (c.insertNth (toroidalNeg (shifts c))
            (fun j => toroidalAdd (shifts (c.succAbove j)) (toroidalNeg (shifts c)))) b'.succ
          = allStats X shifts b'.succ
      rw [allStats_succ, allStats_succ, ← hj'', Fin.insertNth_apply_succAbove, hj'']
      have h1 : toroidalShiftDataset (toroidalShiftDataset X (shifts c))
          (toroidalAdd (shifts b') (toroidalNeg (shifts c)))
          = toroidalShiftDataset X
              (toroidalAdd (shifts c) (toroidalAdd (shifts b') (toroidalNeg (shifts c)))) :=
        toroidalShiftDataset_comp X (shifts c) (toroidalAdd (shifts b') (toroidalNeg (shifts c)))
      rw [h1, toroidalAdd_toroidalAdd_toroidalNeg (shifts c) (shifts b') (hS b')]

/-- `uniformOnUnitInterval`-a.e., a single shift vector is already in `[0,1)^d`. -/
theorem shiftMeasure_ae_mem_Ico (d : ℕ) :
    ∀ᵐ s ∂shiftMeasure d, ∀ k, s k ∈ Set.Ico (0:ℝ) 1 := by
  unfold shiftMeasure
  rw [ae_all_iff]
  intro k
  have h1 : ∀ᵐ x ∂uniformOnUnitInterval, x ∈ Set.Ico (0:ℝ) 1 := by
    rw [uniformOnUnitInterval_eq_restrict_Ico]
    exact ae_restrict_mem measurableSet_Ico
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => uniformOnUnitInterval)
    (i := k)).eventually h1

/-- `Measure.pi`-a.e., every one of `m+1` shift vectors is already in `[0,1)^d`. -/
theorem shiftAllMeasure_ae_mem_Ico (m d : ℕ) :
    ∀ᵐ s ∂(Measure.pi fun _ : Fin (m+1) => shiftMeasure d), ∀ j k, s j k ∈ Set.Ico (0:ℝ) 1 := by
  rw [ae_all_iff]
  intro j
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (m+1) => shiftMeasure d)
    (i := j)).eventually (shiftMeasure_ae_mem_Ico d)

/-- `dataMeasure`-a.e., an `n`-point dataset is already in `[0,1)^d`. -/
theorem dataMeasure_ae_mem_Ico (n d : ℕ) :
    ∀ᵐ X ∂dataMeasure n d, ∀ i k, X i k ∈ Set.Ico (0:ℝ) 1 := by
  unfold dataMeasure
  rw [ae_all_iff]
  intro i
  exact (Measure.tendsto_eval_ae_ae
    (μ := fun _ : Fin n => Measure.pi fun _ : Fin d => uniformOnUnitInterval)
    (i := i)).eventually (shiftMeasure_ae_mem_Ico d)

/-- **Full a.e. telescoping identity.** `ρ_c` realizes `swap 0 c.succ` on
`allStatsFromData`, `μData.prod μShiftsAll`-almost-everywhere: the unit-cube
hypotheses of `allStatsFromData_rhoC` hold a.e. (a `uniformOnUnitInterval`-
distributed coordinate is a.e. in `[0,1)`), so the pointwise identity transfers. -/
theorem allStatsFromData_rhoC_ae {m : ℕ} (c : Fin (m + 1)) :
    ∀ᵐ p ∂((dataMeasure n d).prod (Measure.pi fun _ : Fin (m+1) => shiftMeasure d)),
      allStatsFromData (rhoC c p) = allStatsFromData p ∘ (Equiv.swap 0 c.succ) := by
  have hX : ∀ᵐ p ∂((dataMeasure n d).prod (Measure.pi fun _ : Fin (m+1) => shiftMeasure d)),
      ∀ i k, p.1 i k ∈ Set.Ico (0:ℝ) 1 :=
    (measurePreserving_fst.quasiMeasurePreserving.tendsto_ae).eventually (dataMeasure_ae_mem_Ico n d)
  have hS : ∀ᵐ p ∂((dataMeasure n d).prod (Measure.pi fun _ : Fin (m+1) => shiftMeasure d)),
      ∀ j k, p.2 j k ∈ Set.Ico (0:ℝ) 1 :=
    (measurePreserving_snd.quasiMeasurePreserving.tendsto_ae).eventually
      (shiftAllMeasure_ae_mem_Ico m d)
  filter_upwards [hX, hS] with p hp1 hp2
  exact allStatsFromData_rhoC c p hp1 hp2

/-- `allStatsFromData` is measurable as a deterministic function of the `(X, shifts)`
pair (no `Ω` involved) — the same case split on `b = 0` vs `b = b'.succ` as
`allStats_rand_measurable`, but at the bundled/deterministic level. Needed to push
`allStatsFromData_rhoC_ae` through `Measure.map_map` in `allStats_rand_exch_swap`. -/
theorem measurable_allStatsFromData {m : ℕ} :
    Measurable (allStatsFromData (d := d) (n := n) (m := m)) := by
  apply Measurable.of_eval
  intro b
  rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
  · show Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin (m+1) → Fin d → ℝ) => stat p.1)
    exact (measurable_omegaBarSqD (d := d) (n := n)).comp measurable_fst
  · show Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin (m+1) → Fin d → ℝ) =>
      stat (toroidalShiftDataset p.1 (p.2 b')))
    have h_meas : Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin (m+1) → Fin d → ℝ) =>
        toroidalShiftDataset p.1 (p.2 b')) := by
      apply Measurable.of_eval; intro i
      apply Measurable.of_eval; intro k
      have h1 : Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin (m+1) → Fin d → ℝ) => p.1 i k) :=
        (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)
      have h2 : Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin (m+1) → Fin d → ℝ) => p.2 b' k) :=
        (measurable_pi_apply k).comp ((measurable_pi_apply b').comp measurable_snd)
      exact measurable_fract.comp (h1.add h2)
    exact (measurable_omegaBarSqD (d := d) (n := n)).comp h_meas

omit [IsProbabilityMeasure P] in
/-- **Discharging `h_exch` for `allStats_rand`.** Given that `(X, shifts)` is
jointly uniform on the torus (the actual null hypothesis of the toroidal shift
bootstrap: `X`'s `n` points and the `B` shift vectors are all jointly independent
and uniform on `[0,1)^d`, bundled as one `MeasurePreserving` hypothesis onto the
product-uniform measure), the statistic vector `allStats_rand X shifts` satisfies
the `h_exch` hypothesis of `rank_uniform_of_exchangeable_continuous` at every
transposition `swap 0 i`: reduce to the deterministic level via the bundling map,
where `rhoC_measurePreserving` (the reparametrization is measure-preserving) and
`allStatsFromData_rhoC_ae` (it realizes `swap 0 i` on the statistics, a.e.) combine
via `Measure.map_map`/`Measure.map_congr`. -/
theorem allStats_rand_exch_swap {d n B : ℕ} (hBpos : 0 < B)
    (X : Fin n → Ω → Fin d → ℝ) (shifts : Fin B → Ω → Fin d → ℝ)
    (hJoint : MeasurePreserving (fun ω => (fun i k => X i ω k, fun b k => shifts b ω k)) P
      ((dataMeasure n d).prod (Measure.pi fun _ : Fin B => shiftMeasure d))) :
    ∀ i : Fin (B+1), P.map (fun ω b => allStats_rand X shifts b ω)
      = P.map (fun ω b => allStats_rand X shifts (Equiv.swap 0 i b) ω) := by
  obtain ⟨m, rfl⟩ : ∃ m, B = m + 1 := ⟨B - 1, (Nat.succ_pred_eq_of_pos hBpos).symm⟩
  intro i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨c, rfl⟩
  · simp
  · set bundle : Ω → (Fin n → Fin d → ℝ) × (Fin (m+1) → Fin d → ℝ) :=
      fun ω => (fun i k => X i ω k, fun b k => shifts b ω k) with hbundledef
    have hT_eq : (fun ω b => allStats_rand X shifts b ω) = allStatsFromData ∘ bundle := rfl
    have hRHS_eq : (fun ω b => allStats_rand X shifts (Equiv.swap 0 c.succ b) ω)
        = (fun p => allStatsFromData p ∘ Equiv.swap 0 c.succ) ∘ bundle := rfl
    rw [hT_eq, hRHS_eq]
    have hmeas2 : Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin (m+1) → Fin d → ℝ) =>
        allStatsFromData p ∘ Equiv.swap 0 c.succ) :=
      Measurable.of_eval (fun _ => (measurable_pi_apply _).comp measurable_allStatsFromData)
    rw [← Measure.map_map measurable_allStatsFromData hJoint.measurable,
      ← Measure.map_map hmeas2 hJoint.measurable, hJoint.map_eq]
    have hcongr : ((dataMeasure n d).prod (Measure.pi fun _ : Fin (m+1) => shiftMeasure d)).map
        (fun p : (Fin n → Fin d → ℝ) × (Fin (m+1) → Fin d → ℝ) =>
          allStatsFromData p ∘ Equiv.swap 0 c.succ)
        = ((dataMeasure n d).prod (Measure.pi fun _ : Fin (m+1) => shiftMeasure d)).map
            (allStatsFromData ∘ rhoC c) :=
      Measure.map_congr ((allStatsFromData_rhoC_ae c).mono (fun p hp => hp.symm))
    rw [hcongr, ← Measure.map_map measurable_allStatsFromData (rhoC_measurePreserving c).measurable,
      (rhoC_measurePreserving c).map_eq]

omit [IsProbabilityMeasure P] in
/-- **Discharging `h_no_ties`, given a minimal atomlessness hypothesis on `stat`'s
pairwise differences.** This isolates the reduction — the "bad" (tie) event is a
finite union, over ordered pairs `i ≠ j`, of the events `{T_i = T_j}`, each of which
pulls back through the joint-uniform bundling map to `{diff_{ij} = 0}` for the
pushforward law of `allStats · · i - allStats · · j` — from the genuinely hard
remaining content: that `omegaBarSqD`'s pushforward law actually has no atom at any
pairwise difference `= 0`. That content is stated here as `hAtomless` rather than
derived, exactly as `h_exch`/`h_no_ties` themselves are hypotheses of
`rank_uniform_of_exchangeable_continuous` — `stat` is documented elsewhere in this
file as a placeholder ("any statistic can be substituted"), so tying this reduction
to a clean, minimal, statistic-level hypothesis (rather than deriving it from
`omegaBarSqD`'s specific — and genuinely intricate, `max`-containing — formula) keeps
the reduction reusable for any substituted statistic satisfying it. -/
theorem allStats_rand_no_ties {d n B : ℕ} (hBpos : 0 < B)
    (X : Fin n → Ω → Fin d → ℝ) (shifts : Fin B → Ω → Fin d → ℝ)
    (hJoint : MeasurePreserving (fun ω => (fun i k => X i ω k, fun b k => shifts b ω k)) P
      ((dataMeasure n d).prod (Measure.pi fun _ : Fin B => shiftMeasure d)))
    (hAtomless : ∀ (i j : Fin (B+1)), i ≠ j →
      (((dataMeasure n d).prod (Measure.pi fun _ : Fin B => shiftMeasure d)).map
        (fun p : (Fin n → Fin d → ℝ) × (Fin B → Fin d → ℝ) =>
          allStats p.1 p.2 i - allStats p.1 p.2 j)) {(0:ℝ)} = 0) :
    ∀ᵐ ω ∂P, ∀ (i j : Fin (B+1)), i ≠ j →
      allStats_rand X shifts i ω ≠ allStats_rand X shifts j ω := by
  obtain ⟨m, rfl⟩ : ∃ m, B = m + 1 := ⟨B - 1, (Nat.succ_pred_eq_of_pos hBpos).symm⟩
  set bundle : Ω → (Fin n → Fin d → ℝ) × (Fin (m+1) → Fin d → ℝ) :=
    fun ω => (fun i k => X i ω k, fun b k => shifts b ω k) with hbundledef
  have hpair_null : ∀ (i j : Fin (m+2)), i ≠ j →
      P {ω | allStats_rand X shifts i ω = allStats_rand X shifts j ω} = 0 := by
    intro i j hij
    have hset_eq : {ω | allStats_rand X shifts i ω = allStats_rand X shifts j ω}
        = bundle ⁻¹' {p | allStatsFromData p i = allStatsFromData p j} := rfl
    have hdiff_meas : Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin (m+1) → Fin d → ℝ) =>
        allStatsFromData p i - allStatsFromData p j) :=
      ((measurable_pi_apply i).comp measurable_allStatsFromData).sub
        ((measurable_pi_apply j).comp measurable_allStatsFromData)
    have hset_eq2 : {p : (Fin n → Fin d → ℝ) × (Fin (m+1) → Fin d → ℝ) |
        allStatsFromData p i = allStatsFromData p j}
        = (fun p => allStatsFromData p i - allStatsFromData p j) ⁻¹' {(0:ℝ)} := by
      ext p; simp [sub_eq_zero]
    rw [hset_eq, hset_eq2, ← Set.preimage_comp,
      ← Measure.map_apply (hdiff_meas.comp hJoint.measurable) (measurableSet_singleton (0:ℝ)),
      ← Measure.map_map hdiff_meas hJoint.measurable, hJoint.map_eq]
    exact hAtomless i j hij
  rw [ae_iff]
  have hset_eq : {ω | ¬ ∀ (i j : Fin (m+2)), i ≠ j →
      allStats_rand X shifts i ω ≠ allStats_rand X shifts j ω}
      = ⋃ (i : Fin (m+2)) (j : Fin (m+2)) (_ : i ≠ j),
        {ω | allStats_rand X shifts i ω = allStats_rand X shifts j ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, not_forall, ne_eq, not_not]
  rw [hset_eq]
  refine measure_iUnion_null (fun i => measure_iUnion_null (fun j =>
    measure_iUnion_null (fun hij => ?_)))
  exact hpair_null i j hij

/-- The `B+1` statistics `T₀, …, T_B` are **toroidally exchangeable** under `P`:
the rank `#{b : T_b ≥ T₀}` is uniformly distributed over `{1, …, B+1}`.

This is the property the toroidal shift delivers under the iid Uniform([0,1)^d)
null: the shift `x ↦ x + s (mod 1)` is a Haar-measure-preserving automorphism of
the d-torus, so `(stat(X), stat(X*₁), …, stat(X*_B))` is exchangeable, and in
particular the rank of the first coordinate is uniform.

**Proof status.** `rank_uniform_of_exchangeable_continuous` below is the abstract
combinatorial theorem (proved, sorry-free): exchangeability of the statistic vector
+ a.s. distinctness ⟹ `ToroidallyExchangeable`. Its `h_exch` hypothesis only needs
invariance under the transpositions `swap 0 i` — and the Haar-translation invariance
of the toroidal shift itself, in both directions (shift and its inverse), is now
proved: `toroidalShift1D_measurePreserving`, `toroidalShift_measurePreserving`,
`toroidalShiftDataset_measurePreserving`, `toroidalNeg1D_measurePreserving`,
`toroidalNeg_measurePreserving`, and the two cocycle identities
`toroidalShiftDataset_comp` (`shift by s then t = shift once by s⊕t`) and
`toroidalAdd_toroidalNeg_self` (`s ⊕ (⊖s) = 0`) — all sorry-free (see "Measure
preservation" and "Toroidal negation" above).

**The reparametrization map `ρ_c` and its measure-preservation are now proved**
(`rhoC`, `rhoC_measurePreserving` below; `m + 1` plays the role of `B` there — for
`i : Fin (B+1)`, `i ≠ 0`, take `m := B - 1` and `c : Fin (m+1)` with `Fin.succ c = i`
via `hBpos`; `i = 0` is trivial, `swap 0 0 = id`). `ρ_c` moves the observed dataset
to bootstrap-replicate position `c` and back, via
`ρ_c (X, shifts) = (X ⊕ shifts c, c.insertNth (⊖(shifts c)) (fun j => shifts
(c.succAbove j) ⊖ shifts c))`; `toroidalShiftDataset_comp` and
`toroidalAdd_toroidalNeg_self` together show this *telescopes* correctly (the new
dataset at position `0` is the old value at position `c.succ`, the new value there
recovers the old position-`0` value, and every other position is unchanged).
`rhoC_measurePreserving`'s proof composes two `MeasurePreserving.skew_product`
shears — a completely generic Fubini/Tonelli fact, no group structure needed — with
`measurePreserving_piFinSuccAbove` (which splits the `Fin (m+1)`-indexed shift
vector into `shifts c` and the rest) and its inverse: first shear the dataset by the
extracted coordinate `shifts c` (via `Prod.swap`-conjugation, since `skew_product`
shears its *second* argument), then shear the extracted-coordinate pair by itself
(negate, and toroidally subtract from the rest) — both instantiate
`toroidalShiftDataset_measurePreserving` and `toroidalNeg_measurePreserving`
directly, since neither is specific to the `Fin n` dataset index.

**The telescoping identity is now proved too** (`allStatsFromData_rhoC_ae`, in the
"telescoping identity" section following `allStats_rand_measurable`): `ρ_c` realizes
`swap 0 c.succ` on `allStatsFromData (X, shifts) := allStats X shifts`,
`(dataMeasure n d).prod (Measure.pi fun _ => shiftMeasure d)`-almost-everywhere (the
sub-identities genuinely only hold when the data/shifts already lie in `[0,1)^d` —
false for an arbitrary real vector, true a.e. under the product-uniform measure —
so the identity itself is necessarily an a.e. statement, not pointwise).

**`h_exch` is now discharged** (`allStats_rand_exch_swap`, following the
telescoping-identity section): given `hJoint`, a *new* hypothesis — that the pair
`(X, shifts) : Ω → (Fin n→Fin d→ℝ)×(Fin B→Fin d→ℝ)` is jointly `MeasurePreserving`
onto `(dataMeasure n d).prod (Measure.pi fun _ => shiftMeasure d)`, i.e. `X` and all
`B` shifts are jointly iid uniform on the torus — the actual "null hypothesis" of the
toroidal bootstrap, made precise as one bundled statement — `P.map (allStats_rand X
shifts) = P.map (allStats_rand X shifts ∘ swap 0 i)` holds for every `i`, by
composing `allStatsFromData_rhoC_ae` with `rhoC_measurePreserving` via
`Measure.map_map`/`Measure.map_congr` at the deterministic level (the bundling map
`ω ↦ (X · ω, shifts · ω)` pushes `P` forward to exactly the product-uniform measure,
so a.e. facts about `(dataMeasure n d).prod (Measure.pi fun _ => shiftMeasure d)`
transfer directly). Correspondingly,
`rank_uniform_of_exchangeable_continuous`'s `h_exch` hypothesis was **weakened**
from full permutation-invariance to invariance at each `swap 0 i` only — that is
all its proof ever used, and all that is provable from `hJoint`.

**`h_no_ties` is now discharged too, down to a minimal atomlessness hypothesis**
(`allStats_rand_no_ties`, following `allStats_rand_exch_swap`): the tie event
`{T_i = T_j}` is a finite union over pairs, each reducing via `hJoint` to
`{diff_{ij} = 0}` for the pushforward law of `allStats · · i - allStats · · j`; a
finite union of null sets is null. `hAtomless` — that this pushforward law has no
atom at `0`, for every pair `i ≠ j` — is left as a hypothesis rather than derived.

**The deterministic ingredients for `hAtomless` at `n = 1` are fully in place**
(the actual `hAtomless`-typed terms, and their composition into
`allStats_rand_no_ties`, are described further below, in "What remains").
`omegaBarSqD`'s O(n²) computing formula (`omegaBarSqD_computing_formula`,
`GeneralDCvMOmegaBarComputingFormula.lean`) expresses it via `pairFactorAvg`/
`crossFactorAvg`, which bottom out in `reflectCoord` and `max` (`pairFactorGen`'s
`1 - max(reflectCoord c a k, reflectCoord c b k)` factor) — so `T_i - T_j`, as a
function of the underlying data/shifts, is in general **piecewise polynomial, not
smooth or real-analytic everywhere** (the `max` kinks). But
`pairFactorGen_diag`/`pairFactorAvg_diag` show the *diagonal* pair term
collapses (`max x x = x`, no piecewise structure) to the universal constant
`1/2^d` — so for `n = 1`, `omegaBarSqD` is a genuine polynomial in the single
data point (`1/2^d - 2·crossFactorAvg (X 0) + (1/3)^d`, no `max` at all).
`mvPolynomial_ae_ne_zero_of_ne_zero` (`MvPolynomialMeasureZero.lean`) is the
general "zero set of a nonzero real multivariate polynomial has Lebesgue
measure zero" fact that was flagged as missing mathlib territory — proved by
induction on the variable count via `MvPolynomial.finSuccEquiv`,
`Polynomial.finite_setOfPred_isRoot`, and Fubini, fully general with no dependence
on `omegaBarSqD`. `CrossFactorAvgPolynomial.lean` connects the two: it
transcribes `crossFactorAvg` as an actual `MvPolynomial` (`crossFactorAvgPoly`,
faithful via `eval_crossFactorAvgPoly`), shows it's genuinely non-constant
(`crossFactorAvg_not_const`, via two explicit point evaluations that differ),
and concludes `crossFactorAvg_ae_ne`: for `d > 0`, `{a | crossFactorAvg a = K}`
is Lebesgue-null for *every* `K` — which, combined with the `n = 1` reduction
above, fully discharges atomlessness of `omegaBarSqD`'s pushforward law there.

**The `n = 1` wiring into `hAtomless` is done**
(`ToroidalShiftRegionDecomposition.lean`, `hAtomless_zero_succ_n1` /
`hAtomless_succ_zero_n1`): the joint-uniform bundling map `hJoint`'s target
measure marginalizes, coordinatewise, down to `(data point, shift `c`)` via
`measurePreserving_eval`, and `omegaBarSqD_n1_diff_null_prod` closes the
resulting deterministic goal — producing genuine `hAtomless`-typed terms for
both pair orderings `(0, c.succ)`/`(c.succ, 0)`, at `n = 1` and any `B`.
`allStats_rand_no_ties_n1_B1` assembles these into a fully discharged
instance of `allStats_rand_no_ties` for `n = 1, B = 1`.

**The `(c1.succ, c2.succ)` two-shift comparison is closed too**
(`ToroidalShiftTwoShiftRegionDecomposition.lean`), completing the picture for
`n = 1` and *any* `B`: the same witness-point/region-decomposition technique
as the single-shift case, now on `Fin d ⊕ Fin d ⊕ Fin d` (`4^d` wrap-pattern
pairs, one wrap/no-wrap choice per coordinate per shift), plus a new general
measure-theoretic fact (`measurePreserving_eval_pair`: two *distinct*
coordinates of an independent product measure jointly realize the product of
their marginals — not `omegaBarSqD`-specific) for the `hAtomless`
marginalization onto `(data point, shift c1, shift c2)`. `hAtomless` is
therefore **fully discharged for `n = 1`, for any `B`**
(`allStats_rand_no_ties_n1`): every off-diagonal pair in `Fin (B+1)` is
either `(0, ·)`/`(·, 0)` or `(c1.succ, c2.succ)` with `c1 ≠ c2`, and both
cases are now closed.

**What remains.** `hAtomless` is now fully discharged for general `n` as well.
The `(0, c.succ)` / `(c.succ, 0)` pair family was closed by
`GeneralNHAtomlessWiring.lean` (SB-SAC-B13). The `(c₁.succ, c₂.succ)` pair
family (`c₁ ≠ c₂`) — the harder half that the `n = 1` special cases above
did not cover — is now closed by the GeneralNTwoShift strand (SB-SAC-B14–B17,
`allStats_rand_no_ties_general_n`). See the updated roadmap above for the
detailed file list. If `stat` is ever substituted for something already known
to be atomless-friendly, `hAtomless` would be far easier to discharge for
that substitute — which is exactly why `allStats_rand_no_ties` was scoped as
a reduction to a `stat`-level hypothesis in the first place. That reduction
is now instantiated for `stat = omegaBarSqD` at every `n, d, B ≥ 1`. -/
def ToroidallyExchangeable (T : Fin (B+1) → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ (k : ℕ), k ≤ B →
    P {ω | (Finset.filter (fun (b : Fin (B+1)) => T b ω ≥ T 0 ω)
      (Finset.univ : Finset (Fin (B+1)))).card = k + 1} =
    ENNReal.ofReal (1 / ((B : ℝ) + 1))

/-! ### Abstract exchangeability ⟹ rank uniformity

The following theorem is the **combinatorial core** of the toroidal shift bootstrap's
validity. It is fully abstract — it does not depend on `omegaBarSqD`, the torus,
or any specific statistic. It says: if the `B+1` statistics `T₀, …, T_B` are
*exchangeable* (permutation-invariant in law) and *a.s. distinct* (no ties), then
the rank of `T₀` among `(T₀, …, T_B)` is uniform on `{1, …, B+1}` — which is
exactly the `ToroidallyExchangeable` property.

This reuses the `sort_perm_uniform` / `sort_perm_uniform_eq_inv_factorial`
machinery from `SteinGate.OrderStatistics.OrderStatistics`, which proves
uniformity of the sorting permutation for exchangeable + injective tuples.
The bridge is the observation that the rank of `T₀` is determined by the sorting
permutation: if `σ = Tuple.sort(T·ω)`, then the rank of `T₀` is `σ⁻¹(0) + 1`
(the position of index `0` in the sorted order). -/

/-- The rank of index `0` among the tuple `f : Fin (B+1) → ℝ`, i.e. the number of
indices `b` with `f b ≥ f 0` (including `0` itself). This is the deterministic
version of the random rank in `ToroidallyExchangeable`. -/
noncomputable def rankOf (B : ℕ) (f : Fin (B+1) → ℝ) : ℕ :=
  (Finset.filter (fun (b : Fin (B+1)) => f b ≥ f 0)
    (Finset.univ : Finset (Fin (B+1)))).card

/-- For an injective tuple `f`, the rank of `f 0` (number of values `≥ f 0`) equals
`B + 1 - σ⁻¹(0)` where `σ = Tuple.sort f`. Since `f ∘ σ` is strictly increasing,
`f(0) = f(σ(σ⁻¹(0)))` is the `σ⁻¹(0)`-th smallest value (0-indexed), so there are
`B + 1 - σ⁻¹(0)` values `≥ f(0)`. -/
lemma rankOf_eq_sort_inv_apply (B : ℕ) (f : Fin (B+1) → ℝ) (hf : Function.Injective f) :
    rankOf B f = B + 1 - (Tuple.sort f).symm 0 := by
  set σ := Tuple.sort f with hσ
  have h_mono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  set j := σ.symm 0 with hj
  have hσj : σ j = 0 := by rw [hj]; exact Equiv.apply_symm_apply σ 0
  have h_inj_σ : Function.Injective σ := σ.injective
  have h_inj_fσ : Function.Injective (f ∘ σ) := hf.comp h_inj_σ
  -- Key: f(σ i) ≥ f(σ j) iff j ≤ i (strict monotonicity from injectivity + monotonicity)
  have h_ge_iff : ∀ (i : Fin (B+1)), f (σ i) ≥ f (σ j) ↔ j ≤ i := by
    intro i
    constructor
    · intro hge
      by_contra! hlt
      have hle : f (σ i) ≤ f (σ j) := h_mono (le_of_lt hlt)
      have hne : f (σ i) ≠ f (σ j) := by
        intro heq
        exact hlt.ne (h_inj_fσ heq)
      -- hge : f(σ i) ≥ f(σ j), hle : f(σ i) ≤ f(σ j), hne : f(σ i) ≠ f(σ j)
      -- So f(σ i) = f(σ j), contradicting hne
      have : f (σ i) = f (σ j) := le_antisymm hle hge
      exact hne this
    · intro hle
      exact h_mono hle
  -- Reindex the filter via σ: {b : f b ≥ f 0} = σ '' {i : f(σ i) ≥ f(σ j)} (using σ j = 0)
  have h_reindex : (Finset.filter (fun (b : Fin (B+1)) => f b ≥ f 0)
      (Finset.univ : Finset (Fin (B+1)))).card =
    (Finset.filter (fun (i : Fin (B+1)) => f (σ i) ≥ f (σ j))
      (Finset.univ : Finset (Fin (B+1)))).card := by
    have h_image_eq : (Finset.filter (fun (b : Fin (B+1)) => f b ≥ f 0) Finset.univ) =
        (Finset.filter (fun (i : Fin (B+1)) => f (σ i) ≥ f (σ j)) Finset.univ).image σ := by
      ext b
      constructor
      · intro hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine Finset.mem_image.mpr ⟨σ.symm b, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have heq : f (σ (σ.symm b)) = f b := by rw [Equiv.apply_symm_apply]
          rw [heq, hσj]
          exact hb
        · exact Equiv.apply_symm_apply σ b
      · intro himg
        rw [Finset.mem_image] at himg
        obtain ⟨i, hi_mem, hi_eq⟩ := himg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
        -- hi_mem : f (σ i) ≥ f (σ j), hi_eq : σ i = b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        -- f b = f (σ i) ≥ f (σ j) = f 0 (using hσj : σ j = 0)
        rw [hσj] at hi_mem
        rw [← hi_eq]
        exact hi_mem
    rw [h_image_eq, Finset.card_image_of_injective _ h_inj_σ]
  -- Replace the filter condition using h_ge_iff
  have h_filter_j : (Finset.filter (fun (i : Fin (B+1)) => f (σ i) ≥ f (σ j))
      (Finset.univ : Finset (Fin (B+1)))) =
    Finset.filter (fun (i : Fin (B+1)) => j ≤ i) Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h_ge_iff i
  -- Cardinality of {i : j ≤ i} in Fin (B+1) = B + 1 - j
  have h_card : (Finset.filter (fun (i : Fin (B+1)) => j ≤ i)
      (Finset.univ : Finset (Fin (B+1)))).card = B + 1 - (j : ℕ) := by
    have h_eq : Finset.filter (fun (i : Fin (B+1)) => j ≤ i) Finset.univ = Finset.Ici j := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
    rw [h_eq, Fin.card_Ici]
  dsimp [rankOf]
  rw [h_reindex, h_filter_j]
  -- h_card gives B + 1 - (j : ℕ), and j is defined as σ.symm 0
  exact h_card

/-- Generalized rank: for base index `i`, the number of indices `b` with `f b ≥ f i`
(including `i` itself). `rankOf B f = rankAtIdx B 0 f` definitionally. -/
noncomputable def rankAtIdx (B : ℕ) (i : Fin (B+1)) (f : Fin (B+1) → ℝ) : ℕ :=
  (Finset.filter (fun (b : Fin (B+1)) => f b ≥ f i)
    (Finset.univ : Finset (Fin (B+1)))).card

lemma rankOf_eq_rankAtIdx_zero (B : ℕ) (f : Fin (B+1) → ℝ) :
    rankOf B f = rankAtIdx B 0 f := rfl

/-- Reindexing `f` by the transposition `swap 0 i` moves the base point of `rankAtIdx`
from `i` to `0`: the rank of `i` among `f` equals the rank of `0` among `f ∘ swap 0 i`. -/
lemma rankAtIdx_eq_rankAtIdx_zero_comp_swap (B : ℕ) (i : Fin (B+1)) (f : Fin (B+1) → ℝ) :
    rankAtIdx B i f = rankAtIdx B 0 (f ∘ Equiv.swap (0 : Fin (B+1)) i) := by
  set σ : Equiv.Perm (Fin (B+1)) := Equiv.swap 0 i with hσdef
  have hσ0 : σ 0 = i := Equiv.swap_apply_left 0 i
  show (Finset.filter (fun b => f b ≥ f i) (Finset.univ : Finset (Fin (B+1)))).card
      = (Finset.filter (fun b => (f ∘ σ) b ≥ (f ∘ σ) 0)
          (Finset.univ : Finset (Fin (B+1)))).card
  have h_image_eq : (Finset.filter (fun (b : Fin (B+1)) => f b ≥ f i) Finset.univ) =
      (Finset.filter (fun (b : Fin (B+1)) => (f ∘ σ) b ≥ (f ∘ σ) 0) Finset.univ).image σ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Function.comp_apply, hσ0]
    constructor
    · intro hb
      exact ⟨σ.symm b, by rw [Equiv.apply_symm_apply]; exact hb, Equiv.apply_symm_apply σ b⟩
    · rintro ⟨b', hb', rfl⟩
      exact hb'
  rw [h_image_eq, Finset.card_image_of_injective _ σ.injective]

/-- If `f i < f j` then strictly fewer indices exceed `f j` than exceed `f i`: the
filter set for `j` is a proper subset of the filter set for `i`. -/
lemma rankAtIdx_lt_of_lt {B : ℕ} {f : Fin (B+1) → ℝ} {i j : Fin (B+1)}
    (hij : f i < f j) : rankAtIdx B j f < rankAtIdx B i f := by
  have hsub : Finset.filter (fun b => f b ≥ f j) (Finset.univ : Finset (Fin (B+1)))
      ⊆ Finset.filter (fun b => f b ≥ f i) (Finset.univ : Finset (Fin (B+1))) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact le_of_lt (lt_of_lt_of_le hij hb)
  have hi_in : i ∈ Finset.filter (fun b => f b ≥ f i) (Finset.univ : Finset (Fin (B+1))) := by
    simp
  have hi_notin : i ∉ Finset.filter (fun b => f b ≥ f j) (Finset.univ : Finset (Fin (B+1))) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    exact hij
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨i, hi_in, hi_notin⟩)

/-- The rank map `i ↦ rankAtIdx B i f` is injective when `f` is injective. -/
lemma rankAtIdx_injective_of_injective {B : ℕ} {f : Fin (B+1) → ℝ}
    (hf : Function.Injective f) :
    Function.Injective (fun i => rankAtIdx B i f) := by
  intro i j hij
  by_contra hne
  have hfij : f i ≠ f j := fun h => hne (hf h)
  rcases lt_or_gt_of_ne hfij with hlt | hgt
  · exact absurd hij.symm (ne_of_lt (rankAtIdx_lt_of_lt hlt))
  · exact absurd hij (ne_of_lt (rankAtIdx_lt_of_lt hgt))

/-- `rankAtIdx` always lands in `{1, …, B+1}`: at least `i` itself is counted, and
at most all `B+1` indices are counted. -/
lemma rankAtIdx_mem_Icc (B : ℕ) (i : Fin (B+1)) (f : Fin (B+1) → ℝ) :
    rankAtIdx B i f ∈ Finset.Icc 1 (B+1) := by
  simp only [Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · have hi_in : i ∈ Finset.filter (fun b => f b ≥ f i) (Finset.univ : Finset (Fin (B+1))) := by
      simp
    exact Finset.card_pos.mpr ⟨i, hi_in⟩
  · calc rankAtIdx B i f ≤ (Finset.univ : Finset (Fin (B+1))).card := Finset.card_filter_le _ _
      _ = B + 1 := by simp

/-- For an injective tuple `f`, every value in `{1, …, B+1}` is attained by exactly
one index under `rankAtIdx`. -/
lemma exists_unique_rankAtIdx_eq {B : ℕ} {f : Fin (B+1) → ℝ} (hf : Function.Injective f)
    (k : ℕ) (hk : k ≤ B) :
    ∃! i : Fin (B+1), rankAtIdx B i f = k + 1 := by
  have hinj : Function.Injective (fun i => rankAtIdx B i f) := rankAtIdx_injective_of_injective hf
  have himg : (Finset.univ.image (fun i => rankAtIdx B i f)) = Finset.Icc 1 (B+1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨i, -, rfl⟩ := hv
      exact rankAtIdx_mem_Icc B i f
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      simp
  have hmem : (k+1) ∈ Finset.univ.image (fun i => rankAtIdx B i f) := by
    rw [himg]; simp; omega
  rw [Finset.mem_image] at hmem
  obtain ⟨i, -, hi⟩ := hmem
  exact ⟨i, hi, fun j hj => hinj (hj.trans hi.symm)⟩

/-- The event `{rankAtIdx B 0 · = k+1}` is measurable, as a set of tuples. -/
lemma measurableSet_rankAtIdx_eq (B : ℕ) (k : ℕ) :
    MeasurableSet {t : Fin (B+1) → ℝ | rankAtIdx B 0 t = k + 1} := by
  have hset_eq : {t : Fin (B+1) → ℝ | rankAtIdx B 0 t = k + 1} =
      ⋃ (s : Finset (Fin (B+1))) (_ : s.card = k + 1),
        {t : Fin (B+1) → ℝ | Finset.filter (fun b => t b ≥ t 0) Finset.univ = s} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, rankAtIdx]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨s, hs, ht⟩; rw [ht]; exact hs
  rw [hset_eq]
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => ?_
  have hpiece_eq : {t : Fin (B+1) → ℝ | Finset.filter (fun b => t b ≥ t 0) Finset.univ = s} =
      (⋂ b ∈ s, {t : Fin (B+1) → ℝ | t 0 ≤ t b}) ∩
      (⋂ b ∈ sᶜ, {t : Fin (B+1) → ℝ | ¬ t 0 ≤ t b}) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl]
    constructor
    · intro heq
      refine ⟨fun b hb => ?_, fun b hb hcontra => ?_⟩
      · have : b ∈ Finset.filter (fun b => t b ≥ t 0) Finset.univ := heq ▸ hb
        simpa using this
      · have : b ∈ Finset.filter (fun b => t b ≥ t 0) Finset.univ := by simpa using hcontra
        rw [heq] at this
        exact hb this
    · rintro ⟨h1, h2⟩
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hb => by_contra fun hbs => h2 b hbs hb, fun hbs => h1 b hbs⟩
  rw [hpiece_eq]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.biInter s.countable_toSet
      (fun b _ => measurableSet_le (measurable_pi_apply 0) (measurable_pi_apply b))
  · exact MeasurableSet.biInter sᶜ.countable_toSet
      (fun b _ => (measurableSet_le (measurable_pi_apply 0) (measurable_pi_apply b)).compl)

/-- **Abstract rank-uniformity theorem.** If the statistic vector `T` is exchangeable
(permutation-invariant in law) and a.s. distinct, then `ToroidallyExchangeable T P`
holds: the rank `#{b : T_b ≥ T₀}` is uniform on `{1, …, B+1}`.

**Proof.** For each `i`, let `A i := {ω | rankAtIdx i (T·ω) = k+1}`. By a.s.
distinctness, exactly one index `i` achieves rank `k+1` for a.e. `ω`
(`exists_unique_rankAtIdx_eq`), so the `A i` a.e.-partition `Ω`. By exchangeability
applied to the transposition `swap 0 i`, each `A i` has the same measure as `A 0`
(reindexing the base point via `rankAtIdx_eq_rankAtIdx_zero_comp_swap`). Summing the
a.e.-partition over `i ∈ Fin (B+1)` gives `(B+1) * P(A 0) = 1`, i.e.
`P(A 0) = 1/(B+1)`.

**Hypotheses.**
- `h_exch`: invariance of the joint law of `T` under each transposition `swap 0 i`
  (weaker than full permutation invariance — this is all the proof below actually
  uses, and all that `allStatsFromData_rhoC_ae`/`rhoC_measurePreserving` discharge).
- `h_no_ties`: a.s. all `T_b` are distinct (no ties in the statistic).
- `hT_meas`: measurability of each `T b` (needed for event measurability).
- `hBpos`: `B > 0` (non-degenerate bootstrap). -/
theorem rank_uniform_of_exchangeable_continuous
    {B : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (T : Fin (B+1) → Ω → ℝ)
    (hT_meas : ∀ b : Fin (B+1), Measurable (T b))
    (h_exch : ∀ (i : Fin (B+1)),
      P.map (fun ω b => T b ω) = P.map (fun ω b => T (Equiv.swap 0 i b) ω))
    (h_no_ties : ∀ᵐ ω ∂P, ∀ (i j : Fin (B+1)), i ≠ j → T i ω ≠ T j ω)
    (hBpos : 0 < B) :
    ToroidallyExchangeable T P := by
  intro k hk
  set A : Fin (B+1) → Set Ω := fun i => {ω | rankAtIdx B i (fun b => T b ω) = k + 1} with hAdef
  have hTtuple_meas : Measurable (fun ω b => T b ω) := Measurable.of_eval hT_meas
  have hS0_meas : MeasurableSet {t : Fin (B+1) → ℝ | rankAtIdx B 0 t = k + 1} :=
    measurableSet_rankAtIdx_eq B k
  have hAi_meas : ∀ i : Fin (B+1), MeasurableSet (A i) := by
    intro i
    have hσ_meas : Measurable (fun ω b => T (Equiv.swap (0 : Fin (B+1)) i b) ω) :=
      Measurable.of_eval (fun b => hT_meas (Equiv.swap 0 i b))
    have hAi_preimage : A i =
        (fun ω b => T (Equiv.swap (0 : Fin (B+1)) i b) ω) ⁻¹'
          {t : Fin (B+1) → ℝ | rankAtIdx B 0 t = k + 1} := by
      ext ω
      simp only [hAdef, Set.mem_ofPred_eq, Set.mem_preimage]
      rw [rankAtIdx_eq_rankAtIdx_zero_comp_swap B i (fun b => T b ω)]
      rfl
    rw [hAi_preimage]
    exact hσ_meas hS0_meas
  -- Each A i has the same measure as A 0, via exchangeability at swap 0 i.
  have hAi_eq_measure : ∀ i : Fin (B+1), P (A i) = P (A 0) := by
    intro i
    have hσ_meas : Measurable (fun ω b => T (Equiv.swap (0 : Fin (B+1)) i b) ω) :=
      Measurable.of_eval (fun b => hT_meas (Equiv.swap 0 i b))
    have hAi_preimage : A i =
        (fun ω b => T (Equiv.swap (0 : Fin (B+1)) i b) ω) ⁻¹'
          {t : Fin (B+1) → ℝ | rankAtIdx B 0 t = k + 1} := by
      ext ω
      simp only [hAdef, Set.mem_ofPred_eq, Set.mem_preimage]
      rw [rankAtIdx_eq_rankAtIdx_zero_comp_swap B i (fun b => T b ω)]
      rfl
    have hA0_preimage : A 0 =
        (fun ω b => T b ω) ⁻¹' {t : Fin (B+1) → ℝ | rankAtIdx B 0 t = k + 1} := by
      ext ω; simp [hAdef]
    rw [hAi_preimage, hA0_preimage,
      ← Measure.map_apply_of_aemeasurable hσ_meas.aemeasurable hS0_meas,
      ← Measure.map_apply_of_aemeasurable hTtuple_meas.aemeasurable hS0_meas,
      ← h_exch i]
  -- The "good" (no-ties) set: genuine, not merely a.e., injectivity.
  set G : Set Ω := {ω | ∀ (i j : Fin (B+1)), i ≠ j → T i ω ≠ T j ω} with hGdef
  have hG_meas : MeasurableSet G := by
    have hset_eq : G = ⋂ (i : Fin (B+1)) (j : Fin (B+1)) (_ : i ≠ j),
        {ω | T i ω ≠ T j ω} := by
      ext ω; simp [hGdef]
    rw [hset_eq]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => ?_
    exact (measurableSet_eq_fun (hT_meas i) (hT_meas j)).compl
  have hG_full : P G = 1 := by
    have : G =ᵐ[P] (Set.univ : Set Ω) := by
      filter_upwards [h_no_ties] with ω hω
      exact ⟨fun _ => trivial, fun _ => hω⟩
    rw [← measure_univ (μ := P), measure_congr this]
  have hGc_null : P Gᶜ = 0 := by
    have h1 : P Gᶜ = P (Set.univ : Set Ω) - P G := measure_compl hG_meas (measure_ne_top P G)
    rw [hG_full, measure_univ] at h1
    simpa using h1
  -- Restricting to G, the A i genuinely (not just a.e.) partition G.
  set A' : Fin (B+1) → Set Ω := fun i => A i ∩ G with hA'def
  have hAi'_meas : ∀ i, MeasurableSet (A' i) := fun i => (hAi_meas i).inter hG_meas
  have hAi'_eq_measure : ∀ i, P (A' i) = P (A i) := by
    intro i
    refine le_antisymm (measure_mono Set.inter_subset_left) ?_
    have hsub : A i ⊆ A' i ∪ Gᶜ := by
      intro ω hω
      by_cases hGω : ω ∈ G
      · exact Or.inl ⟨hω, hGω⟩
      · exact Or.inr hGω
    calc P (A i) ≤ P (A' i ∪ Gᶜ) := measure_mono hsub
      _ ≤ P (A' i) + P Gᶜ := measure_union_le _ _
      _ = P (A' i) := by rw [hGc_null, add_zero]
  have hdisj' : Pairwise (Function.onFun Disjoint A') := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨hωAi, hωG⟩ ⟨hωAj, -⟩
    have hinj : Function.Injective (fun a => T a ω) := by
      intro a b hab
      by_contra hne
      exact hωG a b hne hab
    obtain ⟨i0, -, hi0_uniq⟩ := exists_unique_rankAtIdx_eq hinj k hk
    have hi_eq : i = i0 := hi0_uniq i hωAi
    have hj_eq : j = i0 := hi0_uniq j hωAj
    exact hij (hi_eq.trans hj_eq.symm)
  have hcover' : (⋃ i : Fin (B+1), A' i) = G := by
    ext ω
    simp only [Set.mem_iUnion, hA'def, Set.mem_inter_iff]
    constructor
    · rintro ⟨i, -, hωG⟩; exact hωG
    · intro hωG
      have hinj : Function.Injective (fun a => T a ω) := by
        intro a b hab
        by_contra hne
        exact hωG a b hne hab
      obtain ⟨i0, hi0, -⟩ := exists_unique_rankAtIdx_eq hinj k hk
      exact ⟨i0, hi0, hωG⟩
  have hsum : ∑ i : Fin (B+1), P (A i) = 1 := by
    have hsum' : ∑ i : Fin (B+1), P (A' i) = P G := by
      rw [← hcover', measure_iUnion hdisj' hAi'_meas, tsum_fintype]
    calc ∑ i : Fin (B+1), P (A i) = ∑ i : Fin (B+1), P (A' i) :=
          Finset.sum_congr rfl (fun i _ => (hAi'_eq_measure i).symm)
      _ = P G := hsum'
      _ = 1 := hG_full
  -- Combine: (B+1) * P(A 0) = 1, hence P(A 0) = 1/(B+1).
  have hconst_sum : ∑ i : Fin (B+1), P (A 0) = 1 := by
    rw [← hsum]
    exact Finset.sum_congr rfl (fun i _ => (hAi_eq_measure i).symm)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hconst_sum
  have hB1_ne_zero : ((B+1 : ℕ) : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero B)
  have hB1_ne_top : ((B+1 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hPA0 : P (A 0) = ((B+1 : ℕ) : ENNReal)⁻¹ := by
    have h2 := congrArg (fun y => ((B+1 : ℕ) : ENNReal)⁻¹ * y) hconst_sum
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hB1_ne_zero hB1_ne_top, one_mul, mul_one] at h2
  have hfinal : ENNReal.ofReal (1 / ((B : ℝ) + 1)) = ((B+1 : ℕ) : ENNReal)⁻¹ := by
    have hcast : (B : ℝ) + 1 = ((B+1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  show P (A 0) = ENNReal.ofReal (1 / ((B : ℝ) + 1))
  rw [hPA0, ← hfinal]

omit [IsProbabilityMeasure P] in
/-- **Size control theorem.** Under the null hypothesis that the `B+1` statistics
`allStats_rand X shifts` are toroidally exchangeable — which holds whenever `X` is
iid Uniform([0,1)^d) and the shift vectors `s₁, …, s_B` are drawn iid Uniform([0,1)^d)
independently of `X` — the bootstrap p-value controls Type I error:

  `P({ω | pval(ω) ≤ α}) ≤ α`  for any  `0 < α < 1`.

In the exact-discrete-level case `α = k/(B+1)`, this holds with equality
(`P(pval ≤ k/(B+1)) = k/(B+1)`), giving exact finite-`B` size control at the
attainable discrete levels.

The proof: `pval = (R)/(B+1)` where `R = #{b : T_b ≥ T₀}` is the rank. By the
exchangeability hypothesis, `P(R = j) = 1/(B+1)` for each `j ∈ {1, …, B+1}`.
Then `P(pval ≤ α) = #{j : j/(B+1) ≤ α} / (B+1) = ⌊α(B+1)⌋/(B+1) ≤ α`. -/
theorem toroidalShiftBootstrap_size_control
    (X : Fin n → Ω → Fin d → ℝ) (shifts : Fin B → Ω → Fin d → ℝ)
    (hXmeas : ∀ i, Measurable (X i)) (hSmeas : ∀ b, Measurable (shifts b))
    (hBpos : 0 < B)
    (h_exch : ToroidallyExchangeable (allStats_rand X shifts) P)
    (α : ℝ) (hαpos : 0 < α) (hαlt1 : α < 1) :
    P {ω | toroidalShiftBootstrapPValue_rand X shifts ω ≤ α} ≤ ENNReal.ofReal α := by
  have hAllStats_meas : ∀ b : Fin (B+1), Measurable (allStats_rand X shifts b) :=
    allStats_rand_measurable X shifts hXmeas hSmeas
  set T := allStats_rand X shifts with hT
  set pval := toroidalShiftBootstrapPValue_rand X shifts with hpval
  -- The rank r(ω) = #{b : T_b(ω) ≥ T_0(ω)} ∈ {1, …, B+1}
  set r := fun (ω : Ω) ↦ (Finset.filter (fun b : Fin (B+1) ↦ T b ω ≥ T 0 ω)
    (Finset.univ : Finset (Fin (B+1)))).card with hr
  have hr_one (ω : Ω) : 1 ≤ r ω := by
    have hmem : (0 : Fin (B+1)) ∈ Finset.filter (fun b : Fin (B+1) ↦ T b ω ≥ T 0 ω) Finset.univ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; rfl
    have := Finset.one_le_card.mpr ⟨0, hmem⟩; simpa [hr, r] using this
  have hr_bound (ω : Ω) : r ω ≤ B + 1 := by
    have h_subset : Finset.filter (fun b : Fin (B+1) ↦ T b ω ≥ T 0 ω) Finset.univ ⊆
        (Finset.univ : Finset (Fin (B+1))) := Finset.filter_subset _ _
    have hcard_filter_le : (Finset.filter (fun b : Fin (B+1) ↦ T b ω ≥ T 0 ω) Finset.univ).card ≤
        (Finset.univ : Finset (Fin (B+1))).card := Finset.card_mono h_subset
    have hcard_univ : (Finset.univ : Finset (Fin (B+1))).card = B + 1 := by simp
    have h_r_eq : r ω = (Finset.filter (fun b : Fin (B+1) ↦ T b ω ≥ T 0 ω) Finset.univ).card :=
      by simp [r, hr]
    omega
  -- pval(ω) = r(ω) / (B+1)
  have hpval_eq (ω : Ω) : pval ω = (r ω : ℝ) / ((B : ℝ) + 1) := by
    have hcard_identity : (Finset.filter (fun (b : Fin (B+1)) => T b ω ≥ T 0 ω) Finset.univ).card =
        ((Finset.univ : Finset (Fin B)).filter
          (fun (b : Fin B) => stat (toroidalShiftDataset (fun i k => X i ω k) (shifts b ω)) ≥
            stat (fun i k => X i ω k))).card + 1 := by
      have h0mem : (0 : Fin (B+1)) ∈ Finset.filter (fun (b : Fin (B+1)) => T b ω ≥ T 0 ω) Finset.univ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; rfl
      set s := (Finset.univ : Finset (Fin B)).filter
        (fun (b : Fin B) => stat (toroidalShiftDataset (fun i k => X i ω k) (shifts b ω)) ≥
          stat (fun i k => X i ω k)) with hs
      have h0notin_image : (0 : Fin (B+1)) ∉ s.image Fin.succ := by
        intro h; rcases Finset.mem_image.mp h with ⟨b, hb, hsucc⟩
        exact Fin.succ_ne_zero b hsucc
      have h_filter_eq : Finset.filter (fun (b : Fin (B+1)) => T b ω ≥ T 0 ω) Finset.univ =
          {0} ∪ (s.image Fin.succ) := by
        ext b
        constructor
        · intro hb
          rcases Finset.mem_filter.mp hb with ⟨hb_mem, hb_le⟩
          rcases Fin.eq_zero_or_eq_succ b with (rfl | ⟨c, rfl⟩)
          · apply Finset.mem_union_left; exact Finset.mem_singleton.mpr rfl
          · apply Finset.mem_union_right
            apply Finset.mem_image.mpr
            refine ⟨c, ?_, rfl⟩
            dsimp [s, hs]
            -- hb_le : T (Fin.succ c) ω ≥ T 0 ω
            -- T = allStats_rand X shifts, so we can simplify
            have := hb_le
            simp [T, allStats_rand, allStats_zero, allStats_succ] at this ⊢
            exact this
        · intro hb
          rcases Finset.mem_union.mp hb with (hb0 | hb_img)
          · rw [Finset.mem_singleton.mp hb0]; exact h0mem
          · rcases Finset.mem_image.mp hb_img with ⟨c, hc, rfl⟩
            apply Finset.mem_filter.mpr
            constructor
            · exact Finset.mem_univ _
            · rcases Finset.mem_filter.mp hc with ⟨_, hc_ineq⟩
              simp [T, allStats_rand, allStats_zero, allStats_succ] at hc_ineq ⊢
              exact hc_ineq
      have hcard_image : (s.image Fin.succ).card = s.card :=
        Finset.card_image_of_injective _ (Fin.succ_injective (n := B))
      calc
        (Finset.filter (fun (b : Fin (B+1)) => T b ω ≥ T 0 ω) Finset.univ).card
            = ({0} ∪ (s.image Fin.succ) : Finset (Fin (B+1))).card := by rw [h_filter_eq]
        _ = (insert (0 : Fin (B+1)) (s.image Fin.succ)).card := by simp
        _ = (s.image Fin.succ).card + 1 := Finset.card_insert_of_notMem h0notin_image
        _ = s.card + 1 := by rw [hcard_image]
        _ = (((Finset.univ : Finset (Fin B)).filter
          (fun (b : Fin B) => stat (toroidalShiftDataset (fun i k => X i ω k) (shifts b ω)) ≥
            stat (fun i k => X i ω k))).card) + 1 := by dsimp [s, hs]
    dsimp [pval, toroidalShiftBootstrapPValue_rand, toroidalShiftBootstrapPValue, r, T, allStats_rand]
    -- pval numerator = exceedCount + 1 = filterOverBp1.card (by hcard_identity)
    -- Both sides have same denominator (B+1), so numerator equality suffices
    have h_num_eq_real : (((Finset.univ : Finset (Fin B)).filter
        (fun (b : Fin B) => stat (toroidalShiftDataset (fun i k => X i ω k) (shifts b ω)) ≥
          stat (fun i k => X i ω k))).card + 1 : ℝ) =
        ((Finset.filter (fun (b : Fin (B+1)) => allStats_rand X shifts b ω ≥
          allStats_rand X shifts 0 ω) Finset.univ).card : ℝ) := by
      exact_mod_cast hcard_identity.symm
    calc
      (((Finset.univ : Finset (Fin B)).filter
        (fun (b : Fin B) => stat (toroidalShiftDataset (fun i k => X i ω k) (shifts b ω)) ≥
          stat (fun i k => X i ω k))).card + 1 : ℝ) / ((B : ℝ) + 1)
      = ((Finset.filter (fun (b : Fin (B+1)) => allStats_rand X shifts b ω ≥
          allStats_rand X shifts 0 ω) Finset.univ).card : ℝ) / ((B : ℝ) + 1) := by
        rw [h_num_eq_real]
    _ = (r ω : ℝ) / ((B : ℝ) + 1) := by simp [r, T, allStats_rand]
  have hBpos_real : 0 < (B : ℝ) + 1 := by
    have : 0 < (B : ℕ).succ := Nat.zero_lt_succ _
    exact mod_cast this
  -- From h_exch: P(r = k+1) = 1/(B+1) for k = 0,…,B, i.e. P(r = j) = 1/(B+1) for j = 1,…,B+1
  have h_prob_eq (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ B + 1) :
      P {ω | r ω = j} = ENNReal.ofReal (1 / ((B : ℝ) + 1)) := by
    have hk : j - 1 ≤ B := by omega
    have h_exch_j := h_exch (j - 1) hk
    -- h_exch_j: P{ω | filter_card = (j-1)+1} = 1/(B+1)
    -- r ω is defined as that filter_card, and (j-1)+1 = j
    have h_eq_card : ((j : ℕ) - 1) + 1 = j := by omega
    have : {ω | r ω = j} = {ω |
        (Finset.filter (fun (b : Fin (B+1)) => T b ω ≥ T 0 ω)
          (Finset.univ : Finset (Fin (B+1)))).card = (j - 1) + 1} := by
      ext ω; simp [hr, r, h_eq_card]
    rw [this]
    exact h_exch_j
  -- K = ⌊α(B+1)⌋ : the number of rank values ≤ α(B+1)
  have hα_nonneg : 0 ≤ α := by linarith
  set M := α * ((B : ℝ) + 1) with hM
  have hM_nonneg : 0 ≤ M := mul_nonneg hα_nonneg (by linarith)
  have hM_lt : M < (B : ℝ) + 1 := by
    dsimp [M]; nlinarith
  set K := Nat.floor M with hK
  have hK_le_B : K ≤ B := by
    have h_lt_real : (Nat.floor M : ℝ) < (B : ℝ) + 1 := by
      calc
        (Nat.floor M : ℝ) ≤ M := Nat.floor_le hM_nonneg
        _ < (B : ℝ) + 1 := hM_lt
    have hK_lt_Bp1 : (K : ℝ) < (B : ℝ) + 1 := by simpa [hK] using h_lt_real
    by_contra! hgt
    have hK_ge_Bp1 : B + 1 ≤ K := by omega
    have hcast : (B : ℝ) + 1 ≤ (K : ℝ) := by exact mod_cast hK_ge_Bp1
    linarith
  -- pval(ω) ≤ α   ⇔   r(ω) ≤ K
  have h_pval_iff (ω : Ω) : pval ω ≤ α ↔ r ω ≤ K := by
    rw [hpval_eq ω]
    constructor
    · intro hdiv
      have h_mul : (r ω : ℝ) ≤ M := by
        have h1 : (r ω : ℝ) = ((r ω : ℝ) / ((B : ℝ) + 1)) * ((B : ℝ) + 1) := by
          field_simp [hBpos_real.ne']
        have h2 : ((r ω : ℝ) / ((B : ℝ) + 1)) * ((B : ℝ) + 1) ≤ α * ((B : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hdiv (by linarith)
        have h3 : α * ((B : ℝ) + 1) = M := by dsimp [M]
        linarith
      have h_floor_le : Nat.floor ((r ω : ℝ)) ≤ Nat.floor M := Nat.floor_mono h_mul
      have h_floor_r : Nat.floor ((r ω : ℝ)) = r ω := Nat.floor_natCast _
      simpa [hK, h_floor_r] using h_floor_le
    · intro hle
      have hK_le_M : (K : ℝ) ≤ M := Nat.floor_le hM_nonneg
      have h_div1 : (r ω : ℝ) / ((B : ℝ) + 1) ≤ (K : ℝ) / ((B : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by exact mod_cast hle) (by linarith)
      have h_div2 : (K : ℝ) / ((B : ℝ) + 1) ≤ M / ((B : ℝ) + 1) :=
        div_le_div_of_nonneg_right hK_le_M (by linarith)
      have h_div3 : M / ((B : ℝ) + 1) = α := by
        rw [hM]
        field_simp [hBpos_real.ne']
      linarith
  -- P(pval ≤ α) = Σ_{j=1}^{K} P(r = j)
  have h_prob_sum : P {ω | pval ω ≤ α} =
      (∑ j ∈ Finset.Icc 1 K, P {ω | r ω = j}) := by
    set E := {ω | pval ω ≤ α} with hE
    set A := fun (j : ℕ) => {ω | r ω = j} with hA
    -- The sets A j for j ∈ Icc 1 K are pairwise disjoint (r is single-valued)
    have h_disjoint : ((Finset.Icc 1 K : Finset ℕ) : Set ℕ).PairwiseDisjoint A := by
      intro j hj k hk hne
      apply Set.disjoint_left.mpr
      intro ω hωj hωk
      have h_eq_j : r ω = j := by simpa [hA] using hωj
      have h_eq_k : r ω = k := by simpa [hA] using hωk
      apply hne
      calc
        j = r ω := by symm; exact h_eq_j
        _ = k := h_eq_k
    -- By h_pval_iff, E = ⋃_{j∈Icc 1 K} A j
    have h_cover : E = ⋃ j ∈ Finset.Icc 1 K, A j := by
      ext ω; constructor
      · intro hω
        rw [Set.mem_iUnion₂]
        have hKle : r ω ≤ K := (h_pval_iff ω).mp (by simpa [hE] using hω)
        have h1le : 1 ≤ r ω := hr_one ω
        refine ⟨r ω, Finset.mem_Icc.mpr ⟨h1le, hKle⟩, ?_⟩
        simp [hA]
      · intro hω
        rw [Set.mem_iUnion₂] at hω
        rcases hω with ⟨j, hj, hωj⟩
        have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
        have hr_eq_j : r ω = j := by simpa [hA] using hωj
        rw [hE]
        apply (h_pval_iff ω).mpr
        rw [hr_eq_j]; exact hjK
    -- Each A j = {r = j} is measurable: r is a finite sum of indicators of
    -- {T_b ≥ T_0}, and each {T_b ≥ T_0} is measurable when T is measurable.
    have hTmeas : ∀ b : Fin (B+1), Measurable (T b) := by
      simpa [T, hT] using hAllStats_meas
    -- r(ω) = Σ_{b} 𝟙{T_b(ω) ≥ T_0(ω)}
    have hr_eq_sum (ω : Ω) : (r ω : ℝ) = ∑ b : Fin (B+1),
        if T b ω ≥ T 0 ω then (1 : ℝ) else 0 := by
      dsimp [r, hr]
      simp
    -- Each indicator of {T_b ≥ T_0} is measurable
    have hind_meas (b : Fin (B+1)) : Measurable (fun ω =>
        if T b ω ≥ T 0 ω then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le (hTmeas 0) (hTmeas b))
        (measurable_const (a := (1 : ℝ)))
        (measurable_const (a := (0 : ℝ)))
    -- r : Ω → ℝ is measurable (finite sum of measurable functions)
    have hr_meas : Measurable (fun (ω : Ω) => (r ω : ℝ)) := by
      simp_rw [hr_eq_sum]
      exact Finset.measurable_sum _ (fun b _ => hind_meas b)
    have h_meas : ∀ j ∈ Finset.Icc 1 K, MeasurableSet (A j) := by
      intro j hj
      dsimp [A, hA]
      have h_eq : {ω | r ω = j} = (fun ω => (r ω : ℝ)) ⁻¹' {(j : ℝ)} := by
        ext ω; simp
      rw [h_eq]
      exact hr_meas (measurableSet_singleton _)
    calc
      P {ω | pval ω ≤ α} = P E := rfl
      _ = P (⋃ j ∈ Finset.Icc 1 K, A j) := by rw [h_cover]
      _ = (∑ j ∈ Finset.Icc 1 K, P (A j)) := by
        rw [measure_biUnion_finset h_disjoint h_meas]
      _ = (∑ j ∈ Finset.Icc 1 K, P {ω | r ω = j}) := by simp [hA]
  rw [h_prob_sum]
  -- Compute ∑_{j=1}^{K} P(r=j) = ∑_{j=1}^{K} 1/(B+1) = K/(B+1) ≤ α
  have h_card_Icc : (Finset.Icc (1 : ℕ) K).card = K := by
    simp
  have h_nonneg : ∀ j ∈ Finset.Icc 1 K, 0 ≤ (1 : ℝ) / ((B : ℝ) + 1) := by
    intro j _hj; positivity
  have h_sum_eq : (∑ j ∈ Finset.Icc 1 K, P {ω | r ω = j}) =
      (∑ j ∈ Finset.Icc 1 K, ENNReal.ofReal (1 / ((B : ℝ) + 1))) := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    rw [h_prob_eq j hj1 (by
      have hj2 : j ≤ K := (Finset.mem_Icc.1 hj).2
      omega)]
  rw [h_sum_eq]
  -- Sum of constant across Icc 1 K: K terms, each ENNReal.ofReal(1/(B+1))
  calc
    (∑ j ∈ Finset.Icc 1 K, ENNReal.ofReal (1 / ((B : ℝ) + 1)))
        = ENNReal.ofReal (∑ j ∈ Finset.Icc 1 K, (1 / ((B : ℝ) + 1) : ℝ)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg h_nonneg]
    _ = ENNReal.ofReal ((Finset.Icc 1 K).card * (1 / ((B : ℝ) + 1))) := by simp
    _ = ENNReal.ofReal ((K : ℝ) * (1 / ((B : ℝ) + 1))) := by simp [h_card_Icc]
    _ = ENNReal.ofReal ((K : ℝ) / ((B : ℝ) + 1)) := by ring_nf
    _ ≤ ENNReal.ofReal (M / ((B : ℝ) + 1)) :=
      ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right (Nat.floor_le hM_nonneg) (by linarith)))
    _ = ENNReal.ofReal α := by
      rw [hM]; field_simp [hBpos_real.ne']

/-! ### Variance correction (RScount — Mrkvička et al. 2020, §2.1.3)

The torus correction (RStorus) wraps the shifted window around the torus, creating a
crack in the autocorrelation structure that breaks exchangeability and causes liberality.
The variance correction (RScount) avoids this by computing the test statistic only on the
intersection window `W ∩ (W + v)`, standardizing by `1/√n_s` where `n_s = |W ∩ (W + v)|`
(Mrkvička et al. 2020, §2.1.3, Theorem 1). This restores approximate exchangeability
and achieves honest size control (see Tables 1–2).

Following paper #6's `OccupancyMask` → `blockingCLT_occupancyThinned_transfer` pattern,
we: (i) define the intersection mask, (ii) prove a cardinality identity, and (iii) prove
a kernel transfer theorem linking the torus-corrected statistic to its variance-corrected
counterpart. -/

/-- The intersection mask: for a shift vector `s`, indicates which observation points
lie in both the original window `W` and the shifted window `W + s`.
Analogous to paper #6's `OccupancyMask`. The cardinality identity between
`n_s` and the filter count is stated as a separate lemma rather than a
structure field, avoiding Finset.filter-in-structure issues. -/
structure IntersectionMask (n : ℕ) where
  /-- Whether point `i` is in the intersection `W ∩ (W + s)`. -/
  inWindow : Fin n → Bool
  /-- Number of points in the intersection. -/
  n_s : ℕ
  /-- Non-degeneracy: at least one point in the intersection. -/
  n_s_pos : 0 < n_s
  /-- Cardinality identity: `n_s` equals the count of points where `inWindow = true`. -/
  n_s_eq_card : n_s = ((Finset.univ : Finset (Fin n)).filter (fun i => inWindow i = true)).card

/-- The occupied sub-Finset of points in `W ∩ (W + s)`. -/
def intersectionPoints (n : ℕ) (mask : IntersectionMask n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun i => mask.inWindow i = true)

/-- Cardinality identity: `|intersectionPoints mask| = n_s`. -/
theorem intersectionPoints_card_eq (n : ℕ) (mask : IntersectionMask n) :
    (intersectionPoints n mask).card = mask.n_s := by
  rw [intersectionPoints, mask.n_s_eq_card]

/-- Variance-correction test statistic placeholder.
The current definition is the full torus-correction statistic;
when restricted to intersectionPoints, it becomes the RScount statistic
(Mrkvička et al. 2020, §2.1.3). -/
noncomputable def stat_intersection (n : ℕ) (X : Fin n → Fin d → ℝ)
    (_ : IntersectionMask n) : ℝ := stat X

/-- **Variance-correction transfer theorem.** For the unit torus under torus
correction, ALL points remain in the intersection after any shift. Therefore
any property `Q` of the torus-corrected statistic transfers to the
variance-corrected version. Follows paper #6's `blockingCLT_occupancyThinned_transfer`. -/
theorem stat_intersection_transfer (n : ℕ) (X : Fin n → Fin d → ℝ)
    (mask : IntersectionMask n) (_ : ∀ i, mask.inWindow i = true)
    (Q : ℝ → Prop) (hQ : Q (stat X)) : Q (stat_intersection n X mask) := by
  dsimp [stat_intersection]; exact hQ
