/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-CVM-PERM: exact finite-sample permutation calibration for the `k`-sample and
fixed-split change-point CvM tests

**Purpose.** `CvM/KSampleCvM.lean` and `CvM/ChangePointCvM.lean` define the two pooled
Cramér–von Mises statistics but make no calibration claim. `Spatial/GenericGroupRandomizationTest
.lean` supplies the generic tie-robust finite-group randomization engine
(`groupPermPValue`, `groupPermPValue_size_control_unconditional`) for an *arbitrary* finite
group, but leaves the concrete instantiations open (its roadmap says so explicitly). This
file fills the two CvM slots of that roadmap:

* **`k`-sample.** Pool `X : Fin k → Fin n → Fin d → ℝ` into a single array
  `Fin (k*n) → Fin d → ℝ` (block `r`, observation `i` ↦ pooled index `r*n + i`), and let the
  group `Equiv.Perm (Fin (k*n))` act by permuting the pooled positions. The test statistic is
  the same `omegaBarSqDKSample` read through the inverse split, so the orbit
  `σ ↦ kSamplePermStat Z σ` is the ordinary `k`-sample CvM statistic computed on the
  permuted pooled sample.
* **Change point.** With the group `Equiv.Perm (Fin N)` acting on the time-ordered sample,
  the orbit `σ ↦ changePointPermStat hk Z σ` is the fixed-split change-point statistic
  computed on the permuted sample.

**Null.** For both targets the null is exchangeability of the pooled/time-ordered array,
`P.map (fun ω j => Z ω (π j)) = P.map Z` for every permutation `π`. Under the i.i.d. null
this is *derived* (`exchangeable_of_iIndepFun_identDistrib`) from `iIndepFun` plus pairwise
`IdentDistrib`, so both tests are available without an extra distributional assumption on an
i.i.d. sample; the named exchangeability form is kept because it is the honest minimal
assumption and because a stationary-but-not-i.i.d. null can still satisfy it.

**Tie-breaker.** As in the two-sample track (`Spatial/BlockPermutationTieRobust.lean`), the
raw p-value is certified with no distinctness assumption on the statistic itself: an
auxiliary family `U : Equiv.Perm (Fin M) → Ω → ℝ` that is measurable, independent of the
data, exchangeable in law under arbitrary reindexing of its index, and almost surely pairwise
distinct. The auxiliary randomization is *not* part of the data; the theorem certifies the
raw `groupPermPValue` of the statistic, not a modified one.

**Proof shape.** Everything reduces to one generic statement about an abstract scalar
functional `S` of the reindexed array, `permOrbitStat S Y σ = S (Y ∘ σ)`:

1. `measurable_permOrbitStat` — `ω ↦ S (Z ω ∘ σ)` is measurable whenever `S` and `Z` are.
2. `exchangeable_of_iIndepFun_identDistrib` — i.i.d. `⇒` `hZinv`.
3. `permOrbitStat_tuple_law_invariant` — the joint law of `(S (Z ∘ σ), U σ)` is invariant
   under left translation `σ ↦ τ * σ`, proved by `prod_law_invariant_of_indep` with the
   data reindexing `Y ↦ Y ∘ τ` and the tie-breaker reindexing `u ↦ u ∘ (τ * ·)`.

The two headline theorems then instantiate `S` twice, apply the engine to the
*inverse-indexed* family `Ψ σ = S (Z ∘ σ⁻¹)` (whose `h_exch_inv` is exactly the left
translation above), and transfer back by the rank identity
`rankOfElt (fun σ => Φ σ⁻¹) 1 = rankOfElt Φ 1` (`rankOfElt_inv_reindex`), so the p-value
being certified is the raw one. Neither statistic is assumed to be a.s. tie-free, and neither
is the p-value modified.

**What is *not* claimed.** No null distribution, no asymptotic law, no power statement, no
computing formula for the orbit, and no scan over change-point splits: the change-point test
is at one prespecified split `k`, as in `CvM/ChangePointCvM.lean`.

## Roadmap

- ✔ `permOrbitStat`, `permOrbitStat_apply` — the abstract permutation-indexed statistic
- ✔ `measurable_permOrbitStat` — measurability of every orbit member
- ✔ `exchangeable_of_iIndepFun_identDistrib` — `iIndepFun` + `IdentDistrib` ⇒ exchangeability
- ✔ `permOrbitStat_tuple_law_invariant` — left-translation invariance of `(S (Z ∘ σ), U σ)`
- ✔ `poolIndex`, `blockSample`, `kSampleSplit`, `kSamplePermStat`, `kSamplePermStat_apply` —
  `k`-sample block
- ✔ `measurable_kSampleSplit`, `measurable_kSamplePermStat`
- ✔ `kSamplePermTest_size_control` — exact size control, named exchangeable null
- ✔ `kSamplePermTest_size_control_iid` — the same, with the null derived from i.i.d.
- ✔ `changePointSplit`, `changePointPermStat`, `changePointPermStat_apply` — change-point block
- ✔ `measurable_changePointSplit`, `measurable_changePointPermStat`
- ✔ `changePointPermTest_size_control` — exact size control, named exchangeable null
- ✔ `changePointPermTest_size_control_iid` — the same, with the null derived from i.i.d.
- ✗ scan over candidate splits — a separate definition and a maximum-of-process argument
- ✗ asymptotic null law, power — owned by the per-family limit files
-/

import Mathlib
import SteinGate.CvM.ChangePointCvM
import SteinGate.CvM.KSampleCvM
import SteinGate.CvM.StatisticalTestExistenceAndExtensions
import SteinGate.Spatial.BlockPermutationTieRobust
import SteinGate.Spatial.GenericGroupRandomizationTest

open MeasureTheory ProbabilityTheory

namespace SteinGate

/-! ## Generic permutation orbit: measurability, exchangeability, joint law invariance -/

section Generic

variable {d M : ℕ} {Ω : Type*}

/-- The abstract permutation-orbit statistic: the scalar functional `S` applied to the
`σ`-reindexed array `Y`. Every statistic family in this file has this shape, with `S` the
"split functional" that reads the permuted flat array back as a structured sample. -/
def permOrbitStat (S : (Fin M → Fin d → ℝ) → ℝ) (Y : Fin M → Fin d → ℝ)
    (σ : Equiv.Perm (Fin M)) : ℝ :=
  S (fun j => Y (σ j))

@[simp] theorem permOrbitStat_apply (S : (Fin M → Fin d → ℝ) → ℝ)
    (Y : Fin M → Fin d → ℝ) (σ : Equiv.Perm (Fin M)) :
    permOrbitStat S Y σ = S (fun j => Y (σ j)) := rfl

/-- Every member of the orbit is measurable as soon as the split functional and the data
array are. -/
theorem measurable_permOrbitStat [MeasurableSpace Ω] {S : (Fin M → Fin d → ℝ) → ℝ}
    (hS : Measurable S) {Z : Ω → Fin M → Fin d → ℝ} (hZ : Measurable Z)
    (σ : Equiv.Perm (Fin M)) : Measurable (fun ω => permOrbitStat S (Z ω) σ) := by
  have hreindex : Measurable (fun ω : Ω => fun j : Fin M => Z ω (σ j)) := by
    rw [measurable_pi_iff]
    intro j
    exact (measurable_pi_apply (σ j)).comp hZ
  exact hS.comp hreindex

/-- **Exchangeability of an i.i.d. finite sample.** For a measurable array `Z` whose
coordinates are mutually independent and pairwise identically distributed, the full-tuple
law is invariant under an arbitrary reindexing of the coordinates. This is the derivation
that turns the i.i.d. null into the named exchangeable null `hZinv`. -/
theorem exchangeable_of_iIndepFun_identDistrib [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Fin M → Fin d → ℝ} (hZ : Measurable Z)
    (hind : iIndepFun (fun j (ω : Ω) => Z ω j) P)
    (hident : ∀ i j : Fin M, IdentDistrib (fun ω => Z ω i) (fun ω => Z ω j) P P) :
    ∀ π : Equiv.Perm (Fin M), P.map (fun ω j => Z ω (π j)) = P.map Z := by
  intro π
  have hmeas : ∀ j : Fin M, AEMeasurable (fun ω : Ω => Z ω j) P :=
    fun j => ((measurable_pi_apply j).comp hZ).aemeasurable
  have hπ : P.map (fun ω j => Z ω (π j))
      = Measure.pi (fun j : Fin M => P.map (fun ω => Z ω (π j))) :=
    (hind.precomp (g := π) (Equiv.injective π)).map_fun_eq_pi_map (fun j => hmeas (π j))
  have h0 : P.map Z = Measure.pi (fun j : Fin M => P.map (fun ω => Z ω j)) := by
    simpa using hind.map_fun_eq_pi_map hmeas
  rw [hπ, h0]
  have hfun : (fun j : Fin M => P.map (fun ω => Z ω (π j)))
      = (fun j : Fin M => P.map (fun ω => Z ω j)) := by
    funext j
    exact (hident (π j) j).map_eq
  rw [hfun]

/-- **Joint (statistic, tie-breaker) tuple law invariance.** For an exchangeable array `Z`,
a tie-breaker `U` whose tuple law is invariant under arbitrary reindexing of its index, and
`Z` independent of `U`, the joint law of `(S (Z ∘ σ), U σ)` is invariant under left
translation of the group index, `σ ↦ τ * σ`.

The proof glues the two marginal invariances with `prod_law_invariant_of_indep`: the data are
reindexed by `Y ↦ Y ∘ τ` (which turns `σ ↦ S (Z ∘ σ)` into `σ ↦ S (Z ∘ (τ * σ))`), the
tie-breaker is reindexed by left multiplication `u ↦ u ∘ (τ * ·)`, and the two are read back
through the fixed map `(Y, u) ↦ σ ↦ (S (Y ∘ σ), u σ)`. -/
theorem permOrbitStat_tuple_law_invariant [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (S : (Fin M → Fin d → ℝ) → ℝ) (hS : Measurable S)
    (Z : Ω → Fin M → Fin d → ℝ) (U : Equiv.Perm (Fin M) → Ω → ℝ)
    (hZ : Measurable Z) (hU : ∀ σ, Measurable (U σ))
    (hindepU : IndepFun Z (fun ω σ => U σ ω) P)
    (hZinv : ∀ π : Equiv.Perm (Fin M), P.map (fun ω j => Z ω (π j)) = P.map Z)
    (hUinv : ∀ ρ : Equiv.Perm (Equiv.Perm (Fin M)),
      P.map (fun ω σ => U σ ω) = P.map (fun ω σ => U (ρ σ) ω))
    (τ : Equiv.Perm (Fin M)) :
    P.map (fun ω σ => (permOrbitStat S (Z ω) (τ * σ), U (τ * σ) ω))
      = P.map (fun ω σ => (permOrbitStat S (Z ω) σ, U σ ω)) := by
  set Utuple : Ω → (Equiv.Perm (Fin M) → ℝ) := fun ω σ => U σ ω with hUtupledef
  have hUtuple_meas : Measurable Utuple := Measurable.of_eval hU
  set T1 : (Fin M → Fin d → ℝ) → (Fin M → Fin d → ℝ) := fun Y j => Y (τ j) with hT1def
  set T2 : (Equiv.Perm (Fin M) → ℝ) → (Equiv.Perm (Fin M) → ℝ) :=
    fun u σ => u (τ * σ) with hT2def
  have hT1meas : Measurable T1 := by
    rw [hT1def, measurable_pi_iff]
    intro j
    exact measurable_pi_apply (τ j)
  have hT2meas : Measurable T2 := by
    rw [hT2def, measurable_pi_iff]
    intro σ
    exact measurable_pi_apply (τ * σ)
  have hT1inv : P.map (T1 ∘ Z) = P.map Z := by
    simpa [hT1def, Function.comp_def] using hZinv τ
  have hT2inv : P.map (T2 ∘ Utuple) = P.map Utuple := by
    simpa [hT2def, hUtupledef, Function.comp_def, Equiv.coe_mulLeft]
      using (hUinv (Equiv.mulLeft τ)).symm
  have hprod := prod_law_invariant_of_indep Z Utuple hZ hUtuple_meas hindepU
    T1 T2 hT1meas hT2meas hT1inv hT2inv
  set Ξ : ((Fin M → Fin d → ℝ) × (Equiv.Perm (Fin M) → ℝ)) →
      (Equiv.Perm (Fin M) → ℝ × ℝ) :=
    fun z σ => (S (fun j => z.1 (σ j)), z.2 σ) with hΞdef
  have hΞmeas : Measurable Ξ := by
    rw [hΞdef, measurable_pi_iff]
    intro σ
    refine Measurable.prodMk ?_ ?_
    · exact hS.comp (Measurable.of_eval (fun j =>
        (measurable_pi_apply (σ j)).comp measurable_fst))
    · exact (measurable_pi_apply σ).comp measurable_snd
  have hpair_meas : Measurable (fun ω => (T1 (Z ω), T2 (Utuple ω))) :=
    (hT1meas.comp hZ).prodMk (hT2meas.comp hUtuple_meas)
  have horig_meas : Measurable (fun ω => (Z ω, Utuple ω)) := hZ.prodMk hUtuple_meas
  have heq1 : Measure.map Ξ (P.map (fun ω => (T1 (Z ω), T2 (Utuple ω))))
      = P.map (fun ω σ => (permOrbitStat S (Z ω) (τ * σ), U (τ * σ) ω)) := by
    rw [Measure.map_map hΞmeas hpair_meas]
    congr 1
  have heq2 : Measure.map Ξ (P.map (fun ω => (Z ω, Utuple ω)))
      = P.map (fun ω σ => (permOrbitStat S (Z ω) σ, U σ ω)) := by
    rw [Measure.map_map hΞmeas horig_meas]
    congr 1
  have hstep := congrArg (Measure.map Ξ) hprod
  rw [heq1, heq2] at hstep
  exact hstep

end Generic

/-! ## Target A: the `k`-sample CvM permutation test -/

section KSample

/-- The pooled index of block `r` and observation `i` in the flat array `Fin (k * n)`. -/
def poolIndex {n k : ℕ} (r : Fin k) (i : Fin n) : Fin (k * n) :=
  ⟨r.val * n + i.val, by
    have h1 : r.val * n + i.val < r.val * n + n := Nat.add_lt_add_left i.isLt _
    have h2 : r.val * n + n = (r.val + 1) * n := by rw [Nat.add_mul, one_mul]
    have h3 : (r.val + 1) * n ≤ k * n :=
      Nat.mul_le_mul_right n (Nat.succ_le_of_lt r.isLt)
    exact lt_of_lt_of_le (h2 ▸ h1) h3⟩

@[simp] theorem poolIndex_val {n k : ℕ} (r : Fin k) (i : Fin n) :
    (poolIndex r i).val = r.val * n + i.val := rfl

/-- The inverse split: the observation of block `r` at within-block index `i` of a flat
array on `Fin (k * n)`. -/
def blockSample {d n k : ℕ} (Z : Fin (k * n) → Fin d → ℝ) (r : Fin k) (i : Fin n) :
    Fin d → ℝ :=
  Z (poolIndex r i)

/-- The inverse split: read a flat array on `Fin (k * n)` back as `k` blocks of size `n`. -/
noncomputable def kSampleSplit {d n k : ℕ} (Y : Fin (k * n) → Fin d → ℝ) : ℝ :=
  omegaBarSqDKSample (fun r i => Y (poolIndex r i))

/-- `kSampleSplit` is `omegaBarSqDKSample` of the inverse split `blockSample`. -/
theorem kSampleSplit_eq_blockSample {d n k : ℕ} (Y : Fin (k * n) → Fin d → ℝ) :
    kSampleSplit Y = omegaBarSqDKSample (fun r i => blockSample Y r i) := rfl

/-- The `k`-sample CvM statistic family over the permutation group of the pooled sample. -/
noncomputable def kSamplePermStat {d n k : ℕ} (Z : Fin (k * n) → Fin d → ℝ)
    (σ : Equiv.Perm (Fin (k * n))) : ℝ :=
  permOrbitStat kSampleSplit Z σ

/-- Unfolded form, matching the definition in the module header: permute the pooled
positions, then split. -/
@[simp] theorem kSamplePermStat_apply {d n k : ℕ} (Z : Fin (k * n) → Fin d → ℝ)
    (σ : Equiv.Perm (Fin (k * n))) :
    kSamplePermStat Z σ = omegaBarSqDKSample (fun r i => Z (σ (poolIndex r i))) := rfl

/-- The same statistic through the named inverse split: the permuted flat array is read
back as `k` blocks of size `n`, then `omegaBarSqDKSample` is applied. -/
theorem kSamplePermStat_eq_blockSample {d n k : ℕ} (Z : Fin (k * n) → Fin d → ℝ)
    (σ : Equiv.Perm (Fin (k * n))) :
    kSamplePermStat Z σ
      = omegaBarSqDKSample (fun r i => blockSample (fun j => Z (σ j)) r i) := rfl

/-- The split functional is measurable, inherited from `omegaBarSqDKSample`. -/
theorem measurable_kSampleSplit {d n k : ℕ} (hk : 0 < k) :
    Measurable (kSampleSplit (d := d) (n := n) (k := k)) := by
  have hreindex : Measurable (fun Y : Fin (k * n) → Fin d → ℝ =>
      (fun r i => Y (poolIndex r i) : Fin k → Fin n → Fin d → ℝ)) := by
    rw [measurable_pi_iff]
    intro r
    rw [measurable_pi_iff]
    intro i
    exact measurable_pi_apply (poolIndex r i)
  exact (measurable_omegaBarSqDKSample hk).comp hreindex

/-- Every member of the `k`-sample orbit is measurable. -/
theorem measurable_kSamplePermStat {d n k : ℕ} (hk : 0 < k) {Ω : Type*}
    [MeasurableSpace Ω] {Z : Ω → Fin (k * n) → Fin d → ℝ} (hZ : Measurable Z)
    (σ : Equiv.Perm (Fin (k * n))) : Measurable (fun ω => kSamplePermStat (Z ω) σ) :=
  measurable_permOrbitStat (measurable_kSampleSplit hk) hZ σ

/-- **Exact size control for the `k`-sample CvM permutation test.** With a named
exchangeable null for the pooled array `Z` and an auxiliary tie-breaker `U` that is
measurable, independent of the data, exchangeable in law under arbitrary reindexing and
almost surely pairwise distinct, the raw orbit p-value of `kSamplePermStat` controls Type I
error exactly: `P {p ≤ α} ≤ α`. No distinctness assumption on the statistic. -/
theorem kSamplePermTest_size_control {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n k : ℕ} (hk : 0 < k)
    (Z : Ω → Fin (k * n) → Fin d → ℝ) (U : Equiv.Perm (Fin (k * n)) → Ω → ℝ)
    (hZmeas : Measurable Z) (hUmeas : ∀ σ, Measurable (U σ))
    (hindepU : IndepFun Z (fun ω σ => U σ ω) P)
    (hZinv : ∀ π : Equiv.Perm (Fin (k * n)), P.map (fun ω j => Z ω (π j)) = P.map Z)
    (hUinv : ∀ ρ : Equiv.Perm (Equiv.Perm (Fin (k * n))),
      P.map (fun ω σ => U σ ω) = P.map (fun ω σ => U (ρ σ) ω))
    (hU_no_ties : ∀ᵐ ω ∂P, ∀ σ₁ σ₂ : Equiv.Perm (Fin (k * n)),
      σ₁ ≠ σ₂ → U σ₁ ω ≠ U σ₂ ω)
    (α : ℝ) (hαpos : 0 < α) (hαlt1 : α < 1) :
    P {ω | groupPermPValue (fun σ ω => kSamplePermStat (Z ω) σ) ω ≤ α}
      ≤ ENNReal.ofReal α := by
  set Φ : Equiv.Perm (Fin (k * n)) → Ω → ℝ := fun σ ω => kSamplePermStat (Z ω) σ with hΦdef
  set Ψ : Equiv.Perm (Fin (k * n)) → Ω → ℝ := fun σ ω => kSamplePermStat (Z ω) σ⁻¹ with hΨdef
  set ΨU : Equiv.Perm (Fin (k * n)) → Ω → ℝ := fun σ ω => U σ⁻¹ ω with hΨUdef
  have hΨmeas : ∀ σ, Measurable (Ψ σ) := fun σ => measurable_kSamplePermStat hk hZmeas σ⁻¹
  have hΨUmeas : ∀ σ, Measurable (ΨU σ) := fun σ => hUmeas σ⁻¹
  have h_exch_Ψ : ∀ τ : Equiv.Perm (Fin (k * n)),
      P.map (fun ω σ => (Ψ σ⁻¹ ω, ΨU σ⁻¹ ω))
        = P.map (fun ω σ => (Ψ (τ * σ)⁻¹ ω, ΨU (τ * σ)⁻¹ ω)) := by
    intro τ
    have h := permOrbitStat_tuple_law_invariant (d := d) (M := k * n)
      (S := kSampleSplit (d := d) (n := n) (k := k)) (measurable_kSampleSplit hk)
      Z U hZmeas hUmeas hindepU hZinv hUinv τ
    have h1 : (fun ω σ => (Ψ σ⁻¹ ω, ΨU σ⁻¹ ω))
        = (fun ω σ => (permOrbitStat kSampleSplit (Z ω) σ, U σ ω)) := by
      funext ω σ
      have e1 : Ψ σ⁻¹ ω = permOrbitStat kSampleSplit (Z ω) σ := by
        rw [hΨdef]
        show permOrbitStat kSampleSplit (Z ω) (σ⁻¹)⁻¹ = permOrbitStat kSampleSplit (Z ω) σ
        rw [inv_inv]
      have e2 : ΨU σ⁻¹ ω = U σ ω := by
        rw [hΨUdef]
        show U (σ⁻¹)⁻¹ ω = U σ ω
        rw [inv_inv]
      rw [e1, e2]
    have h2 : (fun ω σ => (Ψ (τ * σ)⁻¹ ω, ΨU (τ * σ)⁻¹ ω))
        = (fun ω σ => (permOrbitStat kSampleSplit (Z ω) (τ * σ), U (τ * σ) ω)) := by
      funext ω σ
      have e1 : Ψ (τ * σ)⁻¹ ω = permOrbitStat kSampleSplit (Z ω) (τ * σ) := by
        rw [hΨdef]
        show permOrbitStat kSampleSplit (Z ω) ((τ * σ)⁻¹)⁻¹
          = permOrbitStat kSampleSplit (Z ω) (τ * σ)
        rw [inv_inv]
      have e2 : ΨU (τ * σ)⁻¹ ω = U (τ * σ) ω := by
        rw [hΨUdef]
        show U ((τ * σ)⁻¹)⁻¹ ω = U (τ * σ) ω
        rw [inv_inv]
      rw [e1, e2]
    rw [h1, h2]
    exact h.symm
  have hU_no_ties_inv : ∀ᵐ ω ∂P, ∀ σ₁ σ₂ : Equiv.Perm (Fin (k * n)),
      σ₁ ≠ σ₂ → ΨU σ₁ ω ≠ ΨU σ₂ ω := by
    filter_upwards [hU_no_ties] with ω hω σ₁ σ₂ hσ
    exact hω σ₁⁻¹ σ₂⁻¹ (fun h => hσ (by simpa using congrArg (·⁻¹) h))
  have hΦ_eq_Ψ_rank : ∀ ω : Ω, rankOfElt Φ 1 ω = rankOfElt Ψ 1 ω := by
    intro ω
    have h2 : (fun σ : Equiv.Perm (Fin (k * n)) => Φ σ⁻¹) = Ψ := by
      funext σ ω'
      rfl
    rw [← h2]
    exact (rankOfElt_inv_reindex Φ ω).symm
  have hpq : ∀ ω : Ω, groupPermPValue Φ ω = groupPermPValue Ψ ω := by
    intro ω
    unfold groupPermPValue
    rw [hΦ_eq_Ψ_rank ω]
  have hset : {ω : Ω | groupPermPValue Φ ω ≤ α} = {ω : Ω | groupPermPValue Ψ ω ≤ α} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hpq ω]
  rw [hset]
  exact groupPermPValue_size_control_unconditional Ψ ΨU hΨmeas hΨUmeas h_exch_Ψ
    hU_no_ties_inv α hαpos hαlt1

/-- **Unconditional `k`-sample size control.** Same conclusion, with the exchangeable null
*derived* from an i.i.d. pooled sample (`iIndepFun` plus pairwise `IdentDistrib`) instead of
assumed. -/
theorem kSamplePermTest_size_control_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d n k : ℕ} (hk : 0 < k)
    (Z : Ω → Fin (k * n) → Fin d → ℝ) (U : Equiv.Perm (Fin (k * n)) → Ω → ℝ)
    (hZmeas : Measurable Z) (hUmeas : ∀ σ, Measurable (U σ))
    (hindepU : IndepFun Z (fun ω σ => U σ ω) P)
    (hZind : iIndepFun (fun j (ω : Ω) => Z ω j) P)
    (hZident : ∀ i j : Fin (k * n), IdentDistrib (fun ω => Z ω i) (fun ω => Z ω j) P P)
    (hUinv : ∀ ρ : Equiv.Perm (Equiv.Perm (Fin (k * n))),
      P.map (fun ω σ => U σ ω) = P.map (fun ω σ => U (ρ σ) ω))
    (hU_no_ties : ∀ᵐ ω ∂P, ∀ σ₁ σ₂ : Equiv.Perm (Fin (k * n)),
      σ₁ ≠ σ₂ → U σ₁ ω ≠ U σ₂ ω)
    (α : ℝ) (hαpos : 0 < α) (hαlt1 : α < 1) :
    P {ω | groupPermPValue (fun σ ω => kSamplePermStat (Z ω) σ) ω ≤ α}
      ≤ ENNReal.ofReal α :=
  kSamplePermTest_size_control hk Z U hZmeas hUmeas hindepU
    (exchangeable_of_iIndepFun_identDistrib hZmeas hZind hZident) hUinv hU_no_ties
    α hαpos hαlt1

end KSample

/-! ## Target B: the fixed-split change-point CvM permutation test

This is a direct specialization of the same construction: no pooling and no inverse split,
the time-ordered array is simply permuted. -/

section ChangePoint

/-- The change-point split functional: the fixed-split statistic read on an array. -/
noncomputable def changePointSplit {d N k : ℕ} (hk : k ≤ N) (Y : Fin N → Fin d → ℝ) : ℝ :=
  omegaBarSqDChangePoint hk Y

/-- The fixed-split change-point CvM statistic family over the permutation group of the
time-ordered sample. -/
noncomputable def changePointPermStat {d N k : ℕ} (hk : k ≤ N) (Z : Fin N → Fin d → ℝ)
    (σ : Equiv.Perm (Fin N)) : ℝ :=
  permOrbitStat (changePointSplit hk) Z σ

/-- Unfolded form: the statistic is `omegaBarSqDChangePoint` applied to `Z ∘ σ`. -/
@[simp] theorem changePointPermStat_apply {d N k : ℕ} (hk : k ≤ N)
    (Z : Fin N → Fin d → ℝ) (σ : Equiv.Perm (Fin N)) :
    changePointPermStat hk Z σ = omegaBarSqDChangePoint hk (fun i => Z (σ i)) := rfl

/-- The change-point split functional is measurable, inherited from
`omegaBarSqDChangePoint`. -/
theorem measurable_changePointSplit {d N k : ℕ} (hk : k ≤ N) :
    Measurable (changePointSplit (d := d) (N := N) (k := k) hk) :=
  measurable_omegaBarSqDChangePoint hk

/-- Every member of the change-point orbit is measurable. -/
theorem measurable_changePointPermStat {d N k : ℕ} (hk : k ≤ N) {Ω : Type*}
    [MeasurableSpace Ω] {Z : Ω → Fin N → Fin d → ℝ} (hZ : Measurable Z)
    (σ : Equiv.Perm (Fin N)) : Measurable (fun ω => changePointPermStat hk (Z ω) σ) :=
  measurable_permOrbitStat (measurable_changePointSplit hk) hZ σ

/-- **Exact size control for the fixed-split change-point CvM permutation test.** Same
conclusion as `kSamplePermTest_size_control`, with the exchangeability null imposed on the
time-ordered sample and the group `Equiv.Perm (Fin N)` acting on time positions. -/
theorem changePointPermTest_size_control {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d N k : ℕ} (hk : k ≤ N)
    (Z : Ω → Fin N → Fin d → ℝ) (U : Equiv.Perm (Fin N) → Ω → ℝ)
    (hZmeas : Measurable Z) (hUmeas : ∀ σ, Measurable (U σ))
    (hindepU : IndepFun Z (fun ω σ => U σ ω) P)
    (hZinv : ∀ π : Equiv.Perm (Fin N), P.map (fun ω j => Z ω (π j)) = P.map Z)
    (hUinv : ∀ ρ : Equiv.Perm (Equiv.Perm (Fin N)),
      P.map (fun ω σ => U σ ω) = P.map (fun ω σ => U (ρ σ) ω))
    (hU_no_ties : ∀ᵐ ω ∂P, ∀ σ₁ σ₂ : Equiv.Perm (Fin N),
      σ₁ ≠ σ₂ → U σ₁ ω ≠ U σ₂ ω)
    (α : ℝ) (hαpos : 0 < α) (hαlt1 : α < 1) :
    P {ω | groupPermPValue (fun σ ω => changePointPermStat hk (Z ω) σ) ω ≤ α}
      ≤ ENNReal.ofReal α := by
  set Φ : Equiv.Perm (Fin N) → Ω → ℝ := fun σ ω => changePointPermStat hk (Z ω) σ with hΦdef
  set Ψ : Equiv.Perm (Fin N) → Ω → ℝ := fun σ ω => changePointPermStat hk (Z ω) σ⁻¹ with hΨdef
  set ΨU : Equiv.Perm (Fin N) → Ω → ℝ := fun σ ω => U σ⁻¹ ω with hΨUdef
  have hΨmeas : ∀ σ, Measurable (Ψ σ) := fun σ => measurable_changePointPermStat hk hZmeas σ⁻¹
  have hΨUmeas : ∀ σ, Measurable (ΨU σ) := fun σ => hUmeas σ⁻¹
  have h_exch_Ψ : ∀ τ : Equiv.Perm (Fin N),
      P.map (fun ω σ => (Ψ σ⁻¹ ω, ΨU σ⁻¹ ω))
        = P.map (fun ω σ => (Ψ (τ * σ)⁻¹ ω, ΨU (τ * σ)⁻¹ ω)) := by
    intro τ
    have h := permOrbitStat_tuple_law_invariant (d := d) (M := N)
      (S := changePointSplit (d := d) (N := N) (k := k) hk) (measurable_changePointSplit hk)
      Z U hZmeas hUmeas hindepU hZinv hUinv τ
    have h1 : (fun ω σ => (Ψ σ⁻¹ ω, ΨU σ⁻¹ ω))
        = (fun ω σ => (permOrbitStat (changePointSplit hk) (Z ω) σ, U σ ω)) := by
      funext ω σ
      have e1 : Ψ σ⁻¹ ω = permOrbitStat (changePointSplit hk) (Z ω) σ := by
        rw [hΨdef]
        show permOrbitStat (changePointSplit hk) (Z ω) (σ⁻¹)⁻¹
          = permOrbitStat (changePointSplit hk) (Z ω) σ
        rw [inv_inv]
      have e2 : ΨU σ⁻¹ ω = U σ ω := by
        rw [hΨUdef]
        show U (σ⁻¹)⁻¹ ω = U σ ω
        rw [inv_inv]
      rw [e1, e2]
    have h2 : (fun ω σ => (Ψ (τ * σ)⁻¹ ω, ΨU (τ * σ)⁻¹ ω))
        = (fun ω σ => (permOrbitStat (changePointSplit hk) (Z ω) (τ * σ), U (τ * σ) ω)) := by
      funext ω σ
      have e1 : Ψ (τ * σ)⁻¹ ω = permOrbitStat (changePointSplit hk) (Z ω) (τ * σ) := by
        rw [hΨdef]
        show permOrbitStat (changePointSplit hk) (Z ω) ((τ * σ)⁻¹)⁻¹
          = permOrbitStat (changePointSplit hk) (Z ω) (τ * σ)
        rw [inv_inv]
      have e2 : ΨU (τ * σ)⁻¹ ω = U (τ * σ) ω := by
        rw [hΨUdef]
        show U ((τ * σ)⁻¹)⁻¹ ω = U (τ * σ) ω
        rw [inv_inv]
      rw [e1, e2]
    rw [h1, h2]
    exact h.symm
  have hU_no_ties_inv : ∀ᵐ ω ∂P, ∀ σ₁ σ₂ : Equiv.Perm (Fin N),
      σ₁ ≠ σ₂ → ΨU σ₁ ω ≠ ΨU σ₂ ω := by
    filter_upwards [hU_no_ties] with ω hω σ₁ σ₂ hσ
    exact hω σ₁⁻¹ σ₂⁻¹ (fun h => hσ (by simpa using congrArg (·⁻¹) h))
  have hΦ_eq_Ψ_rank : ∀ ω : Ω, rankOfElt Φ 1 ω = rankOfElt Ψ 1 ω := by
    intro ω
    have h2 : (fun σ : Equiv.Perm (Fin N) => Φ σ⁻¹) = Ψ := by
      funext σ ω'
      rfl
    rw [← h2]
    exact (rankOfElt_inv_reindex Φ ω).symm
  have hpq : ∀ ω : Ω, groupPermPValue Φ ω = groupPermPValue Ψ ω := by
    intro ω
    unfold groupPermPValue
    rw [hΦ_eq_Ψ_rank ω]
  have hset : {ω : Ω | groupPermPValue Φ ω ≤ α} = {ω : Ω | groupPermPValue Ψ ω ≤ α} := by
    ext ω
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hpq ω]
  rw [hset]
  exact groupPermPValue_size_control_unconditional Ψ ΨU hΨmeas hΨUmeas h_exch_Ψ
    hU_no_ties_inv α hαpos hαlt1

/-- **Unconditional change-point size control.** Same conclusion, with the exchangeable
null derived from an i.i.d. time-ordered sample. -/
theorem changePointPermTest_size_control_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d N k : ℕ} (hk : k ≤ N)
    (Z : Ω → Fin N → Fin d → ℝ) (U : Equiv.Perm (Fin N) → Ω → ℝ)
    (hZmeas : Measurable Z) (hUmeas : ∀ σ, Measurable (U σ))
    (hindepU : IndepFun Z (fun ω σ => U σ ω) P)
    (hZind : iIndepFun (fun j (ω : Ω) => Z ω j) P)
    (hZident : ∀ i j : Fin N, IdentDistrib (fun ω => Z ω i) (fun ω => Z ω j) P P)
    (hUinv : ∀ ρ : Equiv.Perm (Equiv.Perm (Fin N)),
      P.map (fun ω σ => U σ ω) = P.map (fun ω σ => U (ρ σ) ω))
    (hU_no_ties : ∀ᵐ ω ∂P, ∀ σ₁ σ₂ : Equiv.Perm (Fin N),
      σ₁ ≠ σ₂ → U σ₁ ω ≠ U σ₂ ω)
    (α : ℝ) (hαpos : 0 < α) (hαlt1 : α < 1) :
    P {ω | groupPermPValue (fun σ ω => changePointPermStat hk (Z ω) σ) ω ≤ α}
      ≤ ENNReal.ofReal α :=
  changePointPermTest_size_control hk Z U hZmeas hUmeas hindepU
    (exchangeable_of_iIndepFun_identDistrib hZmeas hZind hZident) hUinv hU_no_ties
    α hαpos hαlt1

end ChangePoint

end SteinGate
