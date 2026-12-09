/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Certified weighted-chi-square box-tail checker (numerics item 6)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12, numerical
certification layer, design item 6. Certifies `p_lo ≤ P(Σᵢ λᵢZᵢ² > q) ≤ p_hi` for iid
standard-normal `Z : Fin d → ℝ` and weights only known through certified rational interval
bounds `ℓᵢ ≤ λᵢ ≤ uᵢ` — the situation after Sylvester's-law-based inertia certification
(`Numerics/RationalCongruence.lean`) leaves the exact eigenvalues uncertified but their
sign/magnitude brackets certified. Deliberately generic: no CvM import, no dependence on
`RationalCongruenceCertificate` — only `GaussianIntervalMass.lean`'s certified 1-D density
machinery.

## Route

A single rational partition `cutPts : Fin (m+1) → ℚ` is shared across all `d` coordinates
(the `Zᵢ` are iid, so one certified 1-D density-bracket table serves every dimension). The
checker enumerates the *complete* Cartesian grid `Fin d → Fin m` internally (never trusting
a supplied box list): for each cell index tuple `j`, `boxMassLo/Hi j` is the certified
probability-mass bracket for that box (`∏ᵢ` of the shared per-cell 1-D brackets, via
`Measure.pi_pi`), and `boxQLo/Hi j` is the certified bracket for `Σᵢ λᵢ zᵢ²` over the box
(weighted sum of `sqBounds`, the per-cell `zᵢ²` bracket — `0` as the lower endpoint whenever
the cell straddles the origin).

Each box is classified against `q`: `q < boxQLo j` means every point in the box is
*definitely above* the threshold (credited to `p_lo`); `boxQHi j ≤ q` means *definitely
below* (excluded from `p_hi`); anything else is ambiguous (excluded from `p_lo`, but
credited to `p_hi`). The mass outside the shared grid entirely (`Fin d → ℝ` minus the big
box `(cutPts 0, cutPts m]^d`) is bounded by `1 − (windowMassLo)^d`
(`windowMassLo` a certified lower bound on a single coordinate's mass inside its window) and
added to `p_hi`, then clamped to `1`.

## What this closes

* `sqBounds` — the rational `zᵢ²` bracket on a cell (`2 ×` `densityQBounds`, reusing its
  min/max-straddling logic).
* `cellMass_sound` — the certified probability mass of a single cell, bridging
  `densityBoundsOnInterval_sound` to `(gaussianReal 0 1).real (Set.Ioc lo hi)` (the same
  bridge `GaussianIntervalMassCertificate.verify_sound` uses, specialized to one interval).
* **`BoxTailCertificate`**, **`verify`**, **`verify_sound`** — the certificate, its
  executable `Bool` checker (enumerating the full grid, verifying every mass bracket lies in
  `[0, 1]` before multiplying), and the soundness theorem.
-/
import Mathlib
import SteinGate.Numerics.GaussianIntervalMass

namespace SteinGate

open Real MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

/-- **The `zᵢ²` bracket on a cell** `[lo, hi]`: `2 ×` the `x²/2` bracket
(`densityQBounds`), reusing its straddling-the-origin logic. -/
def sqBounds (lo hi : ℚ) : ℚ × ℚ := (2 * (densityQBounds lo hi).1, 2 * (densityQBounds lo hi).2)

theorem sqBounds_sound {lo hi x : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) (loQ hiQ : ℚ)
    (hloc : (loQ : ℝ) = lo) (hhic : (hiQ : ℝ) = hi) :
    (((sqBounds loQ hiQ).1 : ℚ) : ℝ) ≤ x ^ 2 ∧ x ^ 2 ≤ (((sqBounds loQ hiQ).2 : ℚ) : ℝ) := by
  have hmem := sq_div_two_mem_Icc hlo hhi
  have hcast := densityQBounds_cast loQ hiQ
  rw [hloc, hhic] at hcast
  unfold sqBounds
  push_cast
  rw [hcast.1, hcast.2]
  constructor
  · linarith [hmem.1]
  · linarith [hmem.2]

/-- **The certified probability mass of a single cell** `(lo, hi]`, bridging
`densityBoundsOnInterval_sound` (pointwise density brackets) to the actual measure of the
interval under `gaussianReal 0 1` — the same route `GaussianIntervalMassCertificate.verify_sound`
takes, specialized to one interval (no partition chaining needed). -/
theorem cellMass_sound (lo hi : ℚ) (hlohi : lo ≤ hi) (k n : ℕ) (hn : 0 < n)
    (hk : (densityQBounds lo hi).2 / (2 ^ k : ℕ) ≤ 1) :
    ((densityBoundsOnInterval lo hi k n).1 : ℝ) * ((hi : ℝ) - (lo : ℝ))
        ≤ (gaussianReal 0 1).real (Set.Ioc (lo : ℝ) (hi : ℝ))
      ∧ (gaussianReal 0 1).real (Set.Ioc (lo : ℝ) (hi : ℝ))
        ≤ ((densityBoundsOnInterval lo hi k n).2 : ℝ) * ((hi : ℝ) - (lo : ℝ)) := by
  have hlohiR : (lo : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hlohi
  have hrect := intervalIntegral_gaussianPDFReal_rect (lo : ℝ) (hi : ℝ) hlohiR _ _
    (fun x hx => densityBoundsOnInterval_sound lo hi k n hn hk x hx.1 hx.2)
  have hnn : (0:ℝ) ≤ ∫ x in (lo:ℝ)..(hi:ℝ), gaussianPDFReal 0 1 x := by
    rw [intervalIntegral.integral_of_le hlohiR]
    exact setIntegral_nonneg measurableSet_Ioc (fun x _ => gaussianPDFReal_nonneg 0 1 x)
  have hbridge : (gaussianReal 0 1).real (Set.Ioc (lo:ℝ) (hi:ℝ))
      = ∫ x in (lo:ℝ)..(hi:ℝ), gaussianPDFReal 0 1 x := by
    unfold MeasureTheory.Measure.real
    rw [gaussianReal_apply_eq_integral 0 (by norm_num) _, ← intervalIntegral.integral_of_le hlohiR,
      ENNReal.toReal_ofReal hnn]
  rw [hbridge]
  exact hrect

/-! ## The certificate -/

/-- **Certificate for `p_lo ≤ P(Σᵢ λᵢZᵢ² > q) ≤ p_hi`**, `Z : Fin d → ℝ` iid standard normal,
weights only certified through the interval brackets `weightLo/weightHi`. -/
structure BoxTailCertificate where
  d : ℕ
  q : ℚ
  weightLo : Fin d → ℚ
  weightHi : Fin d → ℚ
  m : ℕ
  cutPts : Fin (m + 1) → ℚ
  k : ℕ
  expOrders : Fin m → ℕ
  pLo : ℚ
  pHi : ℚ

variable (cert : BoxTailCertificate)

def cellLo (i : Fin cert.m) : ℚ := cert.cutPts i.castSucc
def cellHi (i : Fin cert.m) : ℚ := cert.cutPts i.succ

/-- **The certified probability-mass bracket of cell `i`** — the density bracket
(`densityBoundsOnInterval`) times the cell's width. -/
def cellMassBounds (i : Fin cert.m) : ℚ × ℚ :=
  let dens := densityBoundsOnInterval (cellLo cert i) (cellHi cert i) cert.k (cert.expOrders i)
  let w := cellHi cert i - cellLo cert i
  (dens.1 * w, dens.2 * w)

/-- **The certified `Σᵢ λᵢzᵢ²` bracket over box `j`.** -/
def boxQLo (j : Fin cert.d → Fin cert.m) : ℚ :=
  ∑ i, cert.weightLo i * (sqBounds (cellLo cert (j i)) (cellHi cert (j i))).1

def boxQHi (j : Fin cert.d → Fin cert.m) : ℚ :=
  ∑ i, cert.weightHi i * (sqBounds (cellLo cert (j i)) (cellHi cert (j i))).2

/-- **The certified probability-mass bracket of box `j`.** -/
def boxMassLo (j : Fin cert.d → Fin cert.m) : ℚ := ∏ i, (cellMassBounds cert (j i)).1

def boxMassHi (j : Fin cert.d → Fin cert.m) : ℚ := ∏ i, (cellMassBounds cert (j i)).2

/-- **The lower grid bound**: sum of the mass of every box definitely entirely above `q`. -/
def gridPLo : ℚ :=
  ∑ j : Fin cert.d → Fin cert.m, if cert.q < boxQLo cert j then boxMassLo cert j else 0

/-- **The raw upper grid bound**: sum of the mass of every box not definitely entirely
below `q`. -/
def gridPHiRaw : ℚ :=
  ∑ j : Fin cert.d → Fin cert.m, if boxQHi cert j ≤ cert.q then 0 else boxMassHi cert j

/-- A certified lower bound on a single coordinate's mass inside the shared window. -/
def windowMassLo : ℚ := ∑ i : Fin cert.m, (cellMassBounds cert i).1

/-- Certified upper bound on the mass falling entirely outside the shared grid
(`1 − (windowMassLo)^d`, since the `d` coordinates are independent). -/
def omittedBound : ℚ := 1 - windowMassLo cert ^ cert.d

/-- **The final, clamped upper grid bound.** -/
def gridPHi : ℚ := min 1 (gridPHiRaw cert + omittedBound cert)

/-- **The executable Boolean checker.** Verifies: the shared partition is well-formed and
strictly increasing, every Taylor order positive, every cell's range-reduction hypothesis
satisfied, **every cell mass bracket lies in `[0, 1]`**, every weight bracket nonnegative
and well-ordered, and the claimed `pLo`/`pHi` are sound relative to the (internally,
completely enumerated) grid sums. -/
def BoxTailCertificate.verify (cert : BoxTailCertificate) : Bool :=
  decide (1 ≤ cert.m) &&
  decide (∀ i : Fin cert.m, cellLo cert i < cellHi cert i) &&
  decide (∀ i : Fin cert.m, 0 < cert.expOrders i) &&
  decide (∀ i : Fin cert.m,
    (densityQBounds (cellLo cert i) (cellHi cert i)).2 / (2 ^ cert.k : ℕ) ≤ 1) &&
  decide (∀ i : Fin cert.m, 0 ≤ (cellMassBounds cert i).1 ∧ (cellMassBounds cert i).2 ≤ 1) &&
  decide (∀ i : Fin cert.d, 0 ≤ cert.weightLo i ∧ cert.weightLo i ≤ cert.weightHi i) &&
  decide (cert.pLo ≤ gridPLo cert) &&
  decide (gridPHi cert ≤ cert.pHi)

/-! ## Soundness -/

/-- The shared partition, cast to a real sequence indexed by `ℕ` (clamped at `cert.m`), for
use with Mathlib's `Ioc_subset_biUnion_Ioc`/`sum_integral_adjacent_intervals_Ico`. -/
def cutSeq (cert : BoxTailCertificate) : ℕ → ℝ :=
  fun i => ((cert.cutPts ⟨min i cert.m, by omega⟩ : ℚ) : ℝ)

theorem cutSeq_cellLo (i : Fin cert.m) : cutSeq cert i.1 = (cellLo cert i : ℝ) := by
  unfold cutSeq cellLo
  congr 2
  apply Fin.ext
  simp [min_eq_left i.2.le]

theorem cutSeq_cellHi (i : Fin cert.m) : cutSeq cert (i.1 + 1) = (cellHi cert i : ℝ) := by
  unfold cutSeq cellHi
  congr 2
  apply Fin.ext
  have hle : i.1 + 1 ≤ cert.m := i.2
  simp [min_eq_left hle]

theorem cutSeq_zero (hm : 1 ≤ cert.m) : cutSeq cert 0 = (cert.cutPts 0 : ℝ) := by
  unfold cutSeq
  congr 2

theorem cutSeq_m : cutSeq cert cert.m = (cert.cutPts (Fin.last cert.m) : ℝ) := by
  unfold cutSeq
  congr 2
  apply Fin.ext
  simp

/-- **Box `j`, as a subset of `Fin cert.d → ℝ`.** -/
def boxSet (j : Fin cert.d → Fin cert.m) : Set (Fin cert.d → ℝ) :=
  Set.pi Set.univ (fun i => Set.Ioc (cutSeq cert (j i).1) (cutSeq cert ((j i).1 + 1)))

/-- **The shared big window, as a subset of `Fin cert.d → ℝ`.** -/
def bigWindowSet : Set (Fin cert.d → ℝ) :=
  Set.pi Set.univ (fun _ : Fin cert.d => Set.Ioc (cutSeq cert 0) (cutSeq cert cert.m))

theorem boxSet_measurableSet (j : Fin cert.d → Fin cert.m) : MeasurableSet (boxSet cert j) :=
  MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Ioc)

theorem bigWindowSet_measurableSet : MeasurableSet (bigWindowSet cert) :=
  MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Ioc)

/-- **The measure of box `j` is certified.** -/
theorem boxSet_mass_bounds (hval : ∀ i : Fin cert.m, cellLo cert i < cellHi cert i)
    (hn : ∀ i : Fin cert.m, 0 < cert.expOrders i)
    (hk : ∀ i : Fin cert.m,
      (densityQBounds (cellLo cert i) (cellHi cert i)).2 / (2 ^ cert.k : ℕ) ≤ 1)
    (hmb : ∀ i : Fin cert.m, 0 ≤ (cellMassBounds cert i).1)
    (j : Fin cert.d → Fin cert.m) :
    (boxMassLo cert j : ℝ)
        ≤ (Measure.pi (fun _ : Fin cert.d => gaussianReal 0 1)).real (boxSet cert j)
      ∧ (Measure.pi (fun _ : Fin cert.d => gaussianReal 0 1)).real (boxSet cert j)
        ≤ (boxMassHi cert j : ℝ) := by
  have hpi : (Measure.pi (fun _ : Fin cert.d => gaussianReal 0 1)) (boxSet cert j)
      = ∏ i, gaussianReal 0 1 (Set.Ioc (cutSeq cert (j i).1) (cutSeq cert ((j i).1 + 1))) :=
    Measure.pi_pi _ _
  have hreal : (Measure.pi (fun _ : Fin cert.d => gaussianReal 0 1)).real (boxSet cert j)
      = ∏ i, (gaussianReal 0 1).real (Set.Ioc (cutSeq cert (j i).1) (cutSeq cert ((j i).1 + 1))) := by
    unfold MeasureTheory.Measure.real
    rw [hpi, ENNReal.toReal_prod]
  rw [hreal]
  have hcell : ∀ i : Fin cert.d,
      (cellMassBounds cert (j i)).1 ≤ (gaussianReal 0 1).real
          (Set.Ioc (cutSeq cert (j i).1) (cutSeq cert ((j i).1 + 1)))
        ∧ (gaussianReal 0 1).real
            (Set.Ioc (cutSeq cert (j i).1) (cutSeq cert ((j i).1 + 1)))
          ≤ (cellMassBounds cert (j i)).2 := by
    intro i
    rw [cutSeq_cellLo, cutSeq_cellHi]
    have hcm := cellMass_sound (cellLo cert (j i)) (cellHi cert (j i)) (hval (j i)).le cert.k
      (cert.expOrders (j i)) (hn (j i)) (hk (j i))
    unfold cellMassBounds
    push_cast
    convert hcm using 2 <;> ring
  refine ⟨?_, ?_⟩
  · unfold boxMassLo
    push_cast
    apply Finset.prod_le_prod₀
    · intro i _
      exact_mod_cast hmb (j i)
    · intro i _
      exact_mod_cast (hcell i).1
  · unfold boxMassHi
    push_cast
    apply Finset.prod_le_prod₀
    · intro i _
      exact measureReal_nonneg
    · intro i _
      exact_mod_cast (hcell i).2

theorem cutSeq_mono (hval : ∀ i : Fin cert.m, cellLo cert i < cellHi cert i) :
    Monotone (cutSeq cert) := by
  have hsm : StrictMono cert.cutPts := Fin.strictMono_iff_lt_succ.mpr hval
  intro a b hab
  unfold cutSeq
  have hle : min a cert.m ≤ min b cert.m := by omega
  exact_mod_cast hsm.monotone (Fin.mk_le_mk.mpr hle)

theorem cutSeq_zero_le_m (hval : ∀ i : Fin cert.m, cellLo cert i < cellHi cert i) :
    cutSeq cert 0 ≤ cutSeq cert cert.m :=
  cutSeq_mono cert hval (Nat.zero_le _)

/-- **The shared window's measure is certified below by `windowMassLo`.** -/
theorem window_mass_ge (hval : ∀ i : Fin cert.m, cellLo cert i < cellHi cert i)
    (hn : ∀ i : Fin cert.m, 0 < cert.expOrders i)
    (hk : ∀ i : Fin cert.m,
      (densityQBounds (cellLo cert i) (cellHi cert i)).2 / (2 ^ cert.k : ℕ) ≤ 1) :
    (windowMassLo cert : ℝ)
      ≤ (gaussianReal 0 1).real (Set.Ioc (cutSeq cert 0) (cutSeq cert cert.m)) := by
  have hlohi := cutSeq_zero_le_m cert hval
  have hbridge : (gaussianReal 0 1).real (Set.Ioc (cutSeq cert 0) (cutSeq cert cert.m))
      = ∫ x in (cutSeq cert 0)..(cutSeq cert cert.m), gaussianPDFReal 0 1 x := by
    unfold MeasureTheory.Measure.real
    rw [gaussianReal_apply_eq_integral 0 (by norm_num) _, ← intervalIntegral.integral_of_le hlohi,
      ENNReal.toReal_ofReal (by
        rw [intervalIntegral.integral_of_le hlohi]
        exact setIntegral_nonneg measurableSet_Ioc (fun x _ => gaussianPDFReal_nonneg 0 1 x))]
  rw [hbridge]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico (f := gaussianPDFReal 0 1)
    (a := cutSeq cert) (Nat.zero_le cert.m)
    (fun k _ => (integrable_gaussianPDFReal 0 1).intervalIntegrable)
  rw [← hsum, ← Finset.range_eq_Ico,
    ← Fin.sum_univ_eq_sum_range
      (fun k => ∫ x in cutSeq cert k..cutSeq cert (k + 1), gaussianPDFReal 0 1 x) cert.m]
  unfold windowMassLo cellMassBounds
  push_cast
  apply Finset.sum_le_sum
  intro i _
  rw [cutSeq_cellLo, cutSeq_cellHi]
  have hleR : (cellLo cert i : ℝ) ≤ (cellHi cert i : ℝ) := by exact_mod_cast (hval i).le
  have hbr : (gaussianReal 0 1).real (Set.Ioc (cellLo cert i : ℝ) (cellHi cert i : ℝ))
      = ∫ x in (cellLo cert i : ℝ)..(cellHi cert i : ℝ), gaussianPDFReal 0 1 x := by
    unfold MeasureTheory.Measure.real
    rw [gaussianReal_apply_eq_integral 0 (by norm_num) _,
      ← intervalIntegral.integral_of_le hleR, ENNReal.toReal_ofReal (by
        rw [intervalIntegral.integral_of_le hleR]
        exact setIntegral_nonneg measurableSet_Ioc (fun x _ => gaussianPDFReal_nonneg 0 1 x))]
  rw [← hbr]
  exact_mod_cast (cellMass_sound (cellLo cert i) (cellHi cert i) (hval i).le cert.k
    (cert.expOrders i) (hn i) (hk i)).1

/-- **The boxes are pairwise disjoint.** -/
theorem boxSet_disjoint (hval : ∀ i : Fin cert.m, cellLo cert i < cellHi cert i)
    {j j' : Fin cert.d → Fin cert.m} (hne : j ≠ j') :
    Disjoint (boxSet cert j) (boxSet cert j') := by
  rw [Set.disjoint_left]
  intro z hz hz'
  apply hne
  funext i
  have hmono := cutSeq_mono cert hval
  have hzi := hz i (Set.mem_univ i)
  have hzi' := hz' i (Set.mem_univ i)
  by_contra hcontra
  rcases lt_or_gt_of_ne (fun h => hcontra (Fin.ext h)) with hlt | hgt
  · have h1 : (j i).1 + 1 ≤ (j' i).1 := hlt
    have h2 : cutSeq cert ((j i).1 + 1) ≤ cutSeq cert (j' i).1 := hmono h1
    linarith [hzi.2, hzi'.1]
  · have h1 : (j' i).1 + 1 ≤ (j i).1 := hgt
    have h2 : cutSeq cert ((j' i).1 + 1) ≤ cutSeq cert (j i).1 := hmono h1
    linarith [hzi'.2, hzi.1]

/-- **The shared grid covers the big window.** -/
theorem bigWindowSet_subset_iUnion (hval : ∀ i : Fin cert.m, cellLo cert i < cellHi cert i) :
    bigWindowSet cert ⊆ ⋃ j : Fin cert.d → Fin cert.m, boxSet cert j := by
  intro z hz
  have hcov : ∀ i : Fin cert.d,
      ∃ c : Fin cert.m, z i ∈ Set.Ioc (cutSeq cert c.1) (cutSeq cert (c.1 + 1)) := by
    intro i
    have hzi : z i ∈ Set.Ioc (cutSeq cert 0) (cutSeq cert cert.m) := hz i (Set.mem_univ i)
    have hsub := Ioc_subset_biUnion_Ioc cert.m (cutSeq cert)
    have hmem := hsub hzi
    simp only [Set.mem_iUnion, Finset.mem_range] at hmem
    obtain ⟨k, hkm, hk⟩ := hmem
    exact ⟨⟨k, hkm⟩, hk⟩
  choose c hc using hcov
  exact Set.mem_iUnion.mpr ⟨c, Set.mem_pi.mpr (fun i _ => hc i)⟩

/-- **Pointwise `Σᵢ λᵢzᵢ²` bracket over box `j`**, for any `z` in the box and any weight
vector `w` consistent with the certified interval bounds. -/
theorem boxQ_bounds_pointwise (hval : ∀ i : Fin cert.m, cellLo cert i < cellHi cert i)
    (hw0 : ∀ i : Fin cert.d, 0 ≤ cert.weightLo i)
    (j : Fin cert.d → Fin cert.m) (z : Fin cert.d → ℝ) (hz : z ∈ boxSet cert j)
    (w : Fin cert.d → ℝ) (hw : ∀ i, (cert.weightLo i : ℝ) ≤ w i ∧ w i ≤ (cert.weightHi i : ℝ)) :
    (boxQLo cert j : ℝ) ≤ ∑ i, w i * (z i) ^ 2 ∧ ∑ i, w i * (z i) ^ 2 ≤ (boxQHi cert j : ℝ) := by
  have hsq : ∀ i : Fin cert.d,
      ((sqBounds (cellLo cert (j i)) (cellHi cert (j i))).1 : ℝ) ≤ (z i) ^ 2
        ∧ (z i) ^ 2 ≤ ((sqBounds (cellLo cert (j i)) (cellHi cert (j i))).2 : ℝ) := by
    intro i
    have hzi := hz i (Set.mem_univ i)
    simp only [] at hzi
    rw [cutSeq_cellLo, cutSeq_cellHi] at hzi
    exact sqBounds_sound hzi.1.le hzi.2 (cellLo cert (j i)) (cellHi cert (j i)) rfl rfl
  constructor
  · unfold boxQLo
    push_cast
    apply Finset.sum_le_sum
    intro i _
    have hwlo := hw0 i
    have hzlo : (0:ℝ) ≤ (( sqBounds (cellLo cert (j i)) (cellHi cert (j i))).1 : ℝ) := by
      have : (0:ℚ) ≤ (sqBounds (cellLo cert (j i)) (cellHi cert (j i))).1 := by
        unfold sqBounds densityQBounds
        dsimp only
        split_ifs <;> positivity
      exact_mod_cast this
    have hwloR : (cert.weightLo i : ℝ) ≤ w i := (hw i).1
    have hbnn : (0:ℝ) ≤ w i := (by exact_mod_cast hwlo : (0:ℝ) ≤ (cert.weightLo i : ℝ)).trans hwloR
    exact mul_le_mul hwloR (hsq i).1 hzlo hbnn
  · unfold boxQHi
    push_cast
    apply Finset.sum_le_sum
    intro i _
    have hbnn2 : (0:ℝ) ≤ (cert.weightHi i : ℝ) :=
      (by exact_mod_cast hw0 i : (0:ℝ) ≤ (cert.weightLo i : ℝ)).trans ((hw i).1.trans (hw i).2)
    exact mul_le_mul (hw i).2 (hsq i).2 (sq_nonneg _) hbnn2

/-- **The tail event** `{z | q < Σᵢ wᵢzᵢ²}`. -/
def eventSet (w : Fin cert.d → ℝ) : Set (Fin cert.d → ℝ) := {z | (cert.q : ℝ) < ∑ i, w i * (z i) ^ 2}

theorem eventSet_measurableSet (w : Fin cert.d → ℝ) : MeasurableSet (eventSet cert w) :=
  measurableSet_lt measurable_const
    (Finset.measurable_sum _ (fun i _ => measurable_const.mul ((measurable_pi_apply i).pow_const 2)))

/-- **Soundness.** Whenever `verify` returns `true`, `cert.pLo`/`cert.pHi` genuinely bracket
`P(Σᵢ λᵢZᵢ² > q)` for `Z` iid standard normal and *any* weight vector `w` consistent with
the certified interval bounds. -/
theorem BoxTailCertificate.verify_sound (cert : BoxTailCertificate) (h : cert.verify = true)
    (w : Fin cert.d → ℝ) (hw : ∀ i, (cert.weightLo i : ℝ) ≤ w i ∧ w i ≤ (cert.weightHi i : ℝ)) :
    (cert.pLo : ℝ) ≤ (Measure.pi (fun _ : Fin cert.d => gaussianReal 0 1)).real (eventSet cert w)
      ∧ (Measure.pi (fun _ : Fin cert.d => gaussianReal 0 1)).real (eventSet cert w)
        ≤ (cert.pHi : ℝ) := by
  unfold BoxTailCertificate.verify at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_hm1, hval⟩, hn⟩, hk⟩, hmb⟩, hwOrd⟩, hpLo⟩, hpHi⟩ := h
  set μ := Measure.pi (fun _ : Fin cert.d => gaussianReal 0 1) with hμdef
  have hmblo : ∀ i : Fin cert.m, 0 ≤ (cellMassBounds cert i).1 := fun i => (hmb i).1
  have hw0 : ∀ i : Fin cert.d, 0 ≤ cert.weightLo i := fun i => (hwOrd i).1
  have hevmeas := eventSet_measurableSet cert w
  -- Lower bound.
  have hlower : (gridPLo cert : ℝ) ≤ μ.real (eventSet cert w) := by
    set aboveFinset := Finset.univ.filter (fun j : Fin cert.d → Fin cert.m => cert.q < boxQLo cert j)
      with haboveDef
    have hsubset : (⋃ j ∈ aboveFinset, boxSet cert j) ⊆ eventSet cert w := by
      intro z hz
      simp only [Set.mem_iUnion] at hz
      obtain ⟨j, hjmem, hzj⟩ := hz
      have hqb := (boxQ_bounds_pointwise cert hval hw0 j z hzj w hw).1
      simp only [haboveDef, Finset.mem_filter, Finset.mem_univ, true_and] at hjmem
      show (cert.q : ℝ) < ∑ i, w i * (z i) ^ 2
      calc (cert.q : ℝ) < (boxQLo cert j : ℝ) := by exact_mod_cast hjmem
        _ ≤ _ := hqb
    have hunion_measurable : ∀ j ∈ aboveFinset, MeasurableSet (boxSet cert j) :=
      fun j _ => boxSet_measurableSet cert j
    have hunion_disjoint : (aboveFinset : Set (Fin cert.d → Fin cert.m)).PairwiseDisjoint (boxSet cert) :=
      fun j _ j' _ hne => boxSet_disjoint cert hval hne
    have heq := measure_biUnion_finset (μ := μ) hunion_disjoint hunion_measurable
    have hmono : μ (⋃ j ∈ aboveFinset, boxSet cert j) ≤ μ (eventSet cert w) := measure_mono hsubset
    have hsummass : (gridPLo cert : ℝ) ≤ (∑ j ∈ aboveFinset, μ (boxSet cert j)).toReal := by
      rw [ENNReal.toReal_sum (fun j _ => measure_ne_top μ _)]
      unfold gridPLo
      rw [Finset.sum_filter]
      push_cast
      apply Finset.sum_le_sum
      intro j _
      split_ifs with hcond
      · exact_mod_cast (boxSet_mass_bounds cert hval hn hk hmblo j).1
      · norm_num
    calc (gridPLo cert : ℝ) ≤ (∑ j ∈ aboveFinset, μ (boxSet cert j)).toReal := hsummass
      _ = (μ (⋃ j ∈ aboveFinset, boxSet cert j)).toReal := by rw [heq]
      _ ≤ (μ (eventSet cert w)).toReal := ENNReal.toReal_mono (measure_ne_top _ _) hmono
      _ = μ.real (eventSet cert w) := rfl
  -- Upper bound.
  have hupper : μ.real (eventSet cert w) ≤ (cert.pHi : ℝ) := by
    have hle1 : μ.real (eventSet cert w) ≤ 1 := by
      have hm1 : μ (eventSet cert w) ≤ 1 := by
        rw [← measure_univ (μ := μ)]
        exact measure_mono (Set.subset_univ _)
      calc μ.real (eventSet cert w) ≤ (1 : ℝ≥0∞).toReal :=
            ENNReal.toReal_mono (by norm_num) hm1
        _ = 1 := by norm_num
    set notBelowFinset := Finset.univ.filter (fun j : Fin cert.d → Fin cert.m => ¬ boxQHi cert j ≤ cert.q)
      with hnbDef
    have hcover : eventSet cert w ∩ bigWindowSet cert
        ⊆ ⋃ j ∈ notBelowFinset, (eventSet cert w ∩ boxSet cert j) := by
      intro z hz
      obtain ⟨hzevent, hzwin⟩ := hz
      have hzcov := bigWindowSet_subset_iUnion cert hval hzwin
      simp only [Set.mem_iUnion] at hzcov
      obtain ⟨j, hzj⟩ := hzcov
      have hqb := boxQ_bounds_pointwise cert hval hw0 j z hzj w hw
      have hjmem : j ∈ notBelowFinset := by
        simp only [hnbDef, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hcon
        have hle : ∑ i, w i * (z i) ^ 2 ≤ (cert.q : ℝ) := hqb.2.trans (by exact_mod_cast hcon)
        exact absurd hzevent (not_lt.mpr hle)
      simp only [Set.mem_iUnion]
      exact ⟨j, hjmem, hzevent, hzj⟩
    have hnb_measurable : ∀ j ∈ notBelowFinset, MeasurableSet (eventSet cert w ∩ boxSet cert j) :=
      fun j _ => hevmeas.inter (boxSet_measurableSet cert j)
    have hnb_disjoint : (notBelowFinset : Set (Fin cert.d → Fin cert.m)).PairwiseDisjoint
        (fun j => eventSet cert w ∩ boxSet cert j) :=
      fun j _ j' _ hne => (boxSet_disjoint cert hval hne).mono Set.inter_subset_right
        Set.inter_subset_right
    have heqnb := measure_biUnion_finset (μ := μ) hnb_disjoint hnb_measurable
    have hmono2 : μ (eventSet cert w ∩ bigWindowSet cert)
        ≤ μ (⋃ j ∈ notBelowFinset, (eventSet cert w ∩ boxSet cert j)) := measure_mono hcover
    have hsummass2 : (μ (⋃ j ∈ notBelowFinset, (eventSet cert w ∩ boxSet cert j))).toReal
        ≤ gridPHiRaw cert := by
      rw [heqnb, ENNReal.toReal_sum (fun j _ => measure_ne_top μ _)]
      unfold gridPHiRaw
      rw [Finset.sum_filter]
      push_cast
      apply Finset.sum_le_sum
      intro j _
      by_cases hcond : boxQHi cert j ≤ cert.q
      · rw [ite_eq_right (not_not_intro hcond), ite_eq_left hcond]; norm_num
      · rw [ite_eq_left hcond, ite_eq_right hcond]
        have hsub : μ (eventSet cert w ∩ boxSet cert j) ≤ μ (boxSet cert j) :=
          measure_mono Set.inter_subset_right
        calc (μ (eventSet cert w ∩ boxSet cert j)).toReal
            ≤ (μ (boxSet cert j)).toReal := ENNReal.toReal_mono (measure_ne_top _ _) hsub
          _ ≤ (boxMassHi cert j : ℝ) := (boxSet_mass_bounds cert hval hn hk hmblo j).2
    have hbigwindow_ge : ((windowMassLo cert : ℝ)) ^ cert.d ≤ (μ (bigWindowSet cert)).toReal := by
      have hpi : μ (bigWindowSet cert) = ∏ _i : Fin cert.d, gaussianReal 0 1 (Set.Ioc (cutSeq cert 0) (cutSeq cert cert.m)) :=
        Measure.pi_pi _ _
      have hreal : (μ (bigWindowSet cert)).toReal
          = ∏ _i : Fin cert.d, (gaussianReal 0 1).real (Set.Ioc (cutSeq cert 0) (cutSeq cert cert.m)) := by
        unfold MeasureTheory.Measure.real
        rw [hpi, ENNReal.toReal_prod]
      rw [hreal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hwlnn : (0:ℝ) ≤ (windowMassLo cert : ℝ) := by
        exact_mod_cast Finset.sum_nonneg (fun i _ => hmblo i)
      exact pow_le_pow_left₀ hwlnn (window_mass_ge cert hval hn hk) cert.d
    have hcompl : (μ (bigWindowSet cert)ᶜ).toReal ≤ omittedBound cert := by
      have hcompl_eq : μ (bigWindowSet cert)ᶜ = 1 - μ (bigWindowSet cert) := by
        rw [measure_compl (bigWindowSet_measurableSet cert) (measure_ne_top _ _), measure_univ]
      rw [hcompl_eq]
      have hle1' : μ (bigWindowSet cert) ≤ 1 := by
        rw [← measure_univ (μ := μ)]; exact measure_mono (Set.subset_univ _)
      rw [ENNReal.toReal_sub_of_le hle1' (by norm_num)]
      unfold omittedBound
      have := hbigwindow_ge
      simp only [ENNReal.toReal_one] at *
      push_cast
      linarith
    have hsplit : μ (eventSet cert w) ≤ μ (eventSet cert w ∩ bigWindowSet cert) + μ (bigWindowSet cert)ᶜ := by
      calc μ (eventSet cert w)
          ≤ μ ((eventSet cert w ∩ bigWindowSet cert) ∪ (bigWindowSet cert)ᶜ) := by
            apply measure_mono
            intro z hz
            by_cases hzw : z ∈ bigWindowSet cert
            · exact Or.inl ⟨hz, hzw⟩
            · exact Or.inr hzw
        _ ≤ _ := measure_union_le _ _
    have hraw : μ.real (eventSet cert w) ≤ gridPHiRaw cert + omittedBound cert := by
      calc μ.real (eventSet cert w) ≤ (μ (eventSet cert w ∩ bigWindowSet cert)).toReal
            + (μ (bigWindowSet cert)ᶜ).toReal := by
            have hmono3 := ENNReal.toReal_mono (a := μ (eventSet cert w))
              (b := μ (eventSet cert w ∩ bigWindowSet cert) + μ (bigWindowSet cert)ᶜ)
              (by finiteness) hsplit
            rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hmono3
        _ ≤ ((μ (⋃ j ∈ notBelowFinset, (eventSet cert w ∩ boxSet cert j))).toReal) + omittedBound cert :=
            add_le_add (ENNReal.toReal_mono (measure_ne_top _ _) hmono2) hcompl
        _ ≤ gridPHiRaw cert + omittedBound cert := by linarith [hsummass2]
    have hminbound : μ.real (eventSet cert w) ≤ (gridPHi cert : ℝ) := by
      unfold gridPHi
      push_cast
      exact le_min hle1 hraw
    calc μ.real (eventSet cert w) ≤ (gridPHi cert : ℝ) := hminbound
      _ ≤ (cert.pHi : ℝ) := by exact_mod_cast hpHi
  exact ⟨(by exact_mod_cast hpLo : (cert.pLo : ℝ) ≤ (gridPLo cert : ℝ)).trans hlower, hupper⟩

/-! ## Worked example -/

/-- **A concrete `d = 2`, unweighted (`λ = 1`) certificate**, `q = 1`, shared grid `(-4, 4]`
split into `8` unit cells: `verify` accepts `0 ≤ P(Z₁² + Z₂² > 1) ≤ 1` (the true value is
`exp(-1/2) ≈ 0.6065`; this coarse an 8-cell grid does not certify a tight bracket — a real
application would use a much finer partition, matching design item 8's intent to combine
this checker with a genuinely fine grid). -/
example :
    (BoxTailCertificate.mk 2 1 (fun _ => 1) (fun _ => 1) 8
        ![(-4:ℚ), -3, -2, -1, 0, 1, 2, 3, 4] 4 (fun _ => 10) 0 1).verify = true := by
  unfold BoxTailCertificate.verify
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hcut : ∀ j : Fin 9,
      (![(-4:ℚ), -3, -2, -1, 0, 1, 2, 3, 4] j) = (j.val : ℚ) - 4 := by
    intro j; fin_cases j <;> norm_num
  have hcell : ∀ i : Fin 8,
      0 ≤ (cellMassBounds
            { d := 2, q := 1, weightLo := fun _ => 1, weightHi := fun _ => 1, m := 8,
              cutPts := ![(-4:ℚ), -3, -2, -1, 0, 1, 2, 3, 4], k := 4,
              expOrders := fun _ => 10, pLo := 0, pHi := 1 } i).1
        ∧ (cellMassBounds
            { d := 2, q := 1, weightLo := fun _ => 1, weightHi := fun _ => 1, m := 8,
              cutPts := ![(-4:ℚ), -3, -2, -1, 0, 1, 2, 3, 4], k := 4,
              expOrders := fun _ => 10, pLo := 0, pHi := 1 } i).2 ≤ 1 := by
    intro i
    fin_cases i <;>
      norm_num [cellMassBounds, cellLo, cellHi, hcut, densityBoundsOnInterval,
        densityQBounds, expNegRatBounds, expRatBoundsUnit, expTaylorSum, invSqrtTwoPiLo,
        invSqrtTwoPiHi, Finset.sum_range_succ]
  refine ⟨⟨⟨⟨⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩, hcell⟩, ?_⟩, ?_⟩, ?_⟩
  · intro i; fin_cases i <;> norm_num [cellLo, cellHi, hcut]
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num [cellLo, cellHi, hcut, densityQBounds]
  · intro i; fin_cases i <;> norm_num
  · refine Finset.sum_nonneg (fun j _ => ?_)
    split_ifs
    · exact Finset.prod_nonneg (fun i _ => (hcell (j i)).1)
    · exact le_rfl
  · unfold gridPHi
    exact min_le_left 1 _

end SteinGate
