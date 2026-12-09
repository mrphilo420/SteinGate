/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The active-grid fiber-volume bridge (Galerkin/Nystrom, numerical layer 6A prerequisite)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12, numerical
certification layer. `CvMGalerkinExactMatrix.lean`'s charpoly-transfer fact is honest about
`B_K`'s eigenvalues but was silent on `w_a` itself: an external generator's rational
reconstruction of the weights was never *connected in Lean* to `cvmGalerkinWeight`. This
file closes exactly that gap — the genuine prerequisite, not a cleanup — by computing the
grid-cell fiber volumes exactly.

## Route

For `m = 4^K > 0`, restrict attention to the **active grid** `CvMGalerkinActiveIndex d m :=
Corner d × (Fin d → Fin m)` (coordinates strictly below `m`), rather than `fixedNet d m`'s
own `Fin (m+1)`-indexed coordinates (which include one boundary code per axis). The bridge:

1. **Per-coordinate fiber identification.** `{x : Set.Icc 0 1 | ⌊x·m⌋₊ = r}`'s image under
   the coercion `Set.Icc 0 1 → ℝ` is exactly `Set.Ico (r/m) ((r+1)/m)` for `r < m`
   (`coordinateFiber_active_eq_Ico`), and exactly `{1}` for `r = m`
   (`coordinateFiber_boundary_eq_singleton`) — pure interval algebra, `Nat.floor_eq_iff`.
2. **Per-coordinate volume**, via the subtype-to-ambient bridge `volume_image_subtype_coe`
   (`Set.Icc 0 1`'s own `Subtype.measureSpace` instance is `Measure.comap Subtype.val
   volume`, registered globally via `unitInterval`) composed with `Real.volume_Ico` /
   `Real.volume_singleton`: `1/m` on the active branch (`volume_coordinateFiber_active`),
   `0` on the boundary branch (`volume_coordinateFiber_boundary`).
3. **The full fiber as a literal product set** `{c} ×ˢ (Set.univ.pi (fun k => ...))`
   (`fixedRound_fiber_eq_prod`), decoupled via `Measure.prod_prod` (the corner factor) and
   `MeasureTheory.volume_pi_pi` (the `d` coordinate factors) — `cvmIndexMeasure d =
   (cornerMeasure d).prod volume` unfolds by `rfl`, `CvMIndex d`'s `def`-transparency
   handled throughout via `show`/`congrArg` rather than `rw` (which fails on the
   `CvMIndex`/raw-product `DecidableEq`-instance diamond this codebase's `CvMIndex`
   registration creates — see the note in `cvmGalerkinQuadratic_eq_active_sum`'s proof).
4. **The constant active weight** `cvmGalerkinWeight_eq_active_constant`: `w_{d,m} =
   1/(2^d·m^d)` for every active cell, and **the vanishing boundary weight**
   `cvmGalerkinWeight_eq_zero_of_boundary`: `w = 0` whenever any coordinate hits the
   boundary code `m`.
5. **The reindexing capstone** `cvmGalerkinQuadratic_eq_active_sum`: `Q_{d,K}` (Phase 1's
   `cvmGalerkinQuadratic`, defined as a sum over `fixedNet d (4^K)`'s `Fin(m+1)`-indexed
   points) equals `w_{d,m} · Σ_{(c,r) ∈ active grid} G(activeGridPoint m c r)²` exactly —
   via `Finset.sum_bij` (avoiding `Finset.sum_image`'s `DecidableEq`-diamond entirely,
   since `Finset.sum_bij`'s membership side-conditions are `Prop`-valued and therefore
   immune to which `DecidableEq (CvMIndex d)` term was used to build a `Finset.image`),
   `Fintype.sum_prod_type` to split the corner/coordinate sum, and `Finset.sum_subset` to
   drop the (now-known-zero) boundary terms of the `Fin(m+1)`-indexed inner sum before
   reindexing the survivors along the injective embedding `Fin m ↪ Fin (m+1)`
   (`Fin.castSucc`).

Consequently: `B_K = w_{d,m} · C_K` on the active grid — genuinely no square roots, no
singular weights, and (combined with `CvMGalerkinExactMatrix.lean`'s charpoly-transfer,
which already needed no positivity hypothesis) a single constant scalar multiplying the
exactly-rational active covariance matrix `C_K`.

## What this closes

* `CvMGalerkinActiveIndex`, `activeGridPoint` — the active grid and its embedding into
  `CvMIndex d`.
* `coordinateFiber_active_eq_Ico`, `coordinateFiber_boundary_eq_singleton`,
  `volume_coordinateFiber_active`, `volume_coordinateFiber_boundary` — the per-coordinate
  fiber identification and volume.
* `fixedRound_fiber_eq_prod` — the product-set decoupling, using
  `cornerMeasure_singleton` from `CvMCornerMeasureFubini.lean`.
* **`cvmGalerkinWeight_eq_active_constant`**, **`cvmGalerkinWeight_eq_zero_of_boundary`** —
  the exact weight formula.
* **`cvmGalerkinQuadratic_eq_active_sum`** — **the headline**: `Q_{d,K} = w_{d,m}·Σ_{(c,r)}
  G(activeGridPoint m c r)²`, connecting Phase 1's `cvmGalerkinQuadratic` to the active
  grid a numerical generator will actually enumerate.

## What remains open

`CvMGalerkinRationalMatrix.lean` (the exact `ℚ`-valued covariance `cvmCovRat` and the
explicit mixed-radix `CvMGalerkinActiveIndex d m ≃ Fin (2^d·m^d)` encoding) is the next
file, not started here.
-/
import Mathlib
import SteinGate.CvM.CvMGalerkinFiniteRank
import SteinGate.CvM.CvMCornerMeasureFubini
import SteinGate.CvM.CvMEigenTensorGeneralD

namespace SteinGate

open MeasureTheory ProbabilityTheory Filter SteinGate
open scoped ENNReal

variable {d : ℕ}

/-- **The active (interior) grid index**: a corner together with `d` coordinate codes each
strictly below `m`, avoiding the boundary codes `Fin (m+1)` uses. -/
abbrev CvMGalerkinActiveIndex (d m : ℕ) := Corner d × (Fin d → Fin m)

/-- Embed an active index into `CvMIndex d`, via `Fin.castSucc : Fin m → Fin (m+1)`. -/
noncomputable def activeGridPoint (m : ℕ) (c : Corner d) (r : Fin d → Fin m) : CvMIndex d :=
  (c, fixedGridPoint m (fun k => (r k).castSucc))

theorem activeGridPoint_corner (m : ℕ) (c : Corner d) (r : Fin d → Fin m) :
    (activeGridPoint m c r).1 = c := rfl

theorem activeGridPoint_pt (m : ℕ) (c : Corner d) (r : Fin d → Fin m) (k : Fin d) :
    (activeGridPoint m c r).pt k = ((r k : ℕ) : ℝ) / m := by
  unfold activeGridPoint CvMIndex.pt fixedGridPoint
  simp

/-- Per-coordinate active fiber, expressed as the ambient real interval `[r/m, (r+1)/m)`. -/
theorem coordinateFiber_active_eq_Ico (m : ℕ) (hm : 0 < m) (r : ℕ) (hr : r < m) :
    ((↑) : (Set.Icc (0:ℝ) 1) → ℝ) '' {x : Set.Icc (0:ℝ) 1 | ⌊(x:ℝ) * m⌋₊ = r}
      = Set.Ico ((r:ℝ)/m) ((r+1:ℝ)/m) := by
  have hm' : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ico]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx01 := x.2
    constructor
    · rw [div_le_iff₀ hm']
      have := Nat.floor_le (mul_nonneg hx01.1 (by positivity) : (0:ℝ) ≤ (x:ℝ)*m)
      rw [hx] at this
      linarith
    · rw [lt_div_iff₀ hm']
      have := Nat.lt_floor_add_one ((x:ℝ)*m)
      rw [hx] at this
      linarith
  · rintro ⟨h1, h2⟩
    have hy0 : (0:ℝ) ≤ y := by
      rw [div_le_iff₀ hm'] at h1
      nlinarith [(show (0:ℝ) ≤ (r:ℝ) by positivity)]
    have hy1 : y ≤ 1 := by
      rw [lt_div_iff₀ hm'] at h2
      have hrm : (r:ℝ) + 1 ≤ m := by exact_mod_cast hr
      nlinarith
    refine ⟨⟨y, hy0, hy1⟩, ?_, rfl⟩
    apply (Nat.floor_eq_iff (by positivity)).mpr
    rw [div_le_iff₀ hm'] at h1
    rw [lt_div_iff₀ hm'] at h2
    constructor <;> linarith

/-- Per-coordinate boundary fiber: exactly the single point `{1}`. -/
theorem coordinateFiber_boundary_eq_singleton (m : ℕ) (hm : 0 < m) :
    ((↑) : (Set.Icc (0:ℝ) 1) → ℝ) '' {x : Set.Icc (0:ℝ) 1 | ⌊(x:ℝ) * m⌋₊ = m}
      = {(1:ℝ)} := by
  have hm' : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx01 := x.2
    have hle : (m:ℝ) ≤ (x:ℝ) * m := by
      have := Nat.floor_le (mul_nonneg hx01.1 (by positivity) : (0:ℝ) ≤ (x:ℝ)*m)
      rw [hx] at this; linarith
    have : (1:ℝ) ≤ (x:ℝ) := by
      by_contra hcon
      push Not at hcon
      nlinarith
    linarith [hx01.2]
  · rintro rfl
    refine ⟨⟨1, by norm_num⟩, ?_, rfl⟩
    show ⌊(1:ℝ) * m⌋₊ = m
    rw [one_mul, Nat.floor_natCast]

theorem volume_coordinateFiber_active (m : ℕ) (hm : 0 < m) (r : ℕ) (hr : r < m) :
    volume {x : Set.Icc (0:ℝ) 1 | ⌊(x:ℝ) * m⌋₊ = r} = ENNReal.ofReal (1 / m) := by
  rw [← volume_image_subtype_coe measurableSet_Icc, coordinateFiber_active_eq_Ico m hm r hr,
    Real.volume_Ico]
  congr 1
  have hm' : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  field_simp
  ring

theorem volume_coordinateFiber_boundary (m : ℕ) (hm : 0 < m) :
    volume {x : Set.Icc (0:ℝ) 1 | ⌊(x:ℝ) * m⌋₊ = m} = 0 := by
  rw [← volume_image_subtype_coe measurableSet_Icc, coordinateFiber_boundary_eq_singleton m hm]
  exact Real.volume_singleton

theorem fixedRound_fiber_eq_prod (m : ℕ) (hm : 0 < m) (c : Corner d) (r : Fin d → Fin m) :
    {j : CvMIndex d | fixedRound m j = activeGridPoint m c r}
      = ({c} : Set (Corner d)) ×ˢ
          (Set.univ.pi (fun k : Fin d => {x : Set.Icc (0:ℝ) 1 | ⌊(x:ℝ) * m⌋₊ = (r k : ℕ)})) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  ext j
  simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
    forall_true_left]
  constructor
  · intro hj
    have h1 : (fixedRound m j).1 = c := by rw [hj]; rfl
    rw [fixedRound_corner] at h1
    refine ⟨h1, fun k _ => ?_⟩
    have h2 : (fixedRound m j).pt k = (activeGridPoint m c r).pt k := by rw [hj]
    rw [fixedRound_pt, activeGridPoint_pt] at h2
    simp only [Set.mem_ofPred_eq]
    field_simp at h2
    exact_mod_cast h2
  · rintro ⟨h1, h2⟩
    apply Prod.ext
    · rw [fixedRound_corner]; exact h1
    · funext k
      have hk := h2 k (Set.mem_univ k)
      simp only [Set.mem_ofPred_eq] at hk
      have hk' : ⌊j.pt k * (m : ℝ)⌋₊ = (r k : ℕ) := hk
      show (fixedRound m j).2 k = (activeGridPoint m c r).2 k
      have heq : (fixedRound m j).pt k = (activeGridPoint m c r).pt k := by
        rw [fixedRound_pt, activeGridPoint_pt, hk']
      exact Subtype.ext heq

/-- **The constant active weight.** Every active cell carries exactly the same weight
`w_{d,m} = 1/(2^d·m^d)`. -/
theorem cvmGalerkinWeight_eq_active_constant (m : ℕ) (hm : 0 < m) (c : Corner d)
    (r : Fin d → Fin m) :
    (cvmIndexMeasure d).real {j : CvMIndex d | fixedRound m j = activeGridPoint m c r}
      = 1 / (2 ^ d * (m : ℝ) ^ d) := by
  have hset := fixedRound_fiber_eq_prod (d := d) m hm c r
  have step1 : (cvmIndexMeasure d).real
      {j : CvMIndex d | fixedRound m j = activeGridPoint m c r}
      = (cvmIndexMeasure d).real
          (({c} : Set (Corner d)) ×ˢ
            (Set.univ.pi (fun k : Fin d => {x : Set.Icc (0:ℝ) 1 | ⌊(x:ℝ) * m⌋₊ = (r k : ℕ)}))) :=
    congrArg (cvmIndexMeasure d).real hset
  rw [step1]
  show ((cornerMeasure d).prod volume :
      Measure (Corner d × (Fin d → Set.Icc (0:ℝ) 1))).real
      (({c} : Set (Corner d)) ×ˢ
        (Set.univ.pi (fun k : Fin d => {x : Set.Icc (0:ℝ) 1 | ⌊(x:ℝ) * m⌋₊ = (r k : ℕ)})))
      = 1 / (2 ^ d * (m : ℝ) ^ d)
  unfold Measure.real
  rw [Measure.prod_prod, cornerMeasure_singleton, volume_pi_pi]
  have hterm : ∀ k : Fin d,
      volume {x : Set.Icc (0:ℝ) 1 | ⌊(x:ℝ) * m⌋₊ = ((r k : ℕ))} = ENNReal.ofReal (1 / m) :=
    fun k => volume_coordinateFiber_active m hm (r k) (r k).isLt
  simp_rw [hterm]
  rw [Finset.prod_const, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  have h2 : ((2 : ℝ≥0∞).toReal) = 2 := by norm_num
  rw [h2]
  ring

/-- **The vanishing boundary weight.** Any cell with a boundary coordinate code carries
zero weight. -/
theorem cvmGalerkinWeight_eq_zero_of_boundary (m : ℕ) (hm : 0 < m) (c : Corner d)
    (b : Fin d → Fin (m + 1)) (k₀ : Fin d) (hk₀ : (b k₀ : ℕ) = m) :
    (cvmIndexMeasure d).real {j : CvMIndex d | fixedRound m j = (c, fixedGridPoint m b)} = 0 := by
  have hset : {j : CvMIndex d | fixedRound m j = (c, fixedGridPoint m b)}
      = ({c} : Set (Corner d)) ×ˢ
          (Set.univ.pi (fun k : Fin d => {x : Set.Icc (0:ℝ) 1 | ⌊(x:ℝ) * m⌋₊ = (b k : ℕ)})) := by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    constructor
    · intro hj
      have h1 : (fixedRound m j).1 = c := by rw [hj]
      rw [fixedRound_corner] at h1
      refine ⟨h1, fun k _ => ?_⟩
      have h2 : (fixedRound m j).pt k = CvMIndex.pt ((c, fixedGridPoint m b) : CvMIndex d) k := by
        rw [hj]
      rw [fixedRound_pt] at h2
      have h2' : (⌊j.pt k * (m:ℝ)⌋₊ : ℝ) / m = ((b k : ℕ) : ℝ) / m := by
        rw [h2]; unfold CvMIndex.pt fixedGridPoint; simp
      simp only [Set.mem_ofPred_eq]
      field_simp at h2'
      exact_mod_cast h2'
    · rintro ⟨h1, h2⟩
      apply Prod.ext
      · rw [fixedRound_corner]; exact h1
      · funext k
        have hk := h2 k (Set.mem_univ k)
        simp only [Set.mem_ofPred_eq] at hk
        have hk' : ⌊j.pt k * (m : ℝ)⌋₊ = (b k : ℕ) := hk
        show (fixedRound m j).2 k = ((c, fixedGridPoint m b) : CvMIndex d).2 k
        have heq : (fixedRound m j).pt k = CvMIndex.pt ((c, fixedGridPoint m b) : CvMIndex d) k := by
          rw [fixedRound_pt, hk']
          unfold CvMIndex.pt fixedGridPoint
          simp
        exact Subtype.ext heq
  have step1 : (cvmIndexMeasure d).real {j : CvMIndex d | fixedRound m j = (c, fixedGridPoint m b)}
      = (cvmIndexMeasure d).real
          (({c} : Set (Corner d)) ×ˢ
            (Set.univ.pi (fun k : Fin d => {x : Set.Icc (0:ℝ) 1 | ⌊(x:ℝ) * m⌋₊ = (b k : ℕ)}))) :=
    congrArg (cvmIndexMeasure d).real hset
  rw [step1]
  show ((cornerMeasure d).prod volume :
      Measure (Corner d × (Fin d → Set.Icc (0:ℝ) 1))).real
      (({c} : Set (Corner d)) ×ˢ
        (Set.univ.pi (fun k : Fin d => {x : Set.Icc (0:ℝ) 1 | ⌊(x:ℝ) * m⌋₊ = (b k : ℕ)})))
      = 0
  unfold Measure.real
  rw [Measure.prod_prod, volume_pi_pi]
  have hzero : volume {x : Set.Icc (0:ℝ) 1 | ⌊(x:ℝ) * m⌋₊ = ((b k₀ : ℕ))} = 0 := by
    rw [hk₀]; exact volume_coordinateFiber_boundary m hm
  rw [Finset.prod_eq_zero (Finset.mem_univ k₀) hzero]
  simp

theorem fixedGridPoint_injective (m : ℕ) (hm : 0 < m) :
    Function.Injective (fun b : Fin d → Fin (m + 1) => fixedGridPoint m b) := by
  intro b b' hbb'
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  funext k
  have h1 : (fixedGridPoint m b k : ℝ) = (fixedGridPoint m b' k : ℝ) :=
    congrArg Subtype.val (congrFun hbb' k)
  unfold fixedGridPoint at h1
  simp only at h1
  have h2 : ((b k : ℕ) : ℝ) = ((b' k : ℕ) : ℝ) := by field_simp at h1; exact h1
  have h3 : (b k : ℕ) = (b' k : ℕ) := by exact_mod_cast h2
  exact Fin.ext h3

theorem cornerFixedGridPoint_injective (m : ℕ) (hm : 0 < m) :
    Function.Injective
      (fun p : Corner d × (Fin d → Fin (m + 1)) => (p.1, fixedGridPoint m p.2)) := by
  intro p p' hpp'
  simp only [Prod.mk.injEq] at hpp'
  obtain ⟨h1, h2⟩ := hpp'
  exact Prod.ext h1 (fixedGridPoint_injective m hm h2)

theorem activeEmbed_injective (m : ℕ) :
    Function.Injective (fun r : Fin d → Fin m => (fun k => (r k).castSucc)) := by
  intro r r' hrr'
  funext k
  have := congrFun hrr' k
  exact Fin.castSucc_injective m this

theorem activeGridPoint_eq_fixedGridPoint (m : ℕ) (c : Corner d) (r : Fin d → Fin m) :
    activeGridPoint m c r = (c, fixedGridPoint m (fun k => (r k).castSucc)) := rfl

/-- **The finite-rank quadratic functional restricted to the active grid.** `Q_{d,K}` is
exactly `w_{d,m} · Σ_{(c,r)} G(activeGridPoint m c r)²` for `m = 4^K`, with the single
constant weight `w_{d,m} = 1/(2^d m^d)` — no boundary terms, no square roots.

The reindexing uses `Finset.sum_bij` rather than `Finset.sum_image` to go from
`fixedNet d m` to `Corner d × (Fin d → Fin (m+1))`: `fixedNet d m`'s `DecidableEq (CvMIndex
d)` instance (`Classical.decEq`, registered specifically for the `CvMIndex` `def`) is not
the *same term* as the `DecidableEq` instance Lean derives fresh for the unfolded product
type `Corner d × (Fin d → Set.Icc 0 1)` — merely propositionally equal, not definitionally,
via `Subsingleton (DecidableEq _)`. `Finset.sum_image`'s statement bakes a `Finset.image`
computation (hence a specific `DecidableEq` term) into both sides, so `rw`/`rfl` reject the
mismatch outright. `Finset.sum_bij`'s side conditions are `Prop`-valued membership facts
instead, so the instance choice is irrelevant to them. -/
theorem cvmGalerkinQuadratic_eq_active_sum (K : ℕ) (G : CvMIndex d → ℝ) :
    cvmGalerkinQuadratic (cvmIndexMeasure d) K G
      = (1 / (2 ^ d * ((4 : ℝ) ^ K) ^ d)) *
          ∑ p : Corner d × (Fin d → Fin (4 ^ K)), G (activeGridPoint (4 ^ K) p.1 p.2) ^ 2 := by
  set m := 4 ^ K with hmdef
  have hm : 0 < m := by rw [hmdef]; positivity
  have step0 : cvmGalerkinQuadratic (cvmIndexMeasure d) K G
      = ∑ a ∈ fixedNet d m, cvmGalerkinWeight (cvmIndexMeasure d) K a * G a ^ 2 := by
    unfold cvmGalerkinQuadratic
    exact Finset.sum_coe_sort (fixedNet d m)
      (fun a => cvmGalerkinWeight (cvmIndexMeasure d) K a * G a ^ 2)
  rw [step0]
  have step2 : ∑ p : Corner d × (Fin d → Fin (m + 1)),
      cvmGalerkinWeight (cvmIndexMeasure d) K (p.1, fixedGridPoint m p.2) *
        G (p.1, fixedGridPoint m p.2) ^ 2
      = ∑ a ∈ fixedNet d m, cvmGalerkinWeight (cvmIndexMeasure d) K a * G a ^ 2 := by
    refine Finset.sum_bij
      (i := fun p (_ : p ∈ (Finset.univ : Finset (Corner d × (Fin d → Fin (m+1)))))
        => (p.1, fixedGridPoint m p.2)) ?_ ?_ ?_ ?_
    · intro p _
      unfold fixedNet
      exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
    · intro p1 _ p2 _ h
      exact cornerFixedGridPoint_injective m hm h
    · intro b hb
      unfold fixedNet at hb
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hb
      exact ⟨p, Finset.mem_univ p, hp⟩
    · intro p _
      rfl
  rw [← step2, Fintype.sum_prod_type]
  have hinner : ∀ c : Corner d,
      ∑ b : Fin d → Fin (m + 1), cvmGalerkinWeight (cvmIndexMeasure d) K (c, fixedGridPoint m b) *
          G (c, fixedGridPoint m b) ^ 2
      = (1 / (2 ^ d * (m : ℝ) ^ d)) * ∑ r : Fin d → Fin m, G (activeGridPoint m c r) ^ 2 := by
    intro c
    set F : (Fin d → Fin (m + 1)) → ℝ :=
      fun b => cvmGalerkinWeight (cvmIndexMeasure d) K (c, fixedGridPoint m b) *
          G (c, fixedGridPoint m b) ^ 2 with hFdef
    set ActiveSet : Finset (Fin d → Fin (m + 1)) :=
      (Finset.univ : Finset (Fin d → Fin m)).image (fun r k => (r k).castSucc) with hActiveDef
    have hsubset : ActiveSet ⊆ (Finset.univ : Finset (Fin d → Fin (m + 1))) := Finset.subset_univ _
    have hzero_outside :
        ∀ b ∈ (Finset.univ : Finset (Fin d → Fin (m + 1))), b ∉ ActiveSet → F b = 0 := by
      intro b _ hbnotin
      have hexists : ∃ k₀ : Fin d, (b k₀ : ℕ) = m := by
        by_contra hcon
        push Not at hcon
        apply hbnotin
        rw [hActiveDef, Finset.mem_image]
        refine ⟨fun k => ⟨(b k : ℕ), lt_of_le_of_ne (Nat.lt_succ_iff.mp (b k).isLt) (hcon k)⟩,
          Finset.mem_univ _, ?_⟩
        funext k
        exact Fin.ext rfl
      obtain ⟨k₀, hk₀⟩ := hexists
      rw [hFdef]
      simp only
      rw [show cvmGalerkinWeight (cvmIndexMeasure d) K (c, fixedGridPoint m b)
          = (cvmIndexMeasure d).real {j : CvMIndex d | fixedRound m j = (c, fixedGridPoint m b)}
          from rfl,
        cvmGalerkinWeight_eq_zero_of_boundary m hm c b k₀ hk₀]
      ring
    have hstep : ∑ b : Fin d → Fin (m + 1), F b = ∑ b ∈ ActiveSet, F b :=
      (Finset.sum_subset hsubset hzero_outside).symm
    rw [show (∑ b : Fin d → Fin (m + 1), F b) = ∑ b ∈ (Finset.univ : Finset (Fin d → Fin (m+1))), F b
      from rfl, hstep, hActiveDef]
    rw [Finset.sum_image (fun r _ r' _ h => activeEmbed_injective m h)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [hFdef]
    simp only
    rw [← activeGridPoint_eq_fixedGridPoint,
      show cvmGalerkinWeight (cvmIndexMeasure d) K (activeGridPoint m c r)
        = (cvmIndexMeasure d).real {j : CvMIndex d | fixedRound m j = activeGridPoint m c r}
        from rfl,
      cvmGalerkinWeight_eq_active_constant m hm c r]
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  conv_rhs => rw [Fintype.sum_prod_type]
  congr 2
  rw [hmdef]
  push_cast
  ring

end SteinGate
