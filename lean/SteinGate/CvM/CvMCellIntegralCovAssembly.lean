/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The `cvmIndexMeasure d` fiber-bridge and the closed-form `CvMCov` double-cell integral (item 12.22c3)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12.22c3.

**What this closes.** `CvMCellIntegralCrossPair.lean` supplied the generic `d`-axis Fubini
product assembly and the per-axis closed forms of `crossFactorPair`'s four branches and
`cornerCdf1`. `CvMStepHaarCovarianceIntegral.lean` identified the step-basis covariance
`⟪cvmCovOperator μ e_a, e_b⟫` as the double-cell integral `∫_{S_b}∫_{S_a} CvMCov y x dμ dμ`.
This file bridges the two: on the active grid (`activeGridPoint m c r`), the double-cell
integral of `CvMCov` factors — via `cvmIndexMeasure d = (cornerMeasure d).prod volume` and
`fixedRound_fiber_eq_prod` — into `(1/4^d)` times a per-axis product of the closed forms
`CvMCellIntegralCrossPair.lean` already supplies, giving a single exact closed-form
expression for the step-basis covariance matrix entry on the active grid.

## The bridge

The fiber `S_{m,a} = {j : CvMIndex d | fixedRound m j = activeGridPoint m cA rA}` is, by
`fixedRound_fiber_eq_prod`, the product set `{cA} ×ˢ T_a` with
`T_a = ∏_k {x ∈ Set.Icc 0 1 | ⌊(x:ℝ)·m⌋ = (rA k : ℕ)}`. Under `cvmIndexMeasure d =
(cornerMeasure d).prod volume`, an integral over `{cA} ×ˢ T_a` of a function that does not
depend on the corner coordinate decouples — via `Measure.prod_restrict` + `integral_prod` +
`integral_singleton` — to `(cornerMeasure d).real {cA} · (∫ x in T_a, F x ∂volume)`, and
`cornerMeasure_singleton` makes the corner factor `(2^d)⁻¹`. Applying this to the outer
fiber `S_b` as well gives the overall `(2^d)⁻² = (1/4^d)` factor.

The remaining volume integral over `T_a × T_b` of a `Fin d`-product `∏_k g k (x k) (y k)`
factors, via `integral_fintype_prod_volume_eq_prod` applied once per coordinate direction,
into a per-axis product of double-cell integrals over the coordinate fibers
`{x : Set.Icc 0 1 | ⌊(x:ℝ)·m⌋ = r}`. Each such coordinate-fiber double integral is then
bridged to `ℝ` via `measurePreserving_coe` (`volume` on `Set.Icc 0 1` is the `comap` of
`volume` under coercion, and the image of the fiber is `Set.Ico (r/m) ((r+1)/m)`), and finally
reconciled to `cellInterval m r = Set.Ioc (r/m) ((r+1)/m)` (the two intervals differ by the
measure-zero set `{r/m, (r+1)/m}`), yielding exactly the per-axis double cell integral that
`crossPairProb_doubleCellIntegral_eq_prod` and `cornerCdf_doubleCellIntegral_eq_prod` evaluate.

## Roadmap

* `cvmIndexMeasure_eq_prod` — unfold `cvmIndexMeasure d = (cornerMeasure d).prod volume` — ✔
* `cornerMeasure_real_singleton` — `(cornerMeasure d).real {c} = (2^d : ℝ)⁻¹` — ✔
* `coordFiber_setIntegral_eq_cellInterval` — single-coordinate subtype-fiber set integral
  equals the `cellInterval m i` `ℝ` set integral — ✔
* `doubleFiber_integral_eq_doubleVolume_integral` — the master single-fiber decoupling,
  turning an integral over `S_{m,a}` under `cvmIndexMeasure d` into `(2^d)⁻¹` times a
  `volume` integral over the coordinate fiber `T_a` — ✔
* `subtypePi_cellDoubleIntegral_eq_prod_cellIntegral` — the `d`-axis Fubini product assembly
  on the subtype fibers, bridged to per-axis `cellInterval` double cell integrals — ✔
* `cellIntegral_crossFactorPair` — unified dispatch over the four boolean branches of
  `crossFactorPair`'s per-axis double cell integral — ✔
* `cellIntegral_cornerCdf1` — unified dispatch over the two boolean branches of
  `cornerCdf1`'s per-axis cell integral — ✔
* `doubleVolume_integral_crossPairProb_eq_prod` — the `crossPairProb` volume double integral
  on the subtype fibers equals the per-axis `cellIntegral_crossFactorPair` product — ✔
* `doubleVolume_integral_cornerCdf_eq_prod` — the `cornerCdf · cornerCdf` volume double
  integral on the subtype fibers equals the per-axis `cellIntegral_cornerCdf1` product — ✔
* **`cvmCovOperator_stepBasis_inner_eq_active_closed_form`** — the headline: the step-basis
  inner product equals `(1/4^d)·[∏_k cellIntegral_crossFactorPair … − (∏_k cellIntegral_cornerCdf1 …)·
  (∏_k cellIntegral_cornerCdf1 …)]` — ✔

## What remains open

The concrete `d=2, J=3` instantiation is supplied by `CvMGalerkinD2K3Certificate.lean`
under the library's `m = 4^K` convention: `(d,K) = (2,3)` gives `m = 64`, `N = 16384`, and
that file supplies the rational `16384×16384` covariance matrix, the `16384×32` head basis
with orthonormality, the residual-trace soundness theorem, and
`cvmCovOperator_stepBasis_inner_d2K3`, the closed form specialized to `d=2, K=3`.
The ledger's "256×256 / 256×32" numbers correspond to `m = 2^J = 8` (`N = 256`), which the
`4^K`-based step-basis API cannot express; that variant is re-scoped as a separate
grid-generalisation item. The generic closed form is complete: the `d`-axis Fubini
product assembly (`CvMCellIntegralCrossPair.lean`) meets the `cvmIndexMeasure d` fiber
formalism, and `cvmCovOperator_stepBasis_inner_eq_active_closed_form` evaluates the step-basis
covariance inner product as `(1/4^d)·[∏_k cellIntegral_crossFactorPair … − (∏_k
cellIntegral_cornerCdf1 …)·(∏_k cellIntegral_cornerCdf1 …)]` on the active grid.
-/
import Mathlib
import SteinGate.CvM.CvMCellIntegralCrossPair
import SteinGate.CvM.CvMStepHaarCovarianceIntegral
import SteinGate.CvM.CvMGalerkinActiveGrid
import SteinGate.CvM.CvMEigenTensorGeneralD
import SteinGate.CvM.CvMIntegralOperatorLp
import SteinGate.CvM.CvMLimitHatJointMeasurable
import SteinGate.CvM.CvMRawQuadraticIdentity

namespace SteinGate

open MeasureTheory Real intervalIntegral
open scoped ENNReal NNReal Classical InnerProductSpace

/-! ## Basic measure-theoretic bridges -/

/-- `cvmIndexMeasure d` unfolds definitionally to `(cornerMeasure d).prod volume`. -/
theorem cvmIndexMeasure_eq_prod (d : ℕ) :
    cvmIndexMeasure d = (cornerMeasure d).prod volume := rfl

/-- The real-valued measure of a corner singleton: `(cornerMeasure d).real {c} = (2^d)⁻¹`
(as a real number). -/
theorem cornerMeasure_real_singleton (d : ℕ) (c : Corner d) :
    (cornerMeasure d).real {c} = (2 ^ d : ℝ)⁻¹ := by
  rw [measureReal_def, cornerMeasure_singleton c, ENNReal.toReal_inv, ENNReal.toReal_pow]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2]

/-- The level-`m` coordinate fiber in the unit interval: `{x : Set.Icc 0 1 | ⌊(x:ℝ)·m⌋ = r}`. -/
def coordFiber (m : ℕ) (r : ℕ) : Set (Set.Icc (0:ℝ) 1) :=
  {x : Set.Icc (0:ℝ) 1 | ⌊(x : ℝ) * m⌋₊ = r}

/-- **The single-coordinate subtype-fiber set integral equals the `cellInterval m i` `ℝ`
set integral.** The image of `coordFiber m (i : ℕ)` under the coercion `Set.Icc 0 1 → ℝ` is
`Set.Ico (i/m) ((i+1)/m)` (`coordinateFiber_active_eq_Ico`); the `ℝ` set integral of `h`
over `Set.Ico a b` agrees with that over `Set.Ioc a b = cellInterval m i` (the two differ by
the measure-zero set `{a}`). -/
theorem coordFiber_setIntegral_eq_cellInterval {m : ℕ} (hm : 0 < m) (i : Fin m)
    (h : ℝ → ℝ) :
    (∫ x in coordFiber m (i : ℕ), h (x : ℝ) ∂volume) =
      ∫ x in cellInterval m i, h x ∂volume := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have himg : ((↑) : Set.Icc (0:ℝ) 1 → ℝ) '' coordFiber m (i : ℕ) =
      Set.Ico ((i : ℝ) / m) (((i : ℝ) + 1) / m) :=
    coordinateFiber_active_eq_Ico m hm (i : ℕ) (i : Fin m).isLt
  have hmp : MeasurePreserving ((↑) : Set.Icc (0:ℝ) 1 → ℝ) volume
      (volume.restrict (Set.Icc (0:ℝ) 1)) := unitInterval.measurePreserving_coe
  have hembed : MeasurableEmbedding ((↑) : Set.Icc (0:ℝ) 1 → ℝ) :=
    unitInterval.measurableEmbedding_coe
  rw [← hmp.setIntegral_image_emb hembed h (coordFiber m (i : ℕ)), himg]
  have hsub : Set.Ico ((i : ℝ) / m) (((i : ℝ) + 1) / m) ⊆ Set.Icc (0:ℝ) 1 := by
    intro y hy
    rw [Set.mem_Ico] at hy
    refine ⟨?_, ?_⟩
    · have h0 : (0 : ℝ) ≤ (i : ℝ) / m := by positivity
      linarith
    · have hle : ((i : ℝ) + 1) / m ≤ 1 := by
        rw [div_le_one hmR]
        exact_mod_cast (Nat.succ_le_iff.mpr (i : Fin m).isLt)
      linarith
  rw [show (volume.restrict (Set.Icc (0:ℝ) 1)).restrict
      (Set.Ico ((i : ℝ) / m) (((i : ℝ) + 1) / m))
      = volume.restrict (Set.Ico ((i : ℝ) / m) (((i : ℝ) + 1) / m)) from
    Measure.restrict_restrict_of_subset hsub]
  have hIoc : cellInterval m i = Set.Ioc ((i : ℝ) / m) (((i : ℝ) + 1) / m) := rfl
  rw [hIoc]
  -- `Set.Ico a b` and `Set.Ioc a b` agree a.e. under `volume` (they differ only on the
  -- two-point boundary, which is `volume`-null); `restrict_congr_set` equates their
  -- `volume.restrict`s, hence the set integrals. `Ico_ae_eq_Ioc` is mathlib's packaged
  -- form of this fact (`NullSingletonClass volume` is registered on `ℝ`).
  rw [← Measure.restrict_congr_set (μ := volume) (Ico_ae_eq_Ioc)]

/-- The coordinate fiber `{x : Set.Icc 0 1 | ⌊(x:ℝ)·m⌋ = r}` is measurable. -/
theorem measurableSet_coordFiber (m r : ℕ) :
    MeasurableSet (coordFiber m r) := by
  unfold coordFiber
  have : Measurable fun x : Set.Icc (0:ℝ) 1 => ⌊(x : ℝ) * m⌋₊ := by
    apply Nat.measurable_floor.comp
    fun_prop
  exact measurableSet_setOfPred.mpr (this.eq measurable_const)

/-! ## The master single-fiber decoupling

The fiber `S_{m,a} = {j | fixedRound m j = activeGridPoint m cA rA}` is, by
`fixedRound_fiber_eq_prod`, the product set `{cA} ×ˢ T_a` with
`T_a = ∏_k coordFiber m (rA k)`. Under `cvmIndexMeasure d = (cornerMeasure d).prod volume`,
the integral of a corner-independent integrand `F j.pt` over `S_{m,a}` decouples — via
`setIntegral_prod_mul` with `f := 1`, `g := F` — into
`(cornerMeasure d).real {cA} · (∫ x in T_a, F x ∂volume)`, and `cornerMeasure_real_singleton`
makes the corner factor `(2^d)⁻¹`. This is the master single-fiber bridge the headline uses
twice (once per fiber) to pull out the overall `(2^d)⁻²` factor.
-/

/-- **The master single-fiber decoupling.** For `S_{m,a} = {j | fixedRound m j =
activeGridPoint m cA rA}` and any `F` (the integrator `cvmIndexMeasure d`'s product-measure
structure makes the integral well-defined via `setIntegral_prod_mul` even without an a.e.
measurability hypothesis, since `1 • F` is integrable iff `F` is, and `setIntegral_prod_mul`
handles the integrability-free case via `integral_prod_mul`'s `RCLike` fallback),
`∫ j in S_{m,a}, F j.2 ∂(cvmIndexMeasure d) = (2^d)⁻¹ · ∫ x in T_a, F x ∂volume`,
where `T_a = ∏_k coordFiber m (rA k)`. (`F` is taken of the *subtype* product
`Fin d → Set.Icc 0 1`, i.e. the raw `.pt`/`.2` coordinate, not its real coercion —
this matches `cvmIndexMeasure d`'s `volume` factor, which lives on the subtype.) -/
theorem doubleFiber_integral_eq_doubleVolume_integral {d m : ℕ} (hm : 0 < m)
    (cA : Corner d) (rA : Fin d → Fin m)
    (F : (Fin d → Set.Icc (0:ℝ) 1) → ℝ) :
    (∫ j : CvMIndex d in {j | fixedRound m j = activeGridPoint m cA rA}, F j.2 ∂(cvmIndexMeasure d))
      = (2 ^ d : ℝ)⁻¹ *
        (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in
          Set.univ.pi (fun k => coordFiber m (rA k)), F x ∂volume) := by
  -- Step 1: rewrite the fiber set as `{cA} ×ˢ T_a` (via `fixedRound_fiber_eq_prod`).
  have hset : {j : CvMIndex d | fixedRound m j = activeGridPoint m cA rA}
      = ({cA} : Set (Corner d)) ×ˢ
          (Set.univ.pi (fun k : Fin d => coordFiber m (rA k))) :=
    fixedRound_fiber_eq_prod (d := d) m hm cA rA
  rw [hset]
  -- Step 2: rewrite the integrand `F j.2` as `1 * F j.2` a.e. on the product fiber.
  -- We unfold `cvmIndexMeasure d` to `(cornerMeasure d).prod volume` and `CvMIndex d` to
  -- `Corner d × (Fin d → Set.Icc 0 1)` so the product-measure lemmas apply.
  show (∫ (j : Corner d × (Fin d → Set.Icc (0:ℝ) 1)) in
      ({cA} : Set (Corner d)) ×ˢ
        (Set.univ.pi (fun k : Fin d => coordFiber m (rA k))), F j.2 ∂
      (cornerMeasure d).prod volume) =
    (2 ^ d : ℝ)⁻¹ * (∫ (x : Fin d → Set.Icc (0:ℝ) 1) in
      Set.univ.pi (fun k => coordFiber m (rA k)), F x ∂volume)
  have hprod_meas : MeasurableSet
      (({cA} : Set (Corner d)) ×ˢ
        (Set.univ.pi (fun k : Fin d => coordFiber m (rA k)))) :=
    MeasurableSet.prod (measurableSet_singleton cA)
      (MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_coordFiber m (rA k)))
  rw [setIntegral_congr_ae hprod_meas
      (Filter.Eventually.of_forall (fun j _ => (one_mul (F j.2)).symm))]
  -- Step 3: apply `setIntegral_prod_mul` with `f := 1`, `g := F`.
  rw [setIntegral_prod_mul (μ := cornerMeasure d) (ν := volume) (f := fun _ => (1:ℝ))
      (g := F) ({cA} : Set (Corner d))
      (Set.univ.pi (fun k => coordFiber m (rA k)))]
  -- Step 4: the corner factor is `∫ x in {cA}, 1 ∂cornerMeasure d = (cornerMeasure d).real
  -- {cA} = (2^d)⁻¹` via `setIntegral_const` + `cornerMeasure_real_singleton`. Convert the
  -- `•`-form to a `*`-form (`smul_eq_mul`) and drop the trailing `* 1` (`mul_one`).
  rw [setIntegral_const (c := (1:ℝ)) (s := ({cA} : Set (Corner d))) (μ := cornerMeasure d),
    cornerMeasure_real_singleton d cA, smul_eq_mul, mul_one]

/-! ## The `d`-axis Fubini product assembly on the subtype fibers

The subtype-fiber analogue of `CvMCellIntegralCrossPair.doubleCellIntegral_prod_eq_prod`:
for per-axis kernels `g : Fin d → ℝ → ℝ → ℝ`, the double integral over the subtype-fiber
product `T_a × T_b` of `∏_k g k (x k) (y k)` factors — via `integral_fintype_prod_volume_eq_prod`
applied once per coordinate direction — into `∏_k (∫ x in coordFiber m (rA k), ∫ y in coordFiber
m (rB k), g k (x : ℝ) (y : ℝ) ∂volume ∂volume)`, which `coordFiber_setIntegral_eq_cellInterval`
then bridges to `∏_k (∫ x in cellInterval m (rA k), ∫ y in cellInterval m (rB k), g k x y
∂volume ∂volume)`.
-/

/-- Helper: the cell-region indicator of the subtype-fiber product is the pointwise product of
per-axis indicator factors — the subtype-fibre analogue of `indicator_piCell_mul`. -/
lemma indicator_piCoordFiber_mul {d m : ℕ} (r : Fin d → Fin m)
    (F : (Fin d → Set.Icc (0:ℝ) 1) → ℝ) :
    (fun x : Fin d → Set.Icc (0:ℝ) 1 =>
      (Set.univ.pi (fun k => coordFiber m (r k))).indicator F x) =
    fun x : Fin d → Set.Icc (0:ℝ) 1 =>
      (∏ k : Fin d, (coordFiber m (r k)).indicator (fun _ => (1:ℝ)) (x k)) * F x := by
  funext x
  by_cases h : x ∈ Set.univ.pi (fun k => coordFiber m (r k))
  · have hx : ∀ k, x k ∈ coordFiber m (r k) := by simpa [Set.mem_pi] using h
    have hone : (∏ k : Fin d, (coordFiber m (r k)).indicator (fun _ => (1:ℝ)) (x k)) = 1 := by
      apply Finset.prod_eq_one
      intro k _
      rw [Set.indicator_apply, ite_eq_left (hx k)]
    rw [Set.indicator_apply, ite_eq_left h, hone, one_mul]
  · have hnx : ¬ ∀ k, x k ∈ coordFiber m (r k) := by simpa [Set.mem_pi] using h
    obtain ⟨k, hk⟩ : ∃ k, x k ∉ coordFiber m (r k) := not_forall.mp hnx
    have hzero : (∏ k : Fin d, (coordFiber m (r k)).indicator (fun _ => (1:ℝ)) (x k)) = 0 :=
      Finset.prod_eq_zero (s := Finset.univ) (Finset.mem_univ k)
        (by rw [Set.indicator_apply, ite_eq_right hk])
    rw [Set.indicator_apply, ite_eq_right h, hzero, zero_mul]

/-- Helper: the set-integral form of `indicator_piCoordFiber_mul`. -/
lemma setIntegral_piCoordFiber_mul {d m : ℕ} (r : Fin d → Fin m)
    (F : (Fin d → Set.Icc (0:ℝ) 1) → ℝ)
    (hA : MeasurableSet (Set.univ.pi (fun k => coordFiber m (r k)))) :
    (∫ x : Fin d → Set.Icc (0:ℝ) 1 in Set.univ.pi (fun k => coordFiber m (r k)), F x) =
      ∫ x : Fin d → Set.Icc (0:ℝ) 1,
        (∏ k : Fin d, (coordFiber m (r k)).indicator (fun _ => (1:ℝ)) (x k)) * F x ∂volume := by
  rw [← MeasureTheory.integral_indicator hA]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with x
  rw [show (Set.univ.pi (fun k => coordFiber m (r k))).indicator F x =
      (∏ k : Fin d, (coordFiber m (r k)).indicator (fun _ => (1:ℝ)) (x k)) * F x from
    congr_fun (indicator_piCoordFiber_mul r F) x]

/-- **The `d`-axis Fubini product assembly on the subtype fibers**, bridged to per-axis
`cellInterval` double cell integrals. For per-axis kernels `g : Fin d → ℝ → ℝ → ℝ` and
per-axis cells `rA rB : Fin d → Fin m`,
`∫_{x ∈ T_a} ∫_{y ∈ T_b} (∏_k g k (x k) (y k))`
= `∏_k ∫_{x ∈ I_{rA k}} ∫_{y ∈ I_{rB k}} g k x y`, where `T_a = ∏_k coordFiber m (rA k)` and
`I_i = cellInterval m i`. -/
theorem subtypePi_cellDoubleIntegral_eq_prod_cellIntegral {d m : ℕ} (hm : 0 < m)
    (g : Fin d → ℝ → ℝ → ℝ) (rA rB : Fin d → Fin m) :
    (∫ x : Fin d → Set.Icc (0:ℝ) 1 in Set.univ.pi (fun k => coordFiber m (rA k)),
      ∫ y : Fin d → Set.Icc (0:ℝ) 1 in Set.univ.pi (fun k => coordFiber m (rB k)),
        ∏ k : Fin d, g k (x k : ℝ) (y k : ℝ) ∂volume ∂volume) =
      ∏ k : Fin d, (∫ x in cellInterval m (rA k), ∫ y in cellInterval m (rB k), g k x y
        ∂volume ∂volume) := by
  classical
  have hAmeas : MeasurableSet (Set.univ.pi (fun k : Fin d => coordFiber m (rA k))) :=
    MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_coordFiber m (rA k))
  have hBmeas : MeasurableSet (Set.univ.pi (fun k : Fin d => coordFiber m (rB k))) :=
    MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_coordFiber m (rB k))
  -- Convert both subtype-fiber set-integrals to full-space integrals over indicator-folded
  -- integrands.
  have hleft : (∫ x : Fin d → Set.Icc (0:ℝ) 1 in Set.univ.pi (fun k => coordFiber m (rA k)),
      ∫ y : Fin d → Set.Icc (0:ℝ) 1 in Set.univ.pi (fun k => coordFiber m (rB k)),
        ∏ k : Fin d, g k (x k : ℝ) (y k : ℝ) ∂volume ∂volume) =
      (∫ x : Fin d → Set.Icc (0:ℝ) 1,
        (∏ k : Fin d, (coordFiber m (rA k)).indicator (fun _ => (1:ℝ)) (x k)) *
          (∫ y : Fin d → Set.Icc (0:ℝ) 1,
            (∏ k : Fin d, (coordFiber m (rB k)).indicator (fun _ => (1:ℝ)) (y k)) *
              (∏ k : Fin d, g k (x k : ℝ) (y k : ℝ)))) := by
    rw [setIntegral_piCoordFiber_mul rA
        (fun x => ∫ y : Fin d → Set.Icc (0:ℝ) 1 in Set.univ.pi (fun k => coordFiber m (rB k)),
          ∏ k : Fin d, g k (x k : ℝ) (y k : ℝ) ∂volume) hAmeas]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    rw [setIntegral_piCoordFiber_mul rB (fun y => ∏ k : Fin d, g k (x k : ℝ) (y k : ℝ)) hBmeas]
  -- Inner factorization over the `y`-cube.
  have hinner : ∀ x : Fin d → Set.Icc (0:ℝ) 1,
      (∫ y : Fin d → Set.Icc (0:ℝ) 1,
        (∏ k : Fin d, (coordFiber m (rB k)).indicator (fun _ => (1:ℝ)) (y k)) *
          (∏ k : Fin d, g k (x k : ℝ) (y k : ℝ))) =
      ∏ k : Fin d, (∫ y : Set.Icc (0:ℝ) 1,
        (coordFiber m (rB k)).indicator (fun _ => (1:ℝ)) y * g k (x k : ℝ) (y : ℝ)) := by
    intro x
    calc
      (∫ y : Fin d → Set.Icc (0:ℝ) 1,
        (∏ k : Fin d, (coordFiber m (rB k)).indicator (fun _ => (1:ℝ)) (y k)) *
          (∏ k : Fin d, g k (x k : ℝ) (y k : ℝ)))
          = (∫ y : Fin d → Set.Icc (0:ℝ) 1,
              ∏ k : Fin d, (coordFiber m (rB k)).indicator (fun _ => (1:ℝ)) (y k) *
                g k (x k : ℝ) (y k : ℝ)) := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with y
            rw [← Finset.prod_mul_distrib]
      _ = ∏ k : Fin d, (∫ y : Set.Icc (0:ℝ) 1,
            (coordFiber m (rB k)).indicator (fun _ => (1:ℝ)) y * g k (x k : ℝ) (y : ℝ)) := by
            rw [integral_fintype_prod_volume_eq_prod
              (fun k (y : Set.Icc (0:ℝ) 1) =>
                (coordFiber m (rB k)).indicator (fun _ => (1:ℝ)) y * g k (x k : ℝ) (y : ℝ))]
  -- Fold the A-indicators back into per-coordinate factors and factorize the outer `x`-integral.
  have houter_pre : (∫ x : Fin d → Set.Icc (0:ℝ) 1,
      (∏ k : Fin d, (coordFiber m (rA k)).indicator (fun _ => (1:ℝ)) (x k)) *
        (∏ k : Fin d, (∫ y : Set.Icc (0:ℝ) 1,
          (coordFiber m (rB k)).indicator (fun _ => (1:ℝ)) y * g k (x k : ℝ) (y : ℝ))))
      = (∏ k : Fin d, ∫ x : Set.Icc (0:ℝ) 1,
        (coordFiber m (rA k)).indicator (fun _ => (1:ℝ)) x *
          (∫ y : Set.Icc (0:ℝ) 1,
            (coordFiber m (rB k)).indicator (fun _ => (1:ℝ)) y * g k (x : ℝ) (y : ℝ))) := by
    calc
      (∫ x : Fin d → Set.Icc (0:ℝ) 1,
        (∏ k : Fin d, (coordFiber m (rA k)).indicator (fun _ => (1:ℝ)) (x k)) *
          (∏ k : Fin d, (∫ y : Set.Icc (0:ℝ) 1,
            (coordFiber m (rB k)).indicator (fun _ => (1:ℝ)) y * g k (x k : ℝ) (y : ℝ))))
          = ∫ x : Fin d → Set.Icc (0:ℝ) 1,
              (∏ k : Fin d, (coordFiber m (rA k)).indicator (fun _ => (1:ℝ)) (x k) *
                (∫ y : Set.Icc (0:ℝ) 1,
                  (coordFiber m (rB k)).indicator (fun _ => (1:ℝ)) y * g k (x k : ℝ) (y : ℝ))) := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with x
            rw [Finset.prod_mul_distrib]
      _ = ∏ k : Fin d, ∫ x : Set.Icc (0:ℝ) 1,
            (coordFiber m (rA k)).indicator (fun _ => (1:ℝ)) x *
              (∫ y : Set.Icc (0:ℝ) 1,
                (coordFiber m (rB k)).indicator (fun _ => (1:ℝ)) y * g k (x : ℝ) (y : ℝ)) := by
            rw [integral_fintype_prod_volume_eq_prod
              (fun k (x : Set.Icc (0:ℝ) 1) =>
                (coordFiber m (rA k)).indicator (fun _ => (1:ℝ)) x *
                  (∫ y : Set.Icc (0:ℝ) 1,
                    (coordFiber m (rB k)).indicator (fun _ => (1:ℝ)) y * g k (x : ℝ) (y : ℝ)))]
  -- Assemble the final per-axis closed form, then bridge each per-axis subtype-fiber double
  -- integral to its `cellInterval` `ℝ` double integral form.
  rw [hleft]
  have hmid : (∫ x : Fin d → Set.Icc (0:ℝ) 1,
      (∏ k : Fin d, (coordFiber m (rA k)).indicator (fun _ => (1:ℝ)) (x k)) *
        (∫ y : Fin d → Set.Icc (0:ℝ) 1,
          (∏ k : Fin d, (coordFiber m (rB k)).indicator (fun _ => (1:ℝ)) (y k)) *
            (∏ k : Fin d, g k (x k : ℝ) (y k : ℝ)))) =
      (∫ x : Fin d → Set.Icc (0:ℝ) 1,
        (∏ k : Fin d, (coordFiber m (rA k)).indicator (fun _ => (1:ℝ)) (x k)) *
          (∏ k : Fin d, (∫ y : Set.Icc (0:ℝ) 1,
            (coordFiber m (rB k)).indicator (fun _ => (1:ℝ)) y * g k (x k : ℝ) (y : ℝ)))) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    rw [hinner x]
  rw [hmid, houter_pre]
  apply Finset.prod_congr rfl
  intro k _
  -- Step A: collapse the inner `indB y * g k (x : ℝ) (y : ℝ)` indicator-times-function to
  -- `indB (fun y => g k (x : ℝ) (y : ℝ)) y`, then evaluate via `integral_indicator` to get the
  -- inner set-integral `∫ y in coordFiber m (rB k), g k (x : ℝ) (y : ℝ)`.
  have hBcollapse : ∀ (x : Set.Icc (0:ℝ) 1),
      (∫ y : Set.Icc (0:ℝ) 1,
        (coordFiber m (rB k)).indicator (fun _ => (1:ℝ)) y * g k (x : ℝ) (y : ℝ)) =
      ∫ y : Set.Icc (0:ℝ) 1 in coordFiber m (rB k), g k (x : ℝ) (y : ℝ) := by
    intro x
    have hfun : (fun y : Set.Icc (0:ℝ) 1 =>
        (coordFiber m (rB k)).indicator (fun _ => (1:ℝ)) y * g k (x : ℝ) (y : ℝ)) =
        (coordFiber m (rB k)).indicator (fun y : Set.Icc (0:ℝ) 1 => g k (x : ℝ) (y : ℝ)) := by
      funext y
      by_cases hy : y ∈ coordFiber m (rB k) <;> simp [hy]
    rw [hfun, ← MeasureTheory.integral_indicator (measurableSet_coordFiber m (rB k))]
  -- Step B: similarly collapse the outer `indA x * (...)` indicator-times-function to
  -- `indA (fun x => ∫ y in coordFiber (rB k), g k (x : ℝ) (y : ℝ)) x`, then evaluate via
  -- `integral_indicator` to get `∫ x in coordFiber m (rA k), ∫ y in coordFiber m (rB k),
  -- g k (x : ℝ) (y : ℝ)`.
  have hAcollapse :
      (∫ x : Set.Icc (0:ℝ) 1,
        (coordFiber m (rA k)).indicator (fun _ => (1:ℝ)) x *
          (∫ y : Set.Icc (0:ℝ) 1,
            (coordFiber m (rB k)).indicator (fun _ => (1:ℝ)) y * g k (x : ℝ) (y : ℝ))) =
      ∫ x : Set.Icc (0:ℝ) 1 in coordFiber m (rA k),
        ∫ y : Set.Icc (0:ℝ) 1 in coordFiber m (rB k), g k (x : ℝ) (y : ℝ) := by
    have hfun : (fun x : Set.Icc (0:ℝ) 1 =>
        (coordFiber m (rA k)).indicator (fun _ => (1:ℝ)) x *
          (∫ y : Set.Icc (0:ℝ) 1,
            (coordFiber m (rB k)).indicator (fun _ => (1:ℝ)) y * g k (x : ℝ) (y : ℝ))) =
        (coordFiber m (rA k)).indicator
          (fun x : Set.Icc (0:ℝ) 1 =>
            ∫ y : Set.Icc (0:ℝ) 1 in coordFiber m (rB k), g k (x : ℝ) (y : ℝ)) := by
      funext x
      by_cases hx : x ∈ coordFiber m (rA k)
      · simp [hx, hBcollapse x]
      · simp [hx]
    rw [hfun, ← MeasureTheory.integral_indicator (measurableSet_coordFiber m (rA k))]
  rw [hAcollapse]
  -- Step C: bridge the inner `coordFiber (rB k)` set integral to its `cellInterval (rB k)`
  -- `ℝ` form, uniformly under the outer `x`-binder. The inner integrand is
  -- `g k (x : ℝ) (y : ℝ)`, which `coordFiber_setIntegral_eq_cellInterval` (with `h := g k
  -- (x : ℝ)`) turns into `∫ y in cellInterval (rB k), g k (x : ℝ) (y : ℝ)`. The trailing
  -- `(y : ℝ)` coercion is a definitional no-op on the `cellInterval` (already `ℝ`-typed)
  -- integral, dropped via `setIntegral_congr_ae` (`(y : ℝ) = y`).
  have hinner_bridge : ∀ (x : Set.Icc (0:ℝ) 1),
      (∫ y : Set.Icc (0:ℝ) 1 in coordFiber m (rB k), g k (x : ℝ) (y : ℝ)) =
      ∫ y in cellInterval m (rB k), g k (x : ℝ) y := by
    intro x
    rw [coordFiber_setIntegral_eq_cellInterval hm (rB k) (fun y => g k (x : ℝ) (y : ℝ))]
  have houter_apply : (∫ x : Set.Icc (0:ℝ) 1 in coordFiber m (rA k),
      ∫ y : Set.Icc (0:ℝ) 1 in coordFiber m (rB k), g k (x : ℝ) (y : ℝ)) =
      ∫ x : Set.Icc (0:ℝ) 1 in coordFiber m (rA k),
        ∫ y in cellInterval m (rB k), g k (x : ℝ) y := by
    exact MeasureTheory.setIntegral_congr_ae (measurableSet_coordFiber m (rA k))
      (Filter.Eventually.of_forall (fun x _ => hinner_bridge x))
  rw [houter_apply]
  -- Step D: bridge the outer `coordFiber (rA k)` set integral to its `cellInterval (rA k)`
  -- `ℝ` form. The integrand is `∫ y in cellInterval (rB k), g k (x : ℝ) y`, which
  -- `coordFiber_setIntegral_eq_cellInterval` (with `h := fun x => ∫ y in cellInterval …`)
  -- turns into `∫ x in cellInterval (rA k), ∫ y in cellInterval (rB k), g k x y`.
  rw [coordFiber_setIntegral_eq_cellInterval hm (rA k)
      (fun x => ∫ y in cellInterval m (rB k), g k (x : ℝ) y)]

/-! ## Per-axis closed-form dispatches

`crossFactorPair`'s four boolean branches and `cornerCdf1`'s two boolean branches each have a
closed form in `CvMCellIntegralCrossPair.lean` (the `cellIntegral_crossFactorPair_*` and
`cellIntegral_cornerCdf1_*` lemmas). These two dispatch lemmas unify the branches into a
single `if`-expression indexed by the booleans, ready for `Finset.prod_congr` in the
headline's per-axis product assembly.
-/

/-- **The closed-form value of `crossFactorPair`'s per-axis double cell integral, indexed by
the boolean pair `(cA, cB)`.** This is a `def` (a `ℝ`-valued function via `match`), so the
headline can form `∏_k cellIntegral_crossFactorPair (cA k) (cB k) ...`. The corresponding
equation (the integral equals this value) is `cellIntegral_crossFactorPair_eq`. -/
noncomputable def cellIntegral_crossFactorPair (cA cB : Bool) (m : ℕ) (i j : Fin m) : ℝ :=
  match cA, cB with
  | true, true =>
    (if i = j then (1 - ((i : ℝ) + 1) / m) * (1 / (m : ℝ)) ^ 2 + (1 / (m : ℝ)) ^ 3 / 3
     else if (i : ℕ) < j then
       ((1 / (m : ℝ)) - (((((j : ℝ) + 1) / m) ^ 2 - ((j : ℝ) / m) ^ 2) / 2)) * (1 / (m : ℝ))
     else ((1 / (m : ℝ)) - (((((i : ℝ) + 1) / m) ^ 2 - ((i : ℝ) / m) ^ 2) / 2)) * (1 / (m : ℝ)))
  | false, false =>
    (if i = j then (i : ℝ) / m * (1 / (m : ℝ)) ^ 2 + (1 / (m : ℝ)) ^ 3 / 3
     else if (i : ℕ) < j then
       ((((i : ℝ) + 1) / m) ^ 2 - ((i : ℝ) / m) ^ 2) / 2 * (1 / (m : ℝ))
     else ((((j : ℝ) + 1) / m) ^ 2 - ((j : ℝ) / m) ^ 2) / 2 * (1 / (m : ℝ)))
  | true, false =>
    (if i = j then (1 / (m : ℝ)) ^ 3 / 6
     else if (i : ℕ) < j then
       (1 / (m : ℝ)) * ((((j : ℝ) + 1) / m) ^ 2 - ((j : ℝ) / m) ^ 2) / 2 -
         (1 / (m : ℝ)) * ((((i : ℝ) + 1) / m) ^ 2 - ((i : ℝ) / m) ^ 2) / 2
     else 0)
  | false, true =>
    (if i = j then (1 / (m : ℝ)) ^ 3 / 6
     else if (i : ℕ) < j then 0
     else (1 / (m : ℝ)) * ((((i : ℝ) + 1) / m) ^ 2 - ((i : ℝ) / m) ^ 2) / 2 -
       (1 / (m : ℝ)) * ((((j : ℝ) + 1) / m) ^ 2 - ((j : ℝ) / m) ^ 2) / 2)

/-- **The equation form: `∫∫ crossFactorPair cA cB x y = cellIntegral_crossFactorPair cA cB
m i j`.** Dispatches to the four `cellIntegral_crossFactorPair_*` lemmas in
`CvMCellIntegralCrossPair.lean` via `rcases` on the boolean pair. -/
theorem cellIntegral_crossFactorPair_eq (cA cB : Bool) (m : ℕ) (hm : 0 < m) (i j : Fin m) :
    (∫ x in ((i : ℝ) / m)..(((i : ℝ) + 1) / m),
      ∫ y in ((j : ℝ) / m)..(((j : ℝ) + 1) / m), crossFactorPair cA cB x y) =
      cellIntegral_crossFactorPair cA cB m i j := by
  rcases cA with rfl | rfl <;> rcases cB with rfl | rfl
  · exact cellIntegral_crossFactorPair_false_false m hm i j
  · exact cellIntegral_crossFactorPair_false_true m hm i j
  · exact cellIntegral_crossFactorPair_true_false m hm i j
  · exact cellIntegral_crossFactorPair_true_true m hm i j

/-- **The closed-form value of `cornerCdf1`'s per-axis cell integral, indexed by the boolean
`c`.** A `def` (a `ℝ`-valued function via `match`), so the headline can form
`∏_k cellIntegral_cornerCdf1 (cA k) ...`. The corresponding equation is
`cellIntegral_cornerCdf1_eq`. -/
noncomputable def cellIntegral_cornerCdf1 (c : Bool) (m : ℕ) (i : Fin m) : ℝ :=
  match c with
  | true => (1 / (m : ℝ)) - ((((i : ℝ) + 1) / m) ^ 2 - ((i : ℝ) / m) ^ 2) / 2
  | false => ((((i : ℝ) + 1) / m) ^ 2 - ((i : ℝ) / m) ^ 2) / 2

/-- **The equation form: `∫ cornerCdf1 c x = cellIntegral_cornerCdf1 c m i`.** Dispatches to
the two `cellIntegral_cornerCdf1_*` lemmas via `rcases` on the boolean. -/
theorem cellIntegral_cornerCdf1_eq (c : Bool) (m : ℕ) (hm : 0 < m) (i : Fin m) :
    (∫ x in ((i : ℝ) / m)..(((i : ℝ) + 1) / m), cornerCdf1 c x) =
      cellIntegral_cornerCdf1 c m i := by
  rcases c with rfl | rfl
  · exact cellIntegral_cornerCdf1_false m hm i
  · exact cellIntegral_cornerCdf1_true m hm i

/-! ## The volume double integrals on the subtype fibers

With the `d`-axis Fubini assembly (`subtypePi_cellDoubleIntegral_eq_prod_cellIntegral`) and
the per-axis closed-form dispatches (`cellIntegral_crossFactorPair`, `cellIntegral_cornerCdf1`)
in place, the `crossPairProb` and `cornerCdf · cornerCdf` volume double integrals on the
subtype fibers factor into per-axis products of the closed forms, ready for the headline's
`(1/4^d)·[∏ crossFactorPair − (∏ cornerCdf1)·(∏ cornerCdf1)]` assembly.
-/

/-- **`crossPairProb`'s volume double integral on the subtype fibers equals the per-axis
`cellIntegral_crossFactorPair` product.** `crossPairProb cA cB x y = ∏_k crossFactorPair
(cA k) (cB k) (x k) (y k)` (definition), so `subtypePi_cellDoubleIntegral_eq_prod_cellIntegral`
with `g k := crossFactorPair (cA k) (cB k)` factors the double integral, and
`cellIntegral_crossFactorPair` (Lemma 6) dispatches each per-axis double cell integral to its
closed form. -/
theorem doubleVolume_integral_crossPairProb_eq_prod {d m : ℕ} (hm : 0 < m)
    (cA cB : Corner d) (rA rB : Fin d → Fin m) :
    (∫ x : Fin d → Set.Icc (0:ℝ) 1 in Set.univ.pi (fun k => coordFiber m (rA k)),
      ∫ y : Fin d → Set.Icc (0:ℝ) 1 in Set.univ.pi (fun k => coordFiber m (rB k)),
        crossPairProb cA cB (fun k => x k) (fun k => y k) ∂volume ∂volume) =
      ∏ k, cellIntegral_crossFactorPair (cA k) (cB k) m (rA k) (rB k) := by
  have hAmeas : MeasurableSet (Set.univ.pi (fun k : Fin d => coordFiber m (rA k))) :=
    MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_coordFiber m (rA k))
  have hBmeas : MeasurableSet (Set.univ.pi (fun k : Fin d => coordFiber m (rB k))) :=
    MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_coordFiber m (rB k))
  -- Unfold `crossPairProb` to the per-axis product `∏_k crossFactorPair (cA k) (cB k)
  -- (x k : ℝ) (y k : ℝ)` under both set integrals.
  have hunfold : ∀ (x : Fin d → Set.Icc (0:ℝ) 1) (y : Fin d → Set.Icc (0:ℝ) 1),
      crossPairProb cA cB (fun k => x k) (fun k => y k) =
        (∏ k : Fin d, crossFactorPair (cA k) (cB k) (x k : ℝ) (y k : ℝ)) := fun x y => by
    simp only [crossPairProb]
  rw [MeasureTheory.setIntegral_congr_ae hAmeas
      (Filter.Eventually.of_forall (fun x _ =>
        MeasureTheory.setIntegral_congr_ae hBmeas
          (Filter.Eventually.of_forall (fun y _ => hunfold x y))))]
  rw [subtypePi_cellDoubleIntegral_eq_prod_cellIntegral hm
      (fun k x y => crossFactorPair (cA k) (cB k) x y) rA rB]
  apply Finset.prod_congr rfl
  intro k _
  -- Bridge the per-axis `cellInterval` set integral to the interval integral form that
  -- `cellIntegral_crossFactorPair_eq` produces.
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hleA : (rA k : ℝ) / m ≤ ((rA k : ℝ) + 1) / m := by
    rw [div_le_div_iff_of_pos_right hmR]; linarith
  have hleB : (rB k : ℝ) / m ≤ ((rB k : ℝ) + 1) / m := by
    rw [div_le_div_iff_of_pos_right hmR]; linarith
  rw [show cellInterval m (rA k) = Set.Ioc ((rA k : ℝ) / m) (((rA k : ℝ) + 1) / m) from rfl,
    show cellInterval m (rB k) = Set.Ioc ((rB k : ℝ) / m) (((rB k : ℝ) + 1) / m) from rfl]
  simp only [← intervalIntegral.integral_of_le hleB,
    ← intervalIntegral.integral_of_le hleA,
    cellIntegral_crossFactorPair_eq (cA k) (cB k) m (by positivity) (rA k) (rB k)]

/-- **`cornerCdf · cornerCdf`'s volume double integral on the subtype fibers equals the
product of the two corner-CDF per-axis cell integrals.** `cornerCdf cA x = ∏_k cornerCdf1
(cA k) (x k)` (definition), so `cornerCdf cA x · cornerCdf cB y = ∏_k (cornerCdf1 (cA k)
(x k) · cornerCdf1 (cB k) (y k))` (via `Finset.prod_mul_distrib`). Then
`subtypePi_cellDoubleIntegral_eq_prod_cellIntegral` with `g k := cornerCdf1 (cA k) ·
cornerCdf1 (cB k)` factors the double integral, and each per-axis double cell integral
factors (via `cellIntegral_cornerCdf1`, each `cornerCdf1` is constant in the other variable)
into `(∫ cornerCdf1 (cA k)) · (∫ cornerCdf1 (cB k))`. -/
theorem doubleVolume_integral_cornerCdf_eq_prod {d m : ℕ} (hm : 0 < m)
    (cA cB : Corner d) (rA rB : Fin d → Fin m) :
    (∫ x : Fin d → Set.Icc (0:ℝ) 1 in Set.univ.pi (fun k => coordFiber m (rA k)),
      ∫ y : Fin d → Set.Icc (0:ℝ) 1 in Set.univ.pi (fun k => coordFiber m (rB k)),
        cornerCdf cA (fun k => x k) * cornerCdf cB (fun k => y k) ∂volume ∂volume) =
      (∏ k, cellIntegral_cornerCdf1 (cA k) m (rA k))
        * (∏ k, cellIntegral_cornerCdf1 (cB k) m (rB k)) := by
  have hAmeas : MeasurableSet (Set.univ.pi (fun k : Fin d => coordFiber m (rA k))) :=
    MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_coordFiber m (rA k))
  have hBmeas : MeasurableSet (Set.univ.pi (fun k : Fin d => coordFiber m (rB k))) :=
    MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_coordFiber m (rB k))
  -- Unfold `cornerCdf cA x · cornerCdf cB y` to `∏_k (cornerCdf1 (cA k) (x k : ℝ) ·
  -- cornerCdf1 (cB k) (y k : ℝ))` via `cornerCdf_mul_prod` (`CvMCellIntegralCrossPair.lean`).
  have hunfold : ∀ (x : Fin d → Set.Icc (0:ℝ) 1) (y : Fin d → Set.Icc (0:ℝ) 1),
      cornerCdf cA (fun k => x k) * cornerCdf cB (fun k => y k) =
        (∏ k : Fin d, cornerCdf1 (cA k) (x k : ℝ) * cornerCdf1 (cB k) (y k : ℝ)) := fun x y => by
    rw [cornerCdf_mul_prod]
  rw [MeasureTheory.setIntegral_congr_ae hAmeas
      (Filter.Eventually.of_forall (fun x _ =>
        MeasureTheory.setIntegral_congr_ae hBmeas
          (Filter.Eventually.of_forall (fun y _ => hunfold x y))))]
  rw [subtypePi_cellDoubleIntegral_eq_prod_cellIntegral hm
      (fun k x y => cornerCdf1 (cA k) x * cornerCdf1 (cB k) y) rA rB]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  -- Each per-axis double cell integral `∫ x in cellInterval (rA k), ∫ y in cellInterval
  -- (rB k), cornerCdf1 (cA k) x · cornerCdf1 (cB k) y` factors as
  -- `(∫ x in cellInterval (rA k), cornerCdf1 (cA k) x) · (∫ y in cellInterval (rB k),
  -- cornerCdf1 (cB k) y)` via `intervalIntegral.integral_const_mul` / `integral_mul_const`
  -- (each `cornerCdf1` is constant in the other variable), matching `cornerCdf_doubleCellIntegral_eq_prod`.
  have hper : ∀ k : Fin d,
      (∫ x : ℝ in cellInterval m (rA k),
        ∫ y : ℝ in cellInterval m (rB k),
          cornerCdf1 (cA k) x * cornerCdf1 (cB k) y) =
      (∫ x : ℝ in cellInterval m (rA k), cornerCdf1 (cA k) x) *
        (∫ y : ℝ in cellInterval m (rB k), cornerCdf1 (cB k) y) := by
    intro k
    have hleA : (rA k : ℝ) / m ≤ ((rA k : ℝ) + 1) / m := by
      rw [div_le_div_iff_of_pos_right hmR]; linarith
    have hleB : (rB k : ℝ) / m ≤ ((rB k : ℝ) + 1) / m := by
      rw [div_le_div_iff_of_pos_right hmR]; linarith
    rw [show cellInterval m (rA k) = Set.Ioc ((rA k : ℝ) / m) (((rA k : ℝ) + 1) / m) from rfl,
      show cellInterval m (rB k) = Set.Ioc ((rB k : ℝ) / m) (((rB k : ℝ) + 1) / m) from rfl]
    simp only [← intervalIntegral.integral_of_le hleB,
      ← intervalIntegral.integral_of_le hleA,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  -- Bridge each per-axis cell integral to `cellIntegral_cornerCdf1` via
  -- `cellIntegral_cornerCdf1_eq`.
  have hbridgeA : ∀ k : Fin d,
      (∫ x : ℝ in cellInterval m (rA k), cornerCdf1 (cA k) x) =
      cellIntegral_cornerCdf1 (cA k) m (rA k) := by
    intro k
    have hleA : (rA k : ℝ) / m ≤ ((rA k : ℝ) + 1) / m := by
      rw [div_le_div_iff_of_pos_right hmR]; linarith
    rw [show cellInterval m (rA k) = Set.Ioc ((rA k : ℝ) / m) (((rA k : ℝ) + 1) / m) from rfl]
    simp only [← intervalIntegral.integral_of_le hleA]
    exact cellIntegral_cornerCdf1_eq (cA k) m (by positivity) (rA k)
  have hbridgeB : ∀ k : Fin d,
      (∫ y : ℝ in cellInterval m (rB k), cornerCdf1 (cB k) y) =
      cellIntegral_cornerCdf1 (cB k) m (rB k) := by
    intro k
    have hleB : (rB k : ℝ) / m ≤ ((rB k : ℝ) + 1) / m := by
      rw [div_le_div_iff_of_pos_right hmR]; linarith
    rw [show cellInterval m (rB k) = Set.Ioc ((rB k : ℝ) / m) (((rB k : ℝ) + 1) / m) from rfl]
    simp only [← intervalIntegral.integral_of_le hleB]
    exact cellIntegral_cornerCdf1_eq (cB k) m (by positivity) (rB k)
  -- Assemble: `∏_k (per-axis double) = ∏_k ((∫ cornerCdf1 A) · (∫ cornerCdf1 B)) =
  -- (∏_k ∫ cornerCdf1 A) · (∏_k ∫ cornerCdf1 B)` via `Finset.prod_mul_distrib`.
  rw [show (∏ k : Fin d,
      (∫ x : ℝ in cellInterval m (rA k),
        ∫ y : ℝ in cellInterval m (rB k), cornerCdf1 (cA k) x * cornerCdf1 (cB k) y)) =
      (∏ k : Fin d,
        (∫ x : ℝ in cellInterval m (rA k), cornerCdf1 (cA k) x) *
          (∫ y : ℝ in cellInterval m (rB k), cornerCdf1 (cB k) y)) from
    Finset.prod_congr rfl (fun k _ => hper k)]
  rw [Finset.prod_mul_distrib]
  rw [show (∏ k : Fin d,
        (∫ x : ℝ in cellInterval m (rA k), cornerCdf1 (cA k) x)) =
      (∏ k : Fin d, cellIntegral_cornerCdf1 (cA k) m (rA k)) from
    Finset.prod_congr rfl (fun k _ => hbridgeA k)]
  rw [show (∏ k : Fin d,
        (∫ y : ℝ in cellInterval m (rB k), cornerCdf1 (cB k) y)) =
      (∏ k : Fin d, cellIntegral_cornerCdf1 (cB k) m (rB k)) from
    Finset.prod_congr rfl (fun k _ => hbridgeB k)]

/-! ## The headline: step-basis covariance closed form on the active grid

`cvmCovOperator_stepBasis_inner_eq_doubleIntegral` (`CvMStepHaarCovarianceIntegral.lean`)
identifies `⟪cvmCovOperator μ e_a, e_b⟫` as `∫_{S_b}∫_{S_a} CvMCov y x dμ dμ`. On the active
grid (`a = activeGridPoint (4^K) cA rA`, `b = activeGridPoint (4^K) cB rB`), the fibers
decouple via `doubleFiber_integral_eq_doubleVolume_integral` (applied twice, pulling out
`(2^d)⁻² = (1/4^d)`), and the remaining volume double integrals factor via
`doubleVolume_integral_crossPairProb_eq_prod` and `doubleVolume_integral_cornerCdf_eq_prod`
into the per-axis closed-form products.
-/

/-- **Helper: `activeGridPoint m cA rA ∈ fixedNet d m`.** By `fixedNet d m`'s definition as
`Finset.univ.image (fun p => (p.1, fixedGridPoint m p.2))`, with the witness
`(cA, fun k => (rA k).castSucc)`. -/
theorem activeGridPoint_mem_fixedNet (d m : ℕ) (_hm : 0 < m)
    (cA : Corner d) (rA : Fin d → Fin m) :
    activeGridPoint m cA rA ∈ fixedNet d m := by
  unfold fixedNet
  apply Finset.mem_image.mpr
  refine ⟨(cA, fun k => (rA k).castSucc), Finset.mem_univ _, ?_⟩
  rfl

/-- **Helper: on the fiber `S_a = {j | fixedRound m j = activeGridPoint m cA rA}`, the corner
`j.1` is pinned to `cA`** (via `fixedRound_corner`). -/
theorem fixedRound_corner_of_mem {d m : ℕ} (_hm : 0 < m) (cA : Corner d) (rA : Fin d → Fin m)
    (j : CvMIndex d) (hj : j ∈ {j | fixedRound m j = activeGridPoint m cA rA}) :
    j.1 = cA := by
  have h1 : (fixedRound m j).1 = cA := by rw [hj]; rfl
  rw [fixedRound_corner] at h1
  exact h1

/-- **Helper: `cornerCdf c (j.2)` is in `[0,1]`** for any `j : CvMIndex d`, since
`j.2 k ∈ Set.Icc 0 1` for all `k`. -/
theorem cornerCdf_mem_Icc_of_cvmIndex {d : ℕ} (c : Corner d) (j : CvMIndex d) :
    cornerCdf c (fun k => (j.2 k : ℝ)) ∈ Set.Icc (0:ℝ) 1 := by
  have hxk : ∀ k, (j.2 k : ℝ) ∈ Set.Icc (0:ℝ) 1 := fun k => (j.2 k).2
  exact cornerCdf_mem_Icc c (fun k _ => hxk k)

/-- **Helper: `crossPairProb c1 c2 (j.2) (l.2)` is in `[0,1]`** — `crossPairProb` is a joint
probability (product of `crossFactorPair` factors, each in `[0,1]`). Delegates to the existing
`crossPairProb_mem_Icc` (`CvMIntegralOperatorLp.lean`), using `j.2 k ∈ Icc 0 1`. -/
theorem crossPairProb_mem_Icc_of_cvmIndex {d : ℕ} (c1 c2 : Corner d) (j l : CvMIndex d) :
    crossPairProb c1 c2 (fun k => (j.2 k : ℝ)) (fun k => (l.2 k : ℝ)) ∈ Set.Icc (0:ℝ) 1 :=
  crossPairProb_mem_Icc (fun k => (j.2 k).2) (fun k => (l.2 k).2)

/-- **The headline: the step-basis covariance inner product on the active grid equals
`(1/4^d) · [∏_k cellIntegral_crossFactorPair (cA k) (cB k) m (rA k) (rB k) −
(∏_k cellIntegral_cornerCdf1 (cA k) m (rA k)) · (∏_k cellIntegral_cornerCdf1 (cB k) m (rB k))]`.** -/
theorem cvmCovOperator_stepBasis_inner_eq_active_closed_form {d K : ℕ} (_hK : 0 < K)
    (cA cB : Corner d) (rA rB : Fin d → Fin (4 ^ K)) :
    ⟪cvmCovOperator (cvmIndexMeasure d)
        (cvmStepBasis (cvmIndexMeasure d) K
          ⟨activeGridPoint (4^K) cA rA, activeGridPoint_mem_fixedNet d (4^K) (by positivity) cA rA⟩),
      cvmStepBasis (cvmIndexMeasure d) K
        ⟨activeGridPoint (4^K) cB rB, activeGridPoint_mem_fixedNet d (4^K) (by positivity) cB rB⟩⟫_ℝ =
      ((2 ^ d : ℝ)⁻¹ * (2 ^ d : ℝ)⁻¹) * (∏ k, cellIntegral_crossFactorPair (cA k) (cB k) (4^K) (rA k) (rB k) -
        (∏ k, cellIntegral_cornerCdf1 (cA k) (4^K) (rA k)) *
          (∏ k, cellIntegral_cornerCdf1 (cB k) (4^K) (rB k))) := by
  -- Step 1: start from `cvmCovOperator_stepBasis_inner_eq_doubleIntegral`.
  have hm : 0 < (4 : ℕ) ^ K := by positivity
  have ha := activeGridPoint_mem_fixedNet d (4^K) (by positivity) cA rA
  have hb := activeGridPoint_mem_fixedNet d (4^K) (by positivity) cB rB
  rw [cvmCovOperator_stepBasis_inner_eq_doubleIntegral (cvmIndexMeasure d) K
    ⟨activeGridPoint (4^K) cA rA, ha⟩ ⟨activeGridPoint (4^K) cB rB, hb⟩]
  -- Step 2: pin the corners on the fibers and rewrite `CvMCov y x` to
  -- `crossPairProb cA cB x.2 y.2 - cornerCdf cA x.2 * cornerCdf cB y.2` a.e. on `S_b × S_a`.
  have hSa_meas : MeasurableSet
      {j : CvMIndex d | fixedRound (4^K) j = activeGridPoint (4^K) cA rA} :=
    measurableSet_fixedRound_eq (4^K) (activeGridPoint (4^K) cA rA)
  have hSb_meas : MeasurableSet
      {j : CvMIndex d | fixedRound (4^K) j = activeGridPoint (4^K) cB rB} :=
    measurableSet_fixedRound_eq (4^K) (activeGridPoint (4^K) cB rB)
  have hCvMCov_eq : ∀ (y x : CvMIndex d),
      y ∈ {j | fixedRound (4^K) j = activeGridPoint (4^K) cB rB} →
      x ∈ {j | fixedRound (4^K) j = activeGridPoint (4^K) cA rA} →
      CvMCov y x = crossPairProb cA cB x.pt y.pt - cornerCdf cA x.pt * cornerCdf cB y.pt := by
    intro y x hy hx
    have hyc : y.1 = cB := fixedRound_corner_of_mem hm cB rB y hy
    have hxc : x.1 = cA := fixedRound_corner_of_mem hm cA rA x hx
    unfold CvMCov
    rw [hyc, hxc]
    -- `crossPairProb cB cA y.pt x.pt = crossPairProb cA cB x.pt y.pt` (per-axis symmetry
    -- of `crossFactorPair`, proven locally since the parent file's version is `private`).
    have hsymm : crossPairProb cB cA y.pt x.pt = crossPairProb cA cB x.pt y.pt := by
      unfold crossPairProb
      apply Finset.prod_congr rfl
      intro k _
      unfold crossFactorPair
      rcases (cA k) with rfl | rfl <;> rcases (cB k) with rfl | rfl <;> simp [max_comm, min_comm]
    rw [hsymm, mul_comm]
  rw [MeasureTheory.setIntegral_congr_ae hSb_meas
      (Filter.Eventually.of_forall (fun y hy =>
        MeasureTheory.setIntegral_congr_ae hSa_meas
          (Filter.Eventually.of_forall (fun x hx => hCvMCov_eq y x hy hx))))]
  -- Step 3: split the integral of the difference.
  -- Both integrands are bounded (by 1) on a finite (probability) measure, hence integrable.
  have hSa_meas' := hSa_meas
  have hSb_meas' := hSb_meas
  have hprod_meas : MeasurableSet
      ({j | fixedRound (4^K) j = activeGridPoint (4^K) cB rB} ×ˢ
        {j | fixedRound (4^K) j = activeGridPoint (4^K) cA rA} : Set (CvMIndex d × CvMIndex d)) :=
    hSb_meas.prod hSa_meas
  -- Integrability of `crossPairProb cA cB x.pt y.pt` on the product fiber.
  have hbound_cp : ∀ (p : CvMIndex d × CvMIndex d),
      p ∈ ({j | fixedRound (4^K) j = activeGridPoint (4^K) cB rB} ×ˢ
            {j | fixedRound (4^K) j = activeGridPoint (4^K) cA rA} : Set _) →
      |crossPairProb cA cB p.2.pt p.1.pt| ≤ 1 := by
    intro p hp
    have h := crossPairProb_mem_Icc_of_cvmIndex cA cB p.2 p.1
    exact (abs_of_nonneg h.1).trans_le h.2
  have hbound_cd : ∀ (p : CvMIndex d × CvMIndex d),
      p ∈ ({j | fixedRound (4^K) j = activeGridPoint (4^K) cB rB} ×ˢ
            {j | fixedRound (4^K) j = activeGridPoint (4^K) cA rA} : Set _) →
      |cornerCdf cA p.2.pt * cornerCdf cB p.1.pt| ≤ 1 := by
    intro p hp
    have hA := cornerCdf_mem_Icc_of_cvmIndex cA p.2
    have hB := cornerCdf_mem_Icc_of_cvmIndex cB p.1
    have hA2 : (0:ℝ) ≤ cornerCdf cA p.2.pt := hA.1
    have hA3 : cornerCdf cA p.2.pt ≤ 1 := hA.2
    have hB2 : (0:ℝ) ≤ cornerCdf cB p.1.pt := hB.1
    have hB3 : cornerCdf cB p.1.pt ≤ 1 := hB.2
    have hprod : (0:ℝ) ≤ cornerCdf cA p.2.pt * cornerCdf cB p.1.pt := mul_nonneg hA2 hB2
    have hprod1 : cornerCdf cA p.2.pt * cornerCdf cB p.1.pt ≤ 1 := by nlinarith [hA2, hA3, hB2, hB3]
    exact (abs_of_nonneg hprod).trans_le hprod1
  -- The product measure `(cvmIndexMeasure d).prod (cvmIndexMeasure d)` is a probability
  -- measure (hence finite). Bounded integrands on a finite measure are integrable.
  have hmeas_pt2 : Measurable (fun p : CvMIndex d × CvMIndex d => p.2.pt) := by
    change Measurable (fun p : CvMIndex d × CvMIndex d => fun k : Fin d => (p.2.2 k : ℝ))
    refine Measurable.of_eval (fun k => ?_)
    exact (measurable_pt k).comp measurable_snd
  have hmeas_pt1 : Measurable (fun p : CvMIndex d × CvMIndex d => p.1.pt) := by
    change Measurable (fun p : CvMIndex d × CvMIndex d => fun k : Fin d => (p.1.2 k : ℝ))
    refine Measurable.of_eval (fun k => ?_)
    exact (measurable_pt k).comp measurable_fst
  have hmeas_cp : AEStronglyMeasurable
      (fun (p : CvMIndex d × CvMIndex d) => crossPairProb cA cB p.2.pt p.1.pt)
      ((cvmIndexMeasure d).prod (cvmIndexMeasure d)) := by
    unfold crossPairProb
    refine (Finset.univ.measurable_prod (fun k _ => ?_)).aestronglyMeasurable
    -- `crossFactorPair b1 b2 (p.2.pt k) (p.1.pt k)` is measurable: `max`/`min`/`sub`
    -- composed with the two coordinate projections.
    have hk1 : Measurable (fun p : CvMIndex d × CvMIndex d => p.2.pt k) :=
      (measurable_pt k).comp measurable_snd
    have hk2 : Measurable (fun p : CvMIndex d × CvMIndex d => p.1.pt k) :=
      (measurable_pt k).comp measurable_fst
    rcases Bool.eq_false_or_eq_true (cA k) with hA | hA <;> rcases Bool.eq_false_or_eq_true (cB k) with hB | hB
    · rw [hA, hB]
      unfold crossFactorPair
      simp
      exact measurable_const.sub (hk1.max hk2)
    · rw [hA, hB]
      unfold crossFactorPair
      simp
      exact (measurable_const : Measurable (fun _ : CvMIndex d × CvMIndex d => (0:ℝ)))
        |>.max (hk2.sub hk1)
    · rw [hA, hB]
      unfold crossFactorPair
      simp
      exact (measurable_const : Measurable (fun _ : CvMIndex d × CvMIndex d => (0:ℝ)))
        |>.max (hk1.sub hk2)
    · rw [hA, hB]
      unfold crossFactorPair
      simp
      exact hk1.min hk2
  have hmeas_cd : AEStronglyMeasurable
      (fun (p : CvMIndex d × CvMIndex d) => cornerCdf cA p.2.pt * cornerCdf cB p.1.pt)
      ((cvmIndexMeasure d).prod (cvmIndexMeasure d)) := by
    exact ((measurable_cornerCdf cA).comp hmeas_pt2).mul
      ((measurable_cornerCdf cB).comp hmeas_pt1) |>.aestronglyMeasurable
  -- Bounded by 1 a.e.
  have habs_cp : ∀ᵐ p ∂((cvmIndexMeasure d).prod (cvmIndexMeasure d)),
      |crossPairProb cA cB p.2.pt p.1.pt| ≤ 1 := by
    filter_upwards with p
    have h := crossPairProb_mem_Icc_of_cvmIndex cA cB p.2 p.1
    exact (abs_of_nonneg h.1).trans_le h.2
  have habs_cd : ∀ᵐ p ∂((cvmIndexMeasure d).prod (cvmIndexMeasure d)),
      |cornerCdf cA p.2.pt * cornerCdf cB p.1.pt| ≤ 1 := by
    filter_upwards with p
    have hA := cornerCdf_mem_Icc_of_cvmIndex cA p.2
    have hB := cornerCdf_mem_Icc_of_cvmIndex cB p.1
    have hA2 : (0:ℝ) ≤ cornerCdf cA p.2.pt := hA.1
    have hA3 : cornerCdf cA p.2.pt ≤ 1 := hA.2
    have hB2 : (0:ℝ) ≤ cornerCdf cB p.1.pt := hB.1
    have hB3 : cornerCdf cB p.1.pt ≤ 1 := hB.2
    have hprod : (0:ℝ) ≤ cornerCdf cA p.2.pt * cornerCdf cB p.1.pt := mul_nonneg hA2 hB2
    have hprod1 : cornerCdf cA p.2.pt * cornerCdf cB p.1.pt ≤ 1 := by nlinarith [hA2, hA3, hB2, hB3]
    exact (abs_of_nonneg hprod).trans_le hprod1
  -- Integrability via `Integrable.of_bound`: bounded by 1 on a probability measure.
  have hint_cp : Integrable
      (fun (p : CvMIndex d × CvMIndex d) => crossPairProb cA cB p.2.pt p.1.pt)
      ((cvmIndexMeasure d).prod (cvmIndexMeasure d)) :=
    .of_bound hmeas_cp 1 habs_cp
  have hint_cd : Integrable
      (fun (p : CvMIndex d × CvMIndex d) => cornerCdf cA p.2.pt * cornerCdf cB p.1.pt)
      ((cvmIndexMeasure d).prod (cvmIndexMeasure d)) :=
    .of_bound hmeas_cd 1 habs_cd
  -- Step 4: fold the nested set-integrals into a product set-integral over
  -- `P := S_b ×ˢ S_a` (Fubini, `← setIntegral_prod`), split the difference via
  -- `integral_sub` on the indicator-folded integrands (using the product-level
  -- integrability `hint_cp`/`hint_cd`), then unfold the two product set-integrals back.
  let S_a : Set (CvMIndex d) := {j | fixedRound (4^K) j = activeGridPoint (4^K) cA rA}
  let S_b : Set (CvMIndex d) := {j | fixedRound (4^K) j = activeGridPoint (4^K) cB rB}
  let μ : Measure (CvMIndex d) := cvmIndexMeasure d
  set P : Set (CvMIndex d × CvMIndex d) :=
    {j | fixedRound (4^K) j = activeGridPoint (4^K) cB rB} ×ˢ
      {j | fixedRound (4^K) j = activeGridPoint (4^K) cA rA}
  have hP : IntegrableOn (fun p : CvMIndex d × CvMIndex d =>
      crossPairProb cA cB p.2.pt p.1.pt - cornerCdf cA p.2.pt * cornerCdf cB p.1.pt)
      (S_b ×ˢ S_a) ((cvmIndexMeasure d).prod (cvmIndexMeasure d)) :=
    (hint_cp.sub hint_cd).integrableOn
  have hsplit : (∫ y in S_b, ∫ x in S_a,
        (crossPairProb cA cB x.pt y.pt - cornerCdf cA x.pt * cornerCdf cB y.pt) ∂μ ∂μ)
      = (∫ y in S_b, ∫ x in S_a, crossPairProb cA cB x.pt y.pt ∂μ ∂μ)
        - (∫ y in S_b, ∫ x in S_a, cornerCdf cA x.pt * cornerCdf cB y.pt ∂μ ∂μ) := by
    rw [← setIntegral_prod (μ := cvmIndexMeasure d) (ν := cvmIndexMeasure d)
      (s := S_b) (t := S_a)
      (f := fun p : CvMIndex d × CvMIndex d =>
        crossPairProb cA cB p.2.pt p.1.pt - cornerCdf cA p.2.pt * cornerCdf cB p.1.pt) hP]
    rw [show (∫ p in S_b ×ˢ S_a,
            crossPairProb cA cB p.2.pt p.1.pt - cornerCdf cA p.2.pt * cornerCdf cB p.1.pt
              ∂((cvmIndexMeasure d).prod (cvmIndexMeasure d)))
        = (∫ p in S_b ×ˢ S_a, crossPairProb cA cB p.2.pt p.1.pt
              ∂((cvmIndexMeasure d).prod (cvmIndexMeasure d)))
          - (∫ p in S_b ×ˢ S_a, cornerCdf cA p.2.pt * cornerCdf cB p.1.pt
              ∂((cvmIndexMeasure d).prod (cvmIndexMeasure d))) from by
      rw [← MeasureTheory.integral_indicator hprod_meas, ← MeasureTheory.integral_indicator hprod_meas,
        ← MeasureTheory.integral_indicator hprod_meas]
      rw [show (fun p : CvMIndex d × CvMIndex d =>
            (S_b ×ˢ S_a).indicator
              (fun p => crossPairProb cA cB p.2.pt p.1.pt - cornerCdf cA p.2.pt * cornerCdf cB p.1.pt) p)
          = fun p : CvMIndex d × CvMIndex d =>
              (S_b ×ˢ S_a).indicator (fun p => crossPairProb cA cB p.2.pt p.1.pt) p
                - (S_b ×ˢ S_a).indicator (fun p => cornerCdf cA p.2.pt * cornerCdf cB p.1.pt) p from by
        funext p
        by_cases hp : p ∈ S_b ×ˢ S_a <;> simp [hp]]
      exact MeasureTheory.integral_sub (hint_cp.indicator hprod_meas) (hint_cd.indicator hprod_meas)]
    rw [← setIntegral_prod (μ := cvmIndexMeasure d) (ν := cvmIndexMeasure d)
      (s := S_b) (t := S_a)
      (f := fun p : CvMIndex d × CvMIndex d => crossPairProb cA cB p.2.pt p.1.pt)
      hint_cp.integrableOn,
      ← setIntegral_prod (μ := cvmIndexMeasure d) (ν := cvmIndexMeasure d)
      (s := S_b) (t := S_a)
      (f := fun p : CvMIndex d × CvMIndex d => cornerCdf cA p.2.pt * cornerCdf cB p.1.pt)
      hint_cd.integrableOn]
  rw [hsplit]
  -- Step 5: the `crossPairProb` term. Apply `doubleFiber_integral_eq_doubleVolume_integral`
  -- to the inner `x ∈ S_a` integral, pull the `(2^d)⁻¹` out of the outer `y ∈ S_b` integral,
  -- apply it again to the outer, then swap the two `volume` integrals over
  -- `T_b × T_a → T_a × T_b` and invoke `doubleVolume_integral_crossPairProb_eq_prod`.
  set T_a : Set (Fin d → Set.Icc (0:ℝ) 1) :=
    Set.univ.pi (fun k : Fin d => coordFiber (4^K) (rA k)) with hTa_def
  set T_b : Set (Fin d → Set.Icc (0:ℝ) 1) :=
    Set.univ.pi (fun k : Fin d => coordFiber (4^K) (rB k)) with hTb_def
  have hmeas_Ta : MeasurableSet T_a := by
    rw [hTa_def]
    exact MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_coordFiber (4^K) (rA k))
  have hmeas_Tb : MeasurableSet T_b := by
    rw [hTb_def]
    exact MeasurableSet.pi Set.countable_univ (fun k _ => measurableSet_coordFiber (4^K) (rB k))
  have htop_TaTb : (volume.prod volume) (T_b ×ˢ T_a) < ⊤ :=
    lt_of_le_of_lt (measure_mono (Set.subset_univ (T_b ×ˢ T_a))) (by simp)
  have htop_TaTb' : (volume.prod volume) (T_a ×ˢ T_b) < ⊤ :=
    lt_of_le_of_lt (measure_mono (Set.subset_univ (T_a ×ˢ T_b))) (by simp)
  -- The swap: `∫ y in T_b, ∫ x in T_a, G x y = ∫ x in T_a, ∫ y in T_b, G x y` for any
  -- measurable `G` bounded by `1` on the pair (Fubini + `Measure.prod_swap`).
  have hswap_vol : ∀ (G : (Fin d → Set.Icc (0:ℝ) 1) → (Fin d → Set.Icc (0:ℝ) 1) → ℝ),
      Measurable (fun p : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) => G p.1 p.2) →
      (∀ p : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1), |G p.1 p.2| ≤ 1) →
      (∫ y : (Fin d → Set.Icc (0:ℝ) 1) in T_b, ∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
          G x y ∂volume ∂volume)
        = (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a, ∫ y : (Fin d → Set.Icc (0:ℝ) 1) in T_b,
            G x y ∂volume ∂volume) := by
    intro G hGmeas hbnd
    have hGae : AEStronglyMeasurable (fun p : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
        G p.2 p.1)
        (Measure.map Prod.swap ((volume : Measure (Fin d → Set.Icc (0:ℝ) 1)).prod volume)) :=
      (hGmeas.comp (measurable_swap)).aemeasurable.aestronglyMeasurable
    have hGint : IntegrableOn (fun p : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
        G p.2 p.1) (T_b ×ˢ T_a)
        ((volume : Measure (Fin d → Set.Icc (0:ℝ) 1)).prod volume) := by
      refine IntegrableOn.of_bound htop_TaTb ?_ 1 ?_
      · exact (hGmeas.comp (measurable_swap)).aemeasurable.aestronglyMeasurable
      · filter_upwards with p; exact hbnd (Prod.swap p)
    have hGint' : IntegrableOn (fun p : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
        G p.1 p.2) (T_a ×ˢ T_b)
        ((volume : Measure (Fin d → Set.Icc (0:ℝ) 1)).prod volume) := by
      refine IntegrableOn.of_bound htop_TaTb' ?_ 1 ?_
      · exact hGmeas.aemeasurable.aestronglyMeasurable
      · filter_upwards with p; exact hbnd p
    rw [← setIntegral_prod (μ := (volume : Measure (Fin d → Set.Icc (0:ℝ) 1)))
      (ν := (volume : Measure (Fin d → Set.Icc (0:ℝ) 1)))
      (s := T_b) (t := T_a) (f := fun p : _ × _ => G p.2 p.1) hGint]
    show ∫ (z : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1)) in T_b ×ˢ T_a, G z.2 z.1
        ∂((volume : Measure (Fin d → Set.Icc (0:ℝ) 1)).prod
          (volume : Measure (Fin d → Set.Icc (0:ℝ) 1))) = _
    rw [(Measure.prod_swap (μ := (volume : Measure (Fin d → Set.Icc (0:ℝ) 1)))
      (ν := (volume : Measure (Fin d → Set.Icc (0:ℝ) 1)))).symm]
    rw [setIntegral_map (s := T_b ×ˢ T_a) (hmeas_Tb.prod hmeas_Ta) hGae
      (by fun_prop : AEMeasurable Prod.swap _)]
    rw [show Prod.swap ⁻¹' (T_b ×ˢ T_a) = T_a ×ˢ T_b from by
      ext p; simp [Set.mem_prod]]
    rw [show (fun p : _ × _ => G (Prod.swap p).2 (Prod.swap p).1) = fun p : _ × _ => G p.1 p.2 from rfl]
    rw [setIntegral_prod (μ := (volume : Measure (Fin d → Set.Icc (0:ℝ) 1)))
      (ν := (volume : Measure (Fin d → Set.Icc (0:ℝ) 1)))
      (s := T_a) (t := T_b) (f := fun p : _ × _ => G p.1 p.2) hGint']
  -- Measurability of the two integrands on the volume pair space.
  have hpi1 : Measurable (fun p : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
      fun k : Fin d => (p.1 k : ℝ)) := by
    refine Measurable.of_eval (fun k => ?_)
    exact (measurable_subtype_coe.comp ((measurable_pi_apply k).comp measurable_fst))
  have hpi2 : Measurable (fun p : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
      fun k : Fin d => (p.2 k : ℝ)) := by
    refine Measurable.of_eval (fun k => ?_)
    exact (measurable_subtype_coe.comp ((measurable_pi_apply k).comp measurable_snd))
  have hGcp_meas : Measurable (fun p : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
      crossPairProb cA cB (fun k => (p.1 k : ℝ)) (fun k => (p.2 k : ℝ))) := by
    unfold crossPairProb
    refine Finset.univ.measurable_prod (fun k _ => ?_)
    have hk1 : Measurable (fun p : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
        (p.1 k : ℝ)) :=
      measurable_subtype_coe.comp ((measurable_pi_apply k).comp measurable_fst)
    have hk2 : Measurable (fun p : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
        (p.2 k : ℝ)) :=
      measurable_subtype_coe.comp ((measurable_pi_apply k).comp measurable_snd)
    unfold crossFactorPair
    rcases Bool.eq_false_or_eq_true (cA k) with hA | hA <;> rcases Bool.eq_false_or_eq_true (cB k) with hB | hB
    · rw [hA, hB]
      simp
      exact measurable_const.sub (hk1.max hk2)
    · rw [hA, hB]
      simp
      exact (measurable_const : Measurable (fun _ : (Fin d → Set.Icc (0:ℝ) 1) ×
        (Fin d → Set.Icc (0:ℝ) 1) => (0:ℝ))) |>.max (hk2.sub hk1)
    · rw [hA, hB]
      simp
      exact (measurable_const : Measurable (fun _ : (Fin d → Set.Icc (0:ℝ) 1) ×
        (Fin d → Set.Icc (0:ℝ) 1) => (0:ℝ))) |>.max (hk1.sub hk2)
    · rw [hA, hB]
      simp
      exact hk1.min hk2
  have hGcd_meas : Measurable (fun p : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1) =>
      cornerCdf cA (fun k => (p.1 k : ℝ)) * cornerCdf cB (fun k => (p.2 k : ℝ))) :=
    ((measurable_cornerCdf cA).comp hpi1).mul ((measurable_cornerCdf cB).comp hpi2)
  -- The pointwise bounds on the volume pair space.
  have hbound_cp_vol : ∀ p : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1),
      |crossPairProb cA cB (fun k => (p.1 k : ℝ)) (fun k => (p.2 k : ℝ))| ≤ 1 := by
    intro p
    have h := crossPairProb_mem_Icc (c1 := cA) (c2 := cB)
      (fun k => (p.1 k).2) (fun k => (p.2 k).2)
    exact (abs_of_nonneg h.1).trans_le h.2
  have hbound_cd_vol : ∀ p : (Fin d → Set.Icc (0:ℝ) 1) × (Fin d → Set.Icc (0:ℝ) 1),
      |cornerCdf cA (fun k => (p.1 k : ℝ)) * cornerCdf cB (fun k => (p.2 k : ℝ))| ≤ 1 := by
    intro p
    have hA := cornerCdf_mem_Icc cA (x := fun k => (p.1 k : ℝ)) (fun k _ => (p.1 k).2)
    have hB := cornerCdf_mem_Icc cB (x := fun k => (p.2 k : ℝ)) (fun k _ => (p.2 k).2)
    have hA2 : (0:ℝ) ≤ cornerCdf cA (fun k => (p.1 k : ℝ)) := hA.1
    have hA3 : cornerCdf cA (fun k => (p.1 k : ℝ)) ≤ 1 := hA.2
    have hB2 : (0:ℝ) ≤ cornerCdf cB (fun k => (p.2 k : ℝ)) := hB.1
    have hB3 : cornerCdf cB (fun k => (p.2 k : ℝ)) ≤ 1 := hB.2
    have hprod : (0:ℝ) ≤ cornerCdf cA (fun k => (p.1 k : ℝ)) * cornerCdf cB (fun k => (p.2 k : ℝ)) :=
      mul_nonneg hA2 hB2
    have hprod1 : cornerCdf cA (fun k => (p.1 k : ℝ)) * cornerCdf cB (fun k => (p.2 k : ℝ)) ≤ 1 := by
      nlinarith [hA2, hA3, hB2, hB3]
    exact (abs_of_nonneg hprod).trans_le hprod1
  -- The `crossPairProb` term.
  have hterm_cp : (∫ y in S_b, ∫ x in S_a, crossPairProb cA cB x.pt y.pt ∂μ ∂μ)
      = (2 ^ d : ℝ)⁻¹ * (2 ^ d : ℝ)⁻¹ *
        (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a, ∫ y : (Fin d → Set.Icc (0:ℝ) 1) in T_b,
          crossPairProb cA cB (fun k => (x k : ℝ)) (fun k => (y k : ℝ)) ∂volume ∂volume) := by
    rw [show (∫ y in S_b, ∫ x in S_a, crossPairProb cA cB x.pt y.pt ∂μ ∂μ)
        = (∫ y in S_b, (2 ^ d : ℝ)⁻¹ *
            (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
              crossPairProb cA cB (fun k => (x k : ℝ)) (fun k => (y.2 k : ℝ)) ∂volume) ∂μ) from by
      apply setIntegral_congr_ae hSb_meas
      filter_upwards with y hy
      exact doubleFiber_integral_eq_doubleVolume_integral (d := d) (m := 4^K) hm cA rA
        (fun x : Fin d → Set.Icc (0:ℝ) 1 =>
          crossPairProb cA cB (fun k => (x k : ℝ)) (fun k => (y.2 k : ℝ)))]
    rw [show (∫ y in S_b, (2 ^ d : ℝ)⁻¹ *
            (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
              crossPairProb cA cB (fun k => (x k : ℝ)) (fun k => (y.2 k : ℝ)) ∂volume) ∂μ)
        = (2 ^ d : ℝ)⁻¹ * (∫ y in S_b,
            (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
              crossPairProb cA cB (fun k => (x k : ℝ)) (fun k => (y.2 k : ℝ)) ∂volume) ∂μ) from by
      rw [← MeasureTheory.integral_indicator hSb_meas]
      rw [show (fun y : CvMIndex d => (S_b).indicator (fun y =>
            (2 ^ d : ℝ)⁻¹ *
              (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
                crossPairProb cA cB (fun k => (x k : ℝ)) (fun k => (y.2 k : ℝ)) ∂volume)) y)
          = fun y : CvMIndex d => (2 ^ d : ℝ)⁻¹ * (S_b).indicator (fun y =>
              (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
                crossPairProb cA cB (fun k => (x k : ℝ)) (fun k => (y.2 k : ℝ)) ∂volume)) y from by
        funext y
        by_cases hy : y ∈ S_b <;> simp [hy]]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator hSb_meas]]
    rw [show (∫ y in S_b,
            (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
              crossPairProb cA cB (fun k => (x k : ℝ)) (fun k => (y.2 k : ℝ)) ∂volume) ∂μ)
        = (2 ^ d : ℝ)⁻¹ * (∫ y : (Fin d → Set.Icc (0:ℝ) 1) in T_b,
            (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
              crossPairProb cA cB (fun k => (x k : ℝ)) (fun k => (y k : ℝ)) ∂volume) ∂volume) from by
      exact doubleFiber_integral_eq_doubleVolume_integral (d := d) (m := 4^K) hm cB rB
        (fun y : Fin d → Set.Icc (0:ℝ) 1 =>
          ∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
            crossPairProb cA cB (fun k => (x k : ℝ)) (fun k => (y k : ℝ)) ∂volume)]
    have hswap_cp : (∫ y : (Fin d → Set.Icc (0:ℝ) 1) in T_b,
          ∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
            crossPairProb cA cB (fun k => (x k : ℝ)) (fun k => (y k : ℝ)) ∂volume ∂volume)
        = (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
          ∫ y : (Fin d → Set.Icc (0:ℝ) 1) in T_b,
            crossPairProb cA cB (fun k => (x k : ℝ)) (fun k => (y k : ℝ)) ∂volume ∂volume) :=
      hswap_vol (fun x y => crossPairProb cA cB (fun k => (x k : ℝ)) (fun k => (y k : ℝ)))
        hGcp_meas hbound_cp_vol
    rw [hswap_cp]
    rw [hTa_def, hTb_def]
    rw [doubleVolume_integral_crossPairProb_eq_prod (d := d) (m := 4^K) hm cA cB rA rB]
    ring
  -- The `cornerCdf · cornerCdf` term.
  have hterm_cd : (∫ y in S_b, ∫ x in S_a, cornerCdf cA x.pt * cornerCdf cB y.pt ∂μ ∂μ)
      = (2 ^ d : ℝ)⁻¹ * (2 ^ d : ℝ)⁻¹ *
        (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a, ∫ y : (Fin d → Set.Icc (0:ℝ) 1) in T_b,
          cornerCdf cA (fun k => (x k : ℝ)) * cornerCdf cB (fun k => (y k : ℝ)) ∂volume ∂volume) := by
    rw [show (∫ y in S_b, ∫ x in S_a, cornerCdf cA x.pt * cornerCdf cB y.pt ∂μ ∂μ)
        = (∫ y in S_b, (2 ^ d : ℝ)⁻¹ *
            (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
              cornerCdf cA (fun k => (x k : ℝ)) * cornerCdf cB (fun k => (y.2 k : ℝ)) ∂volume) ∂μ) from by
      apply setIntegral_congr_ae hSb_meas
      filter_upwards with y hy
      exact doubleFiber_integral_eq_doubleVolume_integral (d := d) (m := 4^K) hm cA rA
        (fun x : Fin d → Set.Icc (0:ℝ) 1 =>
          cornerCdf cA (fun k => (x k : ℝ)) * cornerCdf cB (fun k => (y.2 k : ℝ)))]
    rw [show (∫ y in S_b, (2 ^ d : ℝ)⁻¹ *
            (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
              cornerCdf cA (fun k => (x k : ℝ)) * cornerCdf cB (fun k => (y.2 k : ℝ)) ∂volume) ∂μ)
        = (2 ^ d : ℝ)⁻¹ * (∫ y in S_b,
            (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
              cornerCdf cA (fun k => (x k : ℝ)) * cornerCdf cB (fun k => (y.2 k : ℝ)) ∂volume) ∂μ) from by
      rw [← MeasureTheory.integral_indicator hSb_meas]
      rw [show (fun y : CvMIndex d => (S_b).indicator (fun y =>
            (2 ^ d : ℝ)⁻¹ *
              (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
                cornerCdf cA (fun k => (x k : ℝ)) * cornerCdf cB (fun k => (y.2 k : ℝ)) ∂volume)) y)
          = fun y : CvMIndex d => (2 ^ d : ℝ)⁻¹ * (S_b).indicator (fun y =>
              (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
                cornerCdf cA (fun k => (x k : ℝ)) * cornerCdf cB (fun k => (y.2 k : ℝ)) ∂volume)) y from by
        funext y
        by_cases hy : y ∈ S_b <;> simp [hy]]
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator hSb_meas]]
    rw [show (∫ y in S_b,
            (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
              cornerCdf cA (fun k => (x k : ℝ)) * cornerCdf cB (fun k => (y.2 k : ℝ)) ∂volume) ∂μ)
        = (2 ^ d : ℝ)⁻¹ * (∫ y : (Fin d → Set.Icc (0:ℝ) 1) in T_b,
            (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
              cornerCdf cA (fun k => (x k : ℝ)) * cornerCdf cB (fun k => (y k : ℝ)) ∂volume) ∂volume) from by
      exact doubleFiber_integral_eq_doubleVolume_integral (d := d) (m := 4^K) hm cB rB
        (fun y : Fin d → Set.Icc (0:ℝ) 1 =>
          ∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
            cornerCdf cA (fun k => (x k : ℝ)) * cornerCdf cB (fun k => (y k : ℝ)) ∂volume)]
    have hswap_cd : (∫ y : (Fin d → Set.Icc (0:ℝ) 1) in T_b,
          ∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
            cornerCdf cA (fun k => (x k : ℝ)) * cornerCdf cB (fun k => (y k : ℝ)) ∂volume ∂volume)
        = (∫ x : (Fin d → Set.Icc (0:ℝ) 1) in T_a,
          ∫ y : (Fin d → Set.Icc (0:ℝ) 1) in T_b,
            cornerCdf cA (fun k => (x k : ℝ)) * cornerCdf cB (fun k => (y k : ℝ)) ∂volume ∂volume) :=
      hswap_vol (fun x y => cornerCdf cA (fun k => (x k : ℝ)) * cornerCdf cB (fun k => (y k : ℝ)))
        hGcd_meas hbound_cd_vol
    rw [hswap_cd]
    rw [hTa_def, hTb_def]
    rw [doubleVolume_integral_cornerCdf_eq_prod (d := d) (m := 4^K) hm cA cB rA rB]
    ring
  -- Step 6: assemble.
  rw [hterm_cp, hterm_cd]
  rw [hTa_def, hTb_def]
  rw [doubleVolume_integral_crossPairProb_eq_prod (d := d) (m := 4^K) hm cA cB rA rB,
    doubleVolume_integral_cornerCdf_eq_prod (d := d) (m := 4^K) hm cA cB rA rB]
  ring

end SteinGate