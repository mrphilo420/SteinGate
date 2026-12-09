/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Origin-reflection invariance of ω̄²_d (WP1)

**Plan-id:** SB-P11-REFL (Work Package 1 of the general-d origin-invariant
CvM ledger plan).

**Purpose.** The orbit-average statistic `omegaBarSqD` (Zimmerman 1993's
d=2 orbit-average construction, generalized to arbitrary `d ≥ 1`) is
invariant under reflecting the data through *any* corner `b` of the unit
cube: `omegaBarSqD (reflectSample b X) = omegaBarSqD X`. Reflection through
`b` sends the `c`-corner functional to the `c ⊕ b`-corner functional, so
the `2^d`-corner orbit average is unchanged.

The route is the computing formula
`cvmAtCorner_computing_formula` (`GeneralDCvMGeneralCorner.lean`): the
corner functional is a finite sum of `pairFactorGen` / `crossFactorGen`
terms, and the per-coordinate reflection identity
`reflectCoord_reflectPoint` moves the reflection onto the corner itself.
No change of variables is needed.

**Roadmap.**
* `xorCorner` — ✔ (bitwise corner XOR; the `(Z/2)^d` action)
* `reflectPoint` / `reflectSample` — ✔ (defs)
* `xorCorner_comm`, `xorCorner_assoc`, `xorCorner_involutive` — ✔
* `reflectPoint_involutive`, `reflectPoint_mem_unitCube`, `InCube_reflect` — ✔
* `reflectCoord_reflectPoint` — ✔ (coordinate transfer)
* `cornerLe_iff_reflectCoord_le`, `cornerLe_reflect_iff`,
  `cornerLe_reflect_left` — ✔ (comparison transfer)
* `edf_reflect`, `cornerCdf_reflect` — ✔ (CDF transfer)
* `pairFactorGen_reflect`, `crossFactorGen_reflect` — ✔ (computing-formula
  factors)
* `cvmAtCorner_reflect` — ✔
* `omegaBarSqD_reflection_invariant` — ✔ (main result)
* `omegaBarSqD_reflection_invariant_eq_zimmerman_d2` — ✔ (d=2 regression:
  the invariant and Zimmerman's eq.(3) closed form agree)
-/
import Mathlib
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.GeneralDCvM
import SteinGate.CvM.GeneralDCvMComputingFormula
import SteinGate.CvM.GeneralDCvMGeneralCorner
import SteinGate.CvM.D2ZimmermanFullRegressionTheorem

open MeasureTheory SteinGate

namespace SteinGate

/-- Bitwise XOR of two corners, coordinate-wise: `xorCorner c b k = c k ⊕ b k`.
    This is the action of the reflection group `(Z/2)^d` on the corners:
    the map `c ↦ c ⊕ b` is an involution, so the orbit of `c` under the
    reflection through `b` is just `{c, c ⊕ b}`. -/
def xorCorner {d : ℕ} (c b : Corner d) : Corner d :=
  fun k => xor (c k) (b k)

/-- Origin reflection of a point `x` through corner `b`: coordinate `k` maps
    `x k ↦ 1 - x k` when `b k = true`, and is fixed otherwise. This is
    `reflectCoord b` applied to every coordinate. -/
def reflectPoint {d : ℕ} (b : Corner d) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun k => if b k then 1 - x k else x k

/-- The dataset `X` with every sample point reflected through corner `b`. -/
def reflectSample {d n : ℕ} (b : Corner d) (X : Fin n → Fin d → ℝ) : Fin n → Fin d → ℝ :=
  fun i => reflectPoint b (X i)

/-- `xorCorner` is commutative. -/
theorem xorCorner_comm {d : ℕ} (c b : Corner d) : xorCorner c b = xorCorner b c := by
  funext k
  unfold xorCorner
  exact Bool.xor_comm (c k) (b k)

/-- `xorCorner` is associative. -/
theorem xorCorner_assoc {d : ℕ} (a b c : Corner d) :
    xorCorner (xorCorner a b) c = xorCorner a (xorCorner b c) := by
  funext k
  unfold xorCorner
  simp

/-- Reflection through `b` is an involution of the corner set: `c ⊕ b ⊕ b = c`. -/
theorem xorCorner_involutive {d : ℕ} (b : Corner d) : Function.Involutive (xorCorner b) := by
  intro c
  funext k
  unfold xorCorner
  by_cases hbk : b k <;> by_cases hck : c k <;> simp [hbk, hck]

/-- Reflecting twice through the same corner is the identity on points. -/
theorem reflectPoint_involutive {d : ℕ} (b : Corner d) : Function.Involutive (reflectPoint b) := by
  intro x
  funext k
  by_cases hbk : b k <;> simp [reflectPoint, hbk]

/-- Reflection through `b` maps the unit cube into itself. -/
theorem reflectPoint_mem_unitCube {d : ℕ} (b : Corner d) {x : Fin d → ℝ}
    (hx : x ∈ unitCube d) : reflectPoint b x ∈ unitCube d := by
  rw [unitCube] at hx ⊢
  intro k _
  by_cases hbk : b k
  · simp only [reflectPoint, hbk, ite_true]
    have hxk : x k ∈ Set.Icc (0 : ℝ) 1 := hx k (Set.mem_univ k)
    exact ⟨by linarith [hxk.1, hxk.2], by linarith [hxk.1, hxk.2]⟩
  · simp only [reflectPoint, hbk]
    exact hx k (Set.mem_univ k)

/-- Reflection through `b` preserves `InCube`: a dataset in the unit cube
    stays in the unit cube after reflection. -/
theorem InCube_reflect {d n : ℕ} (b : Corner d) {X : Fin n → Fin d → ℝ} (hX : InCube X) :
    InCube (reflectSample b X) := by
  intro i k
  change reflectPoint b (X i) k ∈ Set.Icc (0 : ℝ) 1
  have hpt : X i ∈ unitCube d := by
    rw [unitCube]
    intro k _
    exact hX i k
  exact reflectPoint_mem_unitCube b hpt k (Set.mem_univ k)

/-- The fundamental coordinate transfer: reflecting a point through `b` and
    then taking the `c`-reflected coordinate equals taking the
    `c ⊕ b`-reflected coordinate. -/
theorem reflectCoord_reflectPoint {d : ℕ} (c b : Corner d) (x : Fin d → ℝ) (k : Fin d) :
    reflectCoord c (reflectPoint b x) k = reflectCoord (xorCorner c b) x k := by
  unfold reflectCoord reflectPoint xorCorner
  by_cases hbk : b k <;> by_cases hck : c k <;> simp [hbk, hck]

/-- The `c`-corner comparison can be read as a coordinate-wise comparison
    of the `c`-reflected points: `cornerLe c a x` iff every reflected
    coordinate of `a` is ≤ the reflected coordinate of `x`. -/
theorem cornerLe_iff_reflectCoord_le {d : ℕ} (c : Corner d) (a x : Fin d → ℝ) :
    cornerLe c a x ↔ ∀ k : Fin d, reflectCoord c a k ≤ reflectCoord c x k := by
  unfold cornerLe
  apply forall_congr'
  intro k
  by_cases hck : c k
  · unfold reflectCoord
    simp [hck]
    constructor <;> intro h <;> linarith
  · unfold reflectCoord
    simp [hck]

/-- Reflecting both the sample point and the evaluation point through `b`
    transfers the `c`-corner comparison to the `c ⊕ b`-corner comparison. -/
theorem cornerLe_reflect_iff {d : ℕ} (c b : Corner d) (a x : Fin d → ℝ) :
    cornerLe c (reflectPoint b a) (reflectPoint b x) ↔ cornerLe (xorCorner c b) a x := by
  rw [cornerLe_iff_reflectCoord_le c (reflectPoint b a) (reflectPoint b x),
    cornerLe_iff_reflectCoord_le (xorCorner c b) a x]
  apply forall_congr'
  intro k
  rw [reflectCoord_reflectPoint c b a k, reflectCoord_reflectPoint c b x k]

/-- Reflecting only the sample point through `b` moves the reflection onto
    the evaluation point: `cornerLe c (reflectPoint b a) x` iff
    `cornerLe (c ⊕ b) a (reflectPoint b x)`. -/
theorem cornerLe_reflect_left {d : ℕ} (c b : Corner d) (a x : Fin d → ℝ) :
    cornerLe c (reflectPoint b a) x ↔ cornerLe (xorCorner c b) a (reflectPoint b x) := by
  have h := cornerLe_reflect_iff c b a (reflectPoint b x)
  rwa [reflectPoint_involutive b x] at h

/-- The reflected empirical CDF at corner `c`, evaluated at `x`, equals the
    original empirical CDF at corner `c ⊕ b`, evaluated at the reflected
    point. -/
theorem edf_reflect {d n : ℕ} (c b : Corner d) (X : Fin n → Fin d → ℝ) (x : Fin d → ℝ) :
    edf c (reflectSample b X) x = edf (xorCorner c b) X (reflectPoint b x) := by
  unfold edf
  apply congrArg (fun s : ℝ => s / (n : ℝ))
  apply congrArg (fun s : ℕ => (s : ℝ))
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  change cornerLe c (reflectPoint b (X i)) x ↔ cornerLe (xorCorner c b) (X i) (reflectPoint b x)
  exact cornerLe_reflect_left c b (X i) x

/-- The theoretical corner CDF obeys the same transfer: the `c`-corner CDF
    at a reflected point equals the `c ⊕ b`-corner CDF at the original
    point. -/
theorem cornerCdf_reflect {d : ℕ} (c b : Corner d) (x : Fin d → ℝ) :
    cornerCdf c (reflectPoint b x) = cornerCdf (xorCorner c b) x := by
  unfold cornerCdf
  apply Finset.prod_congr rfl
  intro k _
  unfold reflectPoint xorCorner
  by_cases hbk : b k <;> by_cases hck : c k <;> simp [hbk, hck]

/-- The squared-EDF pair factor is reflection-covariant: reflecting both
    points through `b` moves the reflection onto the corner. -/
theorem pairFactorGen_reflect {d : ℕ} (c b : Corner d) (a b0 : Fin d → ℝ) :
    pairFactorGen c (reflectPoint b a) (reflectPoint b b0) =
      pairFactorGen (xorCorner c b) a b0 := by
  unfold pairFactorGen
  apply Finset.prod_congr rfl
  intro k _
  rw [reflectCoord_reflectPoint c b a k, reflectCoord_reflectPoint c b b0 k]

/-- The cross (EDF·CDF) factor is reflection-covariant. -/
theorem crossFactorGen_reflect {d : ℕ} (c b : Corner d) (a : Fin d → ℝ) :
    crossFactorGen c (reflectPoint b a) = crossFactorGen (xorCorner c b) a := by
  unfold crossFactorGen
  apply Finset.prod_congr rfl
  intro k _
  rw [reflectCoord_reflectPoint c b a k]

/-- The corner Cramér–von Mises functional is reflection-covariant:
    `cvmAtCorner c (reflectSample b X) = cvmAtCorner (c ⊕ b) X`, via the
    computing formula. -/
theorem cvmAtCorner_reflect {d n : ℕ} (c b : Corner d) (X : Fin n → Fin d → ℝ)
    (hX : InCube X) :
    cvmAtCorner c (reflectSample b X) = cvmAtCorner (xorCorner c b) X := by
  rw [cvmAtCorner_computing_formula c (reflectSample b X) (InCube_reflect b hX),
    cvmAtCorner_computing_formula (xorCorner c b) X hX]
  simp_rw [reflectSample, pairFactorGen_reflect c b, crossFactorGen_reflect c b]

/-- **Main result.** `omegaBarSqD` is invariant under reflection of the data
    through any corner `b` of the unit cube. -/
theorem omegaBarSqD_reflection_invariant {d n : ℕ} (b : Corner d) (X : Fin n → Fin d → ℝ)
    (hX : InCube X) :
    omegaBarSqD (reflectSample b X) = omegaBarSqD X := by
  unfold omegaBarSqD
  simp_rw [show ∀ c : Corner d,
      cvmAtCorner c (reflectSample b X) = cvmAtCorner (xorCorner c b) X
    from fun c => cvmAtCorner_reflect c b X hX]
  unfold zimmermanAvg
  apply congrArg (fun s : ℝ => s / 2 ^ d)
  apply Fintype.sum_bijective (xorCorner b) (xorCorner_involutive b).bijective
    (fun c : Corner d => cvmAtCorner (xorCorner c b) X)
    (fun c : Corner d => cvmAtCorner c X)
  intro c
  rw [xorCorner_comm]

/-- **d=2 regression.** At `d = 2` the reflection-invariance theorem is
    consistent with Zimmerman's (1993) eq. (3) closed form: reflecting the
    data does not change the eq.-(3) value. This is the `D2ZimmermanFullRegressionTheorem`
    side of the WP1 acceptance test. -/
theorem omegaBarSqD_reflection_invariant_eq_zimmerman_d2 {n : ℕ} (b : Corner 2)
    (X : Fin n → Fin 2 → ℝ) (hX : InCube X) :
    (n : ℝ) * omegaBarSqD (reflectSample b X) =
      (1 / (4 * (n : ℝ))) * ∑ i : Fin n, ∑ j : Fin n,
        (1 - |X i 0 - X j 0|) * (1 - |X i 1 - X j 1|)
      - (1 / 2) * ∑ i : Fin n, (X i 0 ^ 2 - X i 0 - 1 / 2) * (X i 1 ^ 2 - X i 1 - 1 / 2)
      + (n : ℝ) / 9 := by
  rw [omegaBarSqD_reflection_invariant b X hX]
  exact omegaBarSqD_eq_zimmerman_eq3 X hX

end SteinGate
