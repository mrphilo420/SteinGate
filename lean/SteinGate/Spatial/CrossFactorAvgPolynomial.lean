/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# `crossFactorAvg` as a multivariate polynomial, and its non-degeneracy

Plan-id: SB-SAC-B3 (`SteinGate` – `SpatialAsymptotics`, bootstrap strand)

**Purpose.** Connects `crossFactorAvg` (`GeneralDCvMOmegaBarComputingFormula.lean`,
one ingredient of `omegaBarSqD`'s computing formula) to an actual
`MvPolynomial (Fin d) ℝ` term, and shows that polynomial is genuinely
non-constant. Combined with `mvPolynomial_ae_ne_zero_of_ne_zero`
(`MvPolynomialMeasureZero.lean`), this gives: for `d > 0`, the set of points
where `crossFactorAvg` takes *any* fixed value is Lebesgue-null
(`crossFactorAvg_ae_ne`). Since `omegaBarSqD X = 1/2^d - 2·crossFactorAvg (X 0)
+ (1/3)^d` for `n = 1` data points (`pairFactorAvg_diag` collapses the pair
term to a constant, leaving only `crossFactorAvg`), this fully discharges
atomlessness of `omegaBarSqD`'s own pushforward law in the `n = 1` case — a
first concrete instance of the `hAtomless` obstruction flagged in
`ToroidalShiftBootstrap.lean`.

**What this file does NOT yet establish**: the general-`n` case, where the
off-diagonal (`i ≠ j`) pair terms in `omegaBarSqD`'s computing formula bring
back genuine `max` kinks (piecewise polynomial, not polynomial) — that still
needs a polytope decomposition on top of what's proved here. Nor does this
file connect `crossFactorAvg_ae_ne` back to the toroidal shift bootstrap's
actual `hAtomless` hypothesis (`allStats_rand_no_ties`,
`ToroidalShiftBootstrap.lean`) — that composition (with the joint-uniform
bundling map `hJoint`) is separate, not-yet-started work.

**Proof route.**
1. `reflectCoordPoly`/`crossFactorGenPoly`/`crossFactorAvgPoly`: literal
   `MvPolynomial` transcriptions of `reflectCoord`/`crossFactorGen`/
   `crossFactorAvg` (the `if`/`∏`/`∑`/division-by-a-constant structure
   carries over directly — no `max` is involved, unlike `pairFactorGen`).
2. `eval_crossFactorAvgPoly`: the transcription is faithful
   (`eval a (crossFactorAvgPoly d) = crossFactorAvg a`), via the eval ring
   homomorphism's standard `eval_add`/`eval_mul`/`eval_prod`/`eval_sum`/
   `eval_C`/`eval_X` lemmas.
3. `crossFactorAvg_zero`/`crossFactorAvg_half`: explicit closed-form
   evaluations at the all-`0` and all-`1/2` points. At `a = 0`,
   `reflectCoord c 0 k = 1` if `c k` else `0`, so `crossFactorGen c 0 = 0`
   unless `c` is the all-`false` corner (`Finset.sum_eq_single` isolates the
   one surviving term), giving `crossFactorAvg 0 = (1/2)^d / 2^d`. At
   `a = 1/2`, `reflectCoord c (1/2) k = 1/2` *regardless* of `c k`, so every
   corner contributes the same term, giving `crossFactorAvg (1/2) = (3/8)^d`.
4. `crossFactorAvg_not_const`: for `d > 0`, `(3/8)^d ≠ (1/2)^d/2^d = (1/4)^d`
   (distinct positive bases, `pow_lt_pow_left₀`) — so `crossFactorAvg` is not
   the constant function, hence `crossFactorAvgPoly d` is not the constant
   polynomial `C K` for *any* `K` (a polynomial that took the same value
   everywhere would have equal evaluations at these two points).
5. `crossFactorAvg_ae_ne`: apply `mvPolynomial_ae_ne_zero_of_ne_zero` to
   `crossFactorAvgPoly d - C K ≠ 0` (step 4), transported back to
   `crossFactorAvg` via step 2. -/
import SteinGate.CvM.GeneralDCvMOmegaBarComputingFormula
import SteinGate.Spatial.MvPolynomialMeasureZero

open MeasureTheory MvPolynomial SteinGate

namespace SteinGate

/-- Polynomial transcription of `reflectCoord`: `if c k then 1 - X k else X k`. -/
noncomputable def reflectCoordPoly {d : ℕ} (c : Corner d) (k : Fin d) : MvPolynomial (Fin d) ℝ :=
  if c k then 1 - X k else X k

/-- Polynomial transcription of `crossFactorGen` (no `max`, unlike `pairFactorGen`,
so this carries over to `MvPolynomial` directly). -/
noncomputable def crossFactorGenPoly {d : ℕ} (c : Corner d) : MvPolynomial (Fin d) ℝ :=
  ∏ k : Fin d, (C (1/2 : ℝ) * (1 - (reflectCoordPoly c k) ^ 2))

/-- Polynomial transcription of `crossFactorAvg`. -/
noncomputable def crossFactorAvgPoly (d : ℕ) : MvPolynomial (Fin d) ℝ :=
  C (1 / (2:ℝ) ^ d) * ∑ c : Corner d, crossFactorGenPoly c

theorem eval_reflectCoordPoly {d : ℕ} (c : Corner d) (a : Fin d → ℝ) (k : Fin d) :
    eval a (reflectCoordPoly c k) = reflectCoord c a k := by
  unfold reflectCoordPoly reflectCoord
  by_cases h : c k <;> simp [h]

theorem eval_crossFactorGenPoly {d : ℕ} (c : Corner d) (a : Fin d → ℝ) :
    eval a (crossFactorGenPoly c) = crossFactorGen c a := by
  unfold crossFactorGenPoly crossFactorGen
  rw [eval_prod]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [eval_mul, eval_C, eval_sub, map_one, eval_pow, eval_reflectCoordPoly]
  ring

/-- **The polynomial transcription is faithful.** -/
theorem eval_crossFactorAvgPoly (d : ℕ) (a : Fin d → ℝ) :
    eval a (crossFactorAvgPoly d) = crossFactorAvg a := by
  unfold crossFactorAvgPoly crossFactorAvg
  rw [eval_mul, eval_C, eval_sum, Finset.sum_congr rfl (fun c _ => eval_crossFactorGenPoly c a)]
  ring

/-- At the all-`0` point, `reflectCoord c 0 k = if c k then 1 else 0`, so
`crossFactorGen c 0` vanishes unless `c` is the all-`false` corner (a `0`
factor appears wherever `c k = true`); the surviving term gives `(1/2)^d`. -/
theorem crossFactorAvg_zero (d : ℕ) :
    crossFactorAvg (d := d) (fun _ => (0:ℝ)) = (1/2:ℝ)^d / 2^d := by
  unfold crossFactorAvg
  congr 1
  have hsum : ∑ c : Corner d, crossFactorGen c (fun _ => (0:ℝ))
      = crossFactorGen (d := d) (fun _ => false) (fun _ => (0:ℝ)) := by
    apply Finset.sum_eq_single
    · intro c _ hc
      unfold crossFactorGen reflectCoord
      obtain ⟨k, hk⟩ : ∃ k, c k = true := by
        by_contra h
        push Not at h
        exact hc (funext (fun k => by simpa using h k))
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  unfold crossFactorGen reflectCoord
  simp

/-- At the all-`1/2` point, `reflectCoord c (1/2) k = 1/2` regardless of `c k`,
so every corner contributes the identical term `(3/8)^d`. -/
theorem crossFactorAvg_half (d : ℕ) :
    crossFactorAvg (d := d) (fun _ => (1/2:ℝ)) = (3/8:ℝ)^d := by
  unfold crossFactorAvg
  have hterm : ∀ c : Corner d, crossFactorGen c (fun _ => (1/2:ℝ)) = (3/8:ℝ)^d := by
    intro c
    unfold crossFactorGen reflectCoord
    have h38 : ∀ k : Fin d, (1 - (if c k then (1:ℝ) - 1/2 else (1/2:ℝ))^2) / 2 = 3/8 := by
      intro k
      by_cases h : c k <;> simp [h] <;> ring
    simp_rw [h38]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun c _ => hterm c)]
  have hcardCorner : Fintype.card (Corner d) = 2 ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [Finset.sum_const, Finset.card_univ, hcardCorner, nsmul_eq_mul]
  have hcard : (2:ℝ)^d ≠ 0 := by positivity
  field_simp
  norm_cast

/-- **`crossFactorAvg` is not a constant function** (for `d > 0`): its values at
the all-`0` and all-`1/2` points differ, since `(3/8)^d ≠ (1/4)^d` for `d ≥ 1`
(distinct positive bases raised to the same positive power). -/
theorem crossFactorAvg_not_const (d : ℕ) (hd : 0 < d) :
    crossFactorAvg (d := d) (fun _ => (1/2:ℝ)) ≠ crossFactorAvg (d := d) (fun _ => (0:ℝ)) := by
  rw [crossFactorAvg_half, crossFactorAvg_zero]
  have hne : (1/4:ℝ) < 3/8 := by norm_num
  have hpow_eq : ((1:ℝ)/2)^d/2^d = (1/4:ℝ)^d := by
    rw [div_eq_mul_inv, ← inv_pow, ← mul_pow]
    norm_num
  rw [hpow_eq]
  exact ne_of_gt (pow_lt_pow_left₀ hne (by norm_num) (Nat.pos_iff_ne_zero.mp hd))

/-- **`crossFactorAvgPoly d` is not the constant polynomial `C K`**, for any `K`
(`d > 0`): a constant polynomial evaluates to the same value everywhere,
contradicting `crossFactorAvg_not_const`. -/
theorem crossFactorAvgPoly_ne_C (d : ℕ) (hd : 0 < d) (K : ℝ) :
    crossFactorAvgPoly d ≠ C K := by
  intro h
  apply crossFactorAvg_not_const d hd
  rw [← eval_crossFactorAvgPoly, ← eval_crossFactorAvgPoly, h]
  simp

theorem crossFactorAvgPoly_sub_C_ne_zero (d : ℕ) (hd : 0 < d) (K : ℝ) :
    crossFactorAvgPoly d - C K ≠ 0 :=
  sub_ne_zero.mpr (crossFactorAvgPoly_ne_C d hd K)

/-- **The set of data points where `crossFactorAvg` takes any fixed value `K` is
Lebesgue-null**, for `d > 0`. Consequence of `crossFactorAvgPoly` being a genuine,
non-constant polynomial plus `mvPolynomial_ae_ne_zero_of_ne_zero`. In particular
(`K = (1/2^d + (1/3)^d - c)/2`), this discharges atomlessness of `omegaBarSqD`'s
own pushforward law at `n = 1` for any fixed comparison value `c`, since
`omegaBarSqD X = 1/2^d - 2·crossFactorAvg (X 0) + (1/3)^d` there
(`pairFactorAvg_diag` collapses the pair term to a constant). -/
theorem crossFactorAvg_ae_ne (d : ℕ) (hd : 0 < d) (K : ℝ) :
    (Measure.pi fun _ : Fin d => (volume : Measure ℝ))
      {a : Fin d → ℝ | crossFactorAvg a = K} = 0 := by
  have hpoly := mvPolynomial_ae_ne_zero_of_ne_zero d (crossFactorAvgPoly d - C K)
    (crossFactorAvgPoly_sub_C_ne_zero d hd K)
  have hset_eq : {a : Fin d → ℝ | crossFactorAvg a = K}
      = {a : Fin d → ℝ | eval a (crossFactorAvgPoly d - C K) = 0} := by
    ext a
    simp [eval_crossFactorAvgPoly, sub_eq_zero]
  rw [hset_eq]
  exact hpoly

end SteinGate
