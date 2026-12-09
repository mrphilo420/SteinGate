/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Item 23 — "Power increases with dimension d": the population signal ω̄²_{d,∞}

**Background.** Paper #11's §3.10 (Table 3) reports — purely empirically — that
for the coordinate-independent alternatives `Beta(α₀,α₀)^d` (`α₀ ∈ {0.5, 2.0}`,
`d = 1, 2, 3`), the empirical power of `n·ω̄²_d` at level 0.05 increases with `d`.
The natural theoretical core of such a claim is the *limiting signal*

    ω̄²_{d,∞}(G) = (1/2^d) · Σ_{c ∈ Corner d} ∫_{[0,1]^d} (F^c(x) − F₀^c(x))² dx,

the `n → ∞` limit of `ω̄²_d` under i.i.d. sampling from a coordinate-independent
alternative with marginal CDF `G` (here `F^c(x) = ∏ₖ G_c(xₖ)` is the corner-`c`
CDF of the alternative, `G_c = G` on "low" coordinates and `1 − G` on "high"
coordinates, and `F₀^c` is the uniform corner-`c` CDF `cornerCdf`).

**What this file proves (sorry-free).**

1. `cornerSum_prod` — the corner-orbit factorization identity: a sum over the
   `2^d` corners of a per-coordinate product factors as a product over
   coordinates of per-coordinate sums; this is the algebraic engine behind the
   closed form for the corner *average*.

2. `popCvmAtCorner_product_factorizes` — for a coordinate-independent
   alternative with marginal CDF `G`, the corner-`c` population CvM functional
   factors per coordinate:

       popCvmAtCornerMarginal c G = ∏ₖ ∫₀¹ u_{c,k}(t)² dt
                          − 2 · ∏ₖ ∫₀¹ u_{c,k}(t) · v_k(t) dt
                          + ∏ₖ ∫₀¹ v_k(t)² dt

   where `u_{c,k} = (if c k then 1 − G else G)` and
   `v_k = (if c k then 1 − t else t)`. (Note: the naive statement
   `∫(∏u − ∏v)² = ∏∫(u − v)²` is FALSE; the expansion `(∏u − ∏v)² =
   ∏u² − 2∏uv + ∏v²` is the correct factorization.)

3. `popSignal_product_closedForm` — the corner average of the factorization:
   for any measurable `G` with values in `[0,1]` on `[0,1]`,

       ω̄²_{d,∞}(G) = ∏ₖ (∫G² + ∫(1−G)²)/2
                    − 2 · ∏ₖ (∫tG + ∫(1−t)(1−G))/2
                    + 3^{−d}.

4. `popSignal_symmetric_closedForm` — for a CDF `G` symmetric about 1/2
   (`G(1−t) = 1 − G(t)` on `[0,1]`, e.g. every `Beta(α,α)`), the two branches
   coincide per coordinate, so the signal is *corner-independent* and

       ω̄²_{d,∞}(G) = a^d − 2·b^d + 3^{−d},   a = ∫₀¹ G²,  b = ∫₀¹ t·G(t).

5. `popSignal_powCdf` — the exact closed form for the power-CDF family
   `G(t) = t^α` (`α : ℕ`):

       ω̄²_{d,∞}(t^α) = A^d − 2·B^d + 3^{−d},
       A = 1/2 − 1/(α+1) + 1/(2α+1),
       B = 1/4 − 1/(2(α+1)) + 1/(α+2).

6. `popSignal_beta22` — the exact closed form for `Beta(2,2)`:
   `ω̄²_{d,∞} = (13/35)^d − 2·(7/20)^d + 3^{−d}` (since `a = ∫(3t²−2t³)² = 13/35`,
   `b = ∫t(3t²−2t³) = 7/20`).

7. **The monotonicity claim fails.** `popSignal_beta22_two_lt_one` and
   `popSignal_powCdf_two_lt_one` prove, with exact rational arithmetic, that
   `ω̄²_{2,∞} < ω̄²_{1,∞}` for `Beta(2,2)` and for `G(t) = t²`. The signal is
   *not* monotone increasing in `d`; `popSignal_symmetric_increment` gives the
   exact increment formula `ω̄²_{d+1} − ω̄²_d = −a^d(1−a) + 2b^d(1−b) − c^d(1−c)`
   whose sign is not always positive (it is negative at `Beta(2,2)`, `d = 1`).

**Honest boundary (what remains empirical).** Table 3's power increase with `d`
is real (it is reproduced by Monte Carlo with the computing formula from
`GeneralDCvMOmegaBarComputingFormula.lean`) but it is NOT explained by the
limiting signal, which *decreases* in `d` for every family tested here. The
mechanism is on the null side: `E₀[ω̄²_d] = (2^{−d} − 3^{−d})/n` and the null
standard deviation also shrink with `d`, at a rate that outpaces the signal's
decay (Monte Carlo at `n = 100`, `Beta(2,2)^d`: standardized shift
`(E₁ − E₀)/sd₀ ≈ 2.96, 5.33, 7.79` for `d = 1, 2, 3`). Formalizing the null
variance of `ω̄²_d` (fourth moments / Hoeffding decomposition of `pairFactorAvg`)
is open; the paper itself declares the exact null law as Monte Carlo–calibrated.
-/
import Mathlib
import SteinGate.CvM.CornerSymmetrization
import SteinGate.CvM.GeneralDCvM

open MeasureTheory intervalIntegral SteinGate
open scoped BigOperators

namespace SteinGate

/-- The corner-`c`-oriented theoretical CDF of the coordinate-independent
    alternative with marginal CDF `G`: `∏ₖ G_c(xₖ)` where `G_c` is `G` on
    "low" coordinates (`c k = false`) and `1 − G` on "high" coordinates
    (`c k = true`). This is `P(X ≤_c x)` for `X ~ G^d`. -/
noncomputable def cornerAltCdf {d : ℕ} (c : Corner d) (G : ℝ → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∏ k : Fin d, if c k then 1 - G (x k) else G (x k)

/-- The population (limiting, `n = ∞`) corner-`c` Cramér–von Mises functional
    for the coordinate-independent alternative with marginal CDF `G`:
    `∫_{[0,1]^d} (F^c − F₀^c)²`, the a.s. limit of `cvmAtCorner` under i.i.d.
    sampling from `G^d`. -/
noncomputable def popCvmAtCornerMarginal {d : ℕ} (c : Corner d) (G : ℝ → ℝ) : ℝ :=
  ∫ x in unitCube d, (cornerAltCdf c G x - cornerCdf c x) ^ 2

/-- The population signal `ω̄²_{d,∞}(G)`: the corner-orbit average (Zimmerman
    normalization, `/ 2^d`) of the population corner-CvM functional, for the
    coordinate-independent alternative with marginal CDF `G`. This is the
    `n → ∞` limit of the statistic `omegaBarSqD` (paper #11, eq. 2) under
    i.i.d. sampling from `G^d`. -/
noncomputable def popSignal {d : ℕ} (G : ℝ → ℝ) : ℝ :=
  (∑ c : Corner d, popCvmAtCornerMarginal c G) / 2 ^ d

/-- The power-CDF family `G(t) = t^α`, `α : ℕ`: the CDF of `Beta(1,α+1)` on
    `[0,1]`, a coordinate-independent alternative whose signal has an exact
    closed form (see `popSignal_powCdf`). -/
noncomputable def powCdf (α : ℕ) : ℝ → ℝ := fun t => t ^ α

/-- The `Beta(2,2)` CDF on `[0,1]`: `G(t) = 3t² − 2t³`. The symmetric-family
    closed form `popSignal_symmetric_closedForm` applies, and the resulting
    signal is *exactly* `(13/35)^d − 2·(7/20)^d + 3^{−d}` — the counterexample
    to monotonicity used in `popSignal_beta22_two_lt_one`. -/
noncomputable def beta22 : ℝ → ℝ := fun t => 3 * t ^ 2 - 2 * t ^ 3

/-- The corner-orbit factorization: a sum over all `2^d` corners of a
    per-coordinate product `∏ₖ (if c k then xₖ else yₖ)` equals the product
    over coordinates of the per-coordinate sums `xₖ + yₖ`. This is the
    algebraic engine behind every closed form in this file: corner *averages*
    of per-coordinate products reduce to products of per-coordinate averages.
    Proved via `Finset.prod_univ_sum` (the `Fin d → Bool` corners are exactly
    the elements of the `Fintype.piFinset` of the per-coordinate `Bool`
    universe). -/
lemma cornerSum_prod (d : ℕ) (x y : Fin d → ℝ) :
    (∑ c : Fin d → Bool, ∏ k : Fin d, (if c k then x k else y k)) = ∏ k : Fin d, (x k + y k) := by
  classical
  have hsum : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      (x k + y k) = ∑ j : Bool, (if j then x k else y k) := by
    intro k _
    rw [Fintype.sum_bool]
    simp
  rw [Finset.prod_congr rfl hsum]
  rw [Finset.prod_univ_sum (t := fun _ : Fin d => (Finset.univ : Finset Bool))
    (f := fun k b => if b then x k else y k)]
  have hpi : Fintype.piFinset (fun _ : Fin d => (Finset.univ : Finset Bool))
      = (Finset.univ : Finset (Fin d → Bool)) := by
    ext c; simp [Fintype.mem_piFinset]
  rw [hpi]

/-- The corner-orbit average (Zimmerman `/2^d` normalization) of the
    per-coordinate product is the product of the per-coordinate averages:
    `(Σ_c ∏ₖ (if c k then xₖ else yₖ)) / 2^d = ∏ₖ (xₖ + yₖ)/2`. -/
private lemma zimmermanAvg_prod (d : ℕ) (x y : Fin d → ℝ) :
    (∑ c : Fin d → Bool, ∏ k : Fin d, (if c k then x k else y k)) / (2:ℝ)^d
      = ∏ k : Fin d, (x k + y k) / 2 := by
  rw [cornerSum_prod]
  have htwo : (2:ℝ)^d = ∏ k : Fin d, (2:ℝ) := by
    rw [Finset.prod_const]
    simp
  rw [htwo, ← Finset.prod_div_distrib]

/-- `∫₀¹ (∏ₖ xₖ)² dx = 3^{−d}`-style normalization helper: dividing a product
    of per-coordinate sums by `2^d` distributes the division per coordinate. -/
private lemma prod_div_two_pow (d : ℕ) (a b : Fin d → ℝ) :
    (∏ k : Fin d, (a k + b k)) / (2:ℝ)^d = ∏ k : Fin d, (a k + b k) / 2 := by
  have htwo : (2:ℝ)^d = ∏ k : Fin d, (2:ℝ) := by
    rw [Finset.prod_const]
    simp
  rw [htwo, ← Finset.prod_div_distrib]

/-- `∫_{[0,1]} t^m dt = 1/(m+1)`, for natural `m`. -/
private lemma int_t_pow (m : ℕ) : (∫ t in Set.Icc (0:ℝ) 1, t ^ m) = (1:ℝ) / (m + 1) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [integral_pow]
  norm_num

/-- `∫_{[0,1]} t^m · t dt = 1/(m+2)`, for natural `m`. -/
private lemma int_t_mul_t (m : ℕ) : (∫ t in Set.Icc (0:ℝ) 1, t ^ m * t) = (1:ℝ) / (m + 2) := by
  have hrew : (fun t : ℝ => t ^ m * t) = fun t => t ^ (m + 1) := by
    funext t
    rw [← pow_succ]
  rw [hrew]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [integral_pow]
  norm_num
  ring

/-- Change of variables `t ↦ 1 − t` on `[0,1]` (measure-preserving involution):
    `∫₀¹ f(1−t) dt = ∫₀¹ f(t) dt`, for any (not necessarily integrable) `f`. -/
private lemma int_sub_left_Icc (f : ℝ → ℝ) :
    (∫ t in Set.Icc (0:ℝ) 1, f (1 - t)) = ∫ t in Set.Icc (0:ℝ) 1, f t := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [intervalIntegral.integral_comp_sub_left f 1]
  norm_num

/-- Polynomials are interval-integrable on `[0,1]`: `t ↦ t^n`. -/
private lemma intervalInt_pow (n : ℕ) :
    IntervalIntegrable (fun x : ℝ => x ^ n) volume (0:ℝ) 1 :=
  Continuous.intervalIntegrable (by fun_prop) _ _

/-- Constants are interval-integrable on `[0,1]`. -/
private lemma intervalInt_const (c : ℝ) :
    IntervalIntegrable (fun _ : ℝ => c) volume (0:ℝ) 1 := by
  simp [intervalIntegrable_const (μ := volume) (a := (0:ℝ)) (b := 1) (c := c)]

/-- The identity is interval-integrable on `[0,1]`. -/
private lemma intervalInt_id :
    IntervalIntegrable (fun x : ℝ => x) volume (0:ℝ) 1 := by
  simp [intervalIntegrable_id (μ := volume) (a := (0:ℝ)) (b := 1)]

/-- `∫₀¹ (1 − t^α)² dt = 1 − 2/(α+1) + 1/(2α+1)`, for natural `α`. -/
private lemma int_sq_minus_pow (α : ℕ) :
    (∫ t in Set.Icc (0:ℝ) 1, (1 - t^α)^2) = (1:ℝ) - 2/(α+1) + 1/(2*α+1) := by
  have hsq : ∀ t : ℝ, (1 - t^α)^2 = 1 - 2 * t^α + t^(2*α) := by
    intro t
    have hpow : (t^α)^2 = t^(2*α) := by
      calc
        (t^α)^2 = t^(α*2) := (pow_mul t α 2).symm
        _ = t^(2*α) := by rw [Nat.mul_comm]
    calc
      (1 - t^α)^2 = 1 - 2 * t^α + (t^α)^2 := by ring
      _ = 1 - 2 * t^α + t^(2*α) := by rw [hpow]
  simp_rw [hsq]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have h1 : ∫ x in (0:ℝ)..1, (1 - 2 * x^α) + x^(2*α) =
      (∫ x in (0:ℝ)..1, (1 - 2 * x^α)) + ∫ x in (0:ℝ)..1, x^(2*α) :=
    intervalIntegral.integral_add (f := fun x : ℝ => 1 - 2 * x^α) (g := fun x => x^(2*α))
      (Continuous.intervalIntegrable (by fun_prop) _ _) (intervalInt_pow (2 * α))
  have h2 : ∫ x in (0:ℝ)..1, (1 - 2 * x^α) =
      (∫ x in (0:ℝ)..1, (1:ℝ)) - ∫ x in (0:ℝ)..1, 2 * x^α :=
    intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun x => 2 * x^α)
      (intervalInt_const 1) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h1, h2]
  simp [integral_pow]
  ring

/-- `∫₀¹ (1 − t^α)·(1 − t) dt = 1/2 − 1/(α+1) + 1/(α+2)`, for natural `α`. -/
private lemma int_mixed (α : ℕ) :
    (∫ t in Set.Icc (0:ℝ) 1, (1 - t^α) * (1 - t)) = (1:ℝ)/2 - 1/(α+1) + 1/(α+2) := by
  have hmix : ∀ t : ℝ, (1 - t^α) * (1 - t) = 1 - t - t^α + t^(α+1) := by
    intro t
    rw [pow_succ]
    ring
  simp_rw [hmix]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have h1 : ∫ x in (0:ℝ)..1, ((1 - x) - x^α) + x^(α+1) =
      (∫ x in (0:ℝ)..1, ((1 - x) - x^α)) + ∫ x in (0:ℝ)..1, x^(α+1) :=
    intervalIntegral.integral_add (f := fun x : ℝ => (1 - x) - x^α) (g := fun x => x^(α+1))
      (Continuous.intervalIntegrable (by fun_prop) _ _) (intervalInt_pow (α + 1))
  have h2 : ∫ x in (0:ℝ)..1, ((1 - x) - x^α) =
      (∫ x in (0:ℝ)..1, (1 - x)) - ∫ x in (0:ℝ)..1, x^α :=
    intervalIntegral.integral_sub (f := fun x : ℝ => 1 - x) (g := fun x => x^α)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (intervalInt_pow α)
  have h3 : ∫ x in (0:ℝ)..1, (1 - x) =
      (∫ x in (0:ℝ)..1, (1:ℝ)) - ∫ x in (0:ℝ)..1, x :=
    intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun x => x)
      (intervalInt_const 1) intervalInt_id
  rw [h1, h2, h3]
  simp [integral_pow]
  ring

/-- `∫₀¹ 1 dt = 1`. -/
private lemma int_one : (∫ _ in Set.Icc (0:ℝ) 1, (1:ℝ)) = 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [intervalIntegral.integral_const]
  norm_num

/-- `∫₀¹ t² dt = 1/3`. -/
private lemma int_id_sq : (∫ t in Set.Icc (0:ℝ) 1, t^2) = (1:ℝ)/3 := by
  rw [int_t_pow 2]
  norm_num

/-- `∫₀¹ (1 − t)² dt = 1/3`. -/
private lemma int_sub_id_sq : (∫ t in Set.Icc (0:ℝ) 1, (1 - t)^2) = (1:ℝ)/3 := by
  have hsq : ∀ t : ℝ, (1 - t)^2 = 1 - 2*t + t^2 := by intro t; ring
  simp_rw [hsq]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have h1 : ∫ x in (0:ℝ)..1, (1 - 2*x) + x^2 =
      (∫ x in (0:ℝ)..1, (1 - 2*x)) + ∫ x in (0:ℝ)..1, x^2 :=
    intervalIntegral.integral_add (f := fun x : ℝ => 1 - 2 * x) (g := fun x => x^2)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (intervalInt_pow 2)
  have h2 : ∫ x in (0:ℝ)..1, (1 - 2*x) =
      (∫ x in (0:ℝ)..1, (1:ℝ)) - ∫ x in (0:ℝ)..1, 2 * x :=
    intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun x => 2 * x)
      (intervalInt_const 1) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h1, h2]
  rw [intervalIntegral.integral_const_mul, integral_id, integral_pow,
    intervalIntegral.integral_const]
  simp [smul_eq_mul]
  norm_num

/-- The Lebesgue measure on `[0,1]^d`, restricted, factors as a `Measure.pi`
    of per-coordinate restricted Lebesgue measures — the bridge that lets
    `MeasureTheory.integral_fintype_prod_eq_prod` (unconditional Fubini) apply
    to `unitCube`-restricted integrals. -/
private lemma unitCube_restrict_eq_pi (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (unitCube d)
      = Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)) := by
  rw [MeasureTheory.volume_pi (α := fun _ : Fin d => ℝ)]
  exact Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℝ)) (fun _ => Set.Icc (0:ℝ) 1)

/-- For a coordinate-independent alternative with marginal CDF `G`
    (measurable, mapping `[0,1]` into `[0,1]`), the population corner-`c`
    Cramér–von Mises functional factors per coordinate:

    `popCvmAtCornerMarginal c G = ∏ₖ ∫₀¹ u_{c,k}² − 2·∏ₖ ∫₀¹ u_{c,k}·v_k + ∏ₖ ∫₀¹ v_k²`,

    where `u_{c,k}(t) = if c k then 1 − G(t) else G(t)` and
    `v_k(t) = if c k then 1 − t else t` are the per-coordinate factors of the
    corner-oriented alternative CDF `cornerAltCdf c G` and the null CDF
    `cornerCdf c`, respectively.

    Proof route: expand `(∏u − ∏v)² = ∏u² − 2∏uv + ∏v²` pointwise
    (`Finset.prod_pow` / `Finset.prod_mul_distrib` + `ring`); each of the three
    products is bounded by 1 on the cube (since `G` and the identity both map
    `[0,1]` into `[0,1]`), hence integrable; split the integral of the sum
    (`MeasureTheory.integral_add`/`integral_sub`); and route each product
    through the unconditional `MeasureTheory.integral_fintype_prod_eq_prod`
    Fubini lemma via `unitCube_restrict_eq_pi`. -/
theorem popCvmAtCorner_product_factorizes {d : ℕ} (c : Corner d) (G : ℝ → ℝ)
    (hG : Measurable G) (hG1 : ∀ t, t ∈ Set.Icc (0:ℝ) 1 → G t ∈ Set.Icc (0:ℝ) 1) :
    popCvmAtCornerMarginal c G =
      (∏ k : Fin d, (∫ t in Set.Icc (0:ℝ) 1, (if c k then 1 - G t else G t)^2))
      - 2 * (∏ k : Fin d, (∫ t in Set.Icc (0:ℝ) 1,
          (if c k then 1 - G t else G t) * (if c k then 1 - t else t)))
      + (∏ k : Fin d, (∫ t in Set.Icc (0:ℝ) 1, (if c k then 1 - t else t)^2)) := by
  let u : Fin d → (Fin d → ℝ) → ℝ := fun k x => if c k then 1 - G (x k) else G (x k)
  let v : Fin d → (Fin d → ℝ) → ℝ := fun k x => if c k then 1 - x k else x k
  have hF : ∀ x : Fin d → ℝ, cornerAltCdf c G x = ∏ k : Fin d, u k x := by
    intro x
    rfl
  have hF0 : ∀ x : Fin d → ℝ, cornerCdf c x = ∏ k : Fin d, v k x := by
    intro x
    rfl
  have hpointwise : ∀ x : Fin d → ℝ,
      (cornerAltCdf c G x - cornerCdf c x) ^ 2
        = (∏ k : Fin d, (u k x)^2) - 2 * (∏ k : Fin d, (u k x) * (v k x))
          + (∏ k : Fin d, (v k x)^2) := by
    intro x
    rw [hF x, hF0 x]
    have hA : ((∏ k : Fin d, u k x) ^ 2) = ∏ k : Fin d, (u k x)^2 := by
      rw [Finset.prod_pow]
    have hB : (∏ k : Fin d, u k x) * ∏ k : Fin d, v k x = ∏ k : Fin d, u k x * v k x := by
      rw [Finset.prod_mul_distrib]
    have hC : ((∏ k : Fin d, v k x) ^ 2) = ∏ k : Fin d, (v k x)^2 := by
      rw [Finset.prod_pow]
    have hsq : ((∏ k : Fin d, u k x) - ∏ k : Fin d, v k x)^2
        = (∏ k : Fin d, u k x)^2 - 2 * ((∏ k : Fin d, u k x) * ∏ k : Fin d, v k x)
          + (∏ k : Fin d, v k x)^2 := by
      ring
    rw [hsq, hA, hB, hC]
  have hcube_meas : MeasurableSet (unitCube d) := by
    apply MeasurableSet.pi Set.countable_univ
    intro _ _
    exact measurableSet_Icc
  have hcube_fin : volume (unitCube d) < ⊤ := by
    unfold unitCube
    calc volume (Set.pi Set.univ (fun _ : Fin d => Set.Icc (0:ℝ) 1))
        ≤ volume (Set.univ.pi (fun _ : Fin d => Set.Icc (0:ℝ) 1)) := le_refl _
      _ < ⊤ := by
          rw [MeasureTheory.volume_pi_pi]
          apply ENNReal.prod_lt_top
          intro k _
          rw [Real.volume_Icc]
          exact ENNReal.ofReal_lt_top
  haveI hfin_meas : IsFiniteMeasure (volume.restrict (unitCube d)) := by
    constructor
    rw [MeasureTheory.Measure.restrict_apply_univ]
    exact hcube_fin
  have hu_bound : ∀ k x, x ∈ unitCube d → (0:ℝ) ≤ u k x ∧ u k x ≤ 1 := by
    intro k x hx
    have hxk : x k ∈ Set.Icc (0:ℝ) 1 := hx k (Set.mem_univ k)
    unfold u
    by_cases hck : c k
    · rw [ite_eq_left hck]
      constructor
      · linarith [(hG1 (x k) hxk).2]
      · linarith [(hG1 (x k) hxk).1]
    · rw [ite_eq_right hck]
      exact hG1 (x k) hxk
  have hv_bound : ∀ k x, x ∈ unitCube d → (0:ℝ) ≤ v k x ∧ v k x ≤ 1 := by
    intro k x hx
    have hxk : x k ∈ Set.Icc (0:ℝ) 1 := hx k (Set.mem_univ k)
    unfold v
    by_cases hck : c k
    · rw [ite_eq_left hck]
      constructor <;> linarith [hxk.1, hxk.2]
    · rw [ite_eq_right hck]
      exact hxk
  have hu_meas : ∀ k : Fin d, Measurable (u k) := by
    intro k
    unfold u
    by_cases hck : c k
    · simp [hck]
      fun_prop
    · simp [hck]
      fun_prop
  have hv_meas : ∀ k : Fin d, Measurable (v k) := by
    intro k
    unfold v
    by_cases hck : c k
    · simp [hck]
      fun_prop
    · simp [hck]
      fun_prop
  have hI1 : Integrable (fun x => ∏ k : Fin d, (u k x)^2)
      (volume.restrict (unitCube d)) := by
    apply (MemLp.of_bound ?_ 1 ?_).integrable (le_refl 1)
    · exact (Finset.measurable_prod _ (fun k _ => (hu_meas k).pow_const 2)).aestronglyMeasurable
    · rw [MeasureTheory.ae_restrict_iff' hcube_meas]
      refine ae_of_all _ (fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have hnn : (0:ℝ) ≤ ∏ k : Fin d, (u k x)^2 := by
          apply Finset.prod_nonneg
          intro k _
          exact sq_nonneg (u k x)
        linarith
      · apply Finset.prod_le_one₀ (fun k _ => sq_nonneg (u k x))
        intro k _
        exact pow_le_one₀ (hu_bound k x hx).1 (hu_bound k x hx).2
  have hI2 : Integrable (fun x => ∏ k : Fin d, (u k x) * (v k x))
      (volume.restrict (unitCube d)) := by
    apply (MemLp.of_bound ?_ 1 ?_).integrable (le_refl 1)
    · exact (Finset.measurable_prod _ (fun k _ => (hu_meas k).mul (hv_meas k))).aestronglyMeasurable
    · rw [MeasureTheory.ae_restrict_iff' hcube_meas]
      refine ae_of_all _ (fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have hnn : (0:ℝ) ≤ ∏ k : Fin d, (u k x) * (v k x) := by
          apply Finset.prod_nonneg
          intro k _
          exact mul_nonneg (hu_bound k x hx).1 (hv_bound k x hx).1
        linarith
      · apply Finset.prod_le_one₀ (fun k _ => mul_nonneg (hu_bound k x hx).1 (hv_bound k x hx).1)
        intro k _
        exact mul_le_one₀ (hu_bound k x hx).2 (hv_bound k x hx).1 (hv_bound k x hx).2
  have hI3 : Integrable (fun x => ∏ k : Fin d, (v k x)^2)
      (volume.restrict (unitCube d)) := by
    apply (MemLp.of_bound ?_ 1 ?_).integrable (le_refl 1)
    · exact (Finset.measurable_prod _ (fun k _ => (hv_meas k).pow_const 2)).aestronglyMeasurable
    · rw [MeasureTheory.ae_restrict_iff' hcube_meas]
      refine ae_of_all _ (fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have hnn : (0:ℝ) ≤ ∏ k : Fin d, (v k x)^2 := by
          apply Finset.prod_nonneg
          intro k _
          exact sq_nonneg (v k x)
        linarith
      · apply Finset.prod_le_one₀ (fun k _ => sq_nonneg (v k x))
        intro k _
        exact pow_le_one₀ (hv_bound k x hx).1 (hv_bound k x hx).2
  have hstep1 : ∫ x in unitCube d,
      ((∏ k : Fin d, (u k x)^2) - 2 * (∏ k : Fin d, (u k x) * (v k x))
        + (∏ k : Fin d, (v k x)^2))
      = (∫ x in unitCube d, ((∏ k : Fin d, (u k x)^2) - 2 * (∏ k : Fin d, (u k x) * (v k x))))
        + ∫ x in unitCube d, (∏ k : Fin d, (v k x)^2) :=
    MeasureTheory.integral_add (f := fun x =>
        (∏ k : Fin d, (u k x)^2) - 2 * (∏ k : Fin d, (u k x) * (v k x)))
      (g := fun x => ∏ k : Fin d, (v k x)^2) (hI1.sub (hI2.const_mul 2)) hI3
  have hstep2 : ∫ x in unitCube d,
      ((∏ k : Fin d, (u k x)^2) - 2 * (∏ k : Fin d, (u k x) * (v k x)))
      = (∫ x in unitCube d, (∏ k : Fin d, (u k x)^2))
        - ∫ x in unitCube d, 2 * (∏ k : Fin d, (u k x) * (v k x)) :=
    MeasureTheory.integral_sub (f := fun x => ∏ k : Fin d, (u k x)^2)
      (g := fun x => 2 * (∏ k : Fin d, (u k x) * (v k x))) hI1 (hI2.const_mul 2)
  have hFubini1 : ∫ x : Fin d → ℝ, ∏ k : Fin d, (u k x)^2
      ∂(Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)))
      = ∏ k : Fin d, (∫ t in Set.Icc (0:ℝ) 1, (if c k then 1 - G t else G t)^2) := by
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (fun k : Fin d => fun t : ℝ => (if c k then 1 - G t else G t)^2)]
  have hFubini2 : ∫ x : Fin d → ℝ, ∏ k : Fin d, (u k x) * (v k x)
      ∂(Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)))
      = ∏ k : Fin d, (∫ t in Set.Icc (0:ℝ) 1,
          (if c k then 1 - G t else G t) * (if c k then 1 - t else t)) := by
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (fun k : Fin d => fun t : ℝ =>
        (if c k then 1 - G t else G t) * (if c k then 1 - t else t))]
  have hFubini3 : ∫ x : Fin d → ℝ, ∏ k : Fin d, (v k x)^2
      ∂(Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Icc (0:ℝ) 1)))
      = ∏ k : Fin d, (∫ t in Set.Icc (0:ℝ) 1, (if c k then 1 - t else t)^2) := by
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (fun k : Fin d => fun t : ℝ => (if c k then 1 - t else t)^2)]
  unfold popCvmAtCornerMarginal
  simp_rw [hpointwise]
  rw [hstep1, hstep2]
  rw [MeasureTheory.integral_const_mul]
  rw [unitCube_restrict_eq_pi]
  simp_rw [hFubini1, hFubini2, hFubini3]

/-- The population signal for a coordinate-independent alternative with
    marginal CDF `G` (measurable, mapping `[0,1]` into `[0,1]`) admits the
    per-coordinate corner-averaged closed form

    `ω̄²_{d,∞}(G) = ∏ₖ (∫G² + ∫(1−G)²)/2 − 2·∏ₖ (∫tG + ∫(1−t)(1−G))/2 + 3^{−d}`.

    The corner average is computed by `cornerSum_prod` after eliminating the
    per-coordinate `if c k` inside each integral (`by_cases` per coordinate);
    the `v²` corner sum is `2^d·3^{−d}`, which cancels the `/2^d` exactly. -/
theorem popSignal_product_closedForm {d : ℕ} (G : ℝ → ℝ) (hG : Measurable G)
    (hG1 : ∀ t, t ∈ Set.Icc (0:ℝ) 1 → G t ∈ Set.Icc (0:ℝ) 1) :
    popSignal (d := d) G =
      (∏ _k : Fin d, ((∫ t in Set.Icc (0:ℝ) 1, (G t)^2) + ∫ t in Set.Icc (0:ℝ) 1, (1 - G t)^2) / 2)
      - 2 * (∏ _k : Fin d, ((∫ t in Set.Icc (0:ℝ) 1, G t * t) + ∫ t in Set.Icc (0:ℝ) 1, (1 - G t) * (1 - t)) / 2)
      + ((1:ℝ)/3)^d := by
  unfold popSignal
  have hfac : ∀ c : Corner d, popCvmAtCornerMarginal c G =
      (∏ k : Fin d, (∫ t in Set.Icc (0:ℝ) 1, (if c k then 1 - G t else G t)^2))
      - 2 * (∏ k : Fin d, (∫ t in Set.Icc (0:ℝ) 1,
          (if c k then 1 - G t else G t) * (if c k then 1 - t else t)))
      + (∏ k : Fin d, (∫ t in Set.Icc (0:ℝ) 1, (if c k then 1 - t else t)^2)) :=
    fun c => popCvmAtCorner_product_factorizes c G hG hG1
  simp_rw [hfac]
  have hifA : ∀ (c : Corner d) (k : Fin d),
      (∫ t in Set.Icc (0:ℝ) 1, (if c k then 1 - G t else G t)^2)
        = if c k then (∫ t in Set.Icc (0:ℝ) 1, (1 - G t)^2)
            else (∫ t in Set.Icc (0:ℝ) 1, (G t)^2) := by
    intro c k
    by_cases hck : c k <;> simp [hck]
  have hifB : ∀ (c : Corner d) (k : Fin d),
      (∫ t in Set.Icc (0:ℝ) 1, (if c k then 1 - G t else G t) * (if c k then 1 - t else t))
        = if c k then (∫ t in Set.Icc (0:ℝ) 1, (1 - G t) * (1 - t))
            else (∫ t in Set.Icc (0:ℝ) 1, G t * t) := by
    intro c k
    by_cases hck : c k <;> simp [hck]
  have hifC : ∀ (c : Corner d) (k : Fin d),
      (∫ t in Set.Icc (0:ℝ) 1, (if c k then 1 - t else t)^2) = (1:ℝ)/3 := by
    intro c k
    by_cases hck : c k <;> simp [hck, int_sub_id_sq, int_id_sq]
  have hsumA : (∑ c : Corner d, ∏ k : Fin d,
      (∫ t in Set.Icc (0:ℝ) 1, (if c k then 1 - G t else G t)^2))
      = ∏ k : Fin d, ((∫ t in Set.Icc (0:ℝ) 1, (G t)^2) + ∫ t in Set.Icc (0:ℝ) 1, (1 - G t)^2) := by
    simp_rw [hifA]
    rw [Finset.prod_congr rfl (fun k _ => add_comm _ _)]
    rw [← cornerSum_prod d (fun k => ∫ t in Set.Icc (0:ℝ) 1, (1 - G t)^2)
      (fun k => ∫ t in Set.Icc (0:ℝ) 1, (G t)^2)]
  have hsumB : (∑ c : Corner d, ∏ k : Fin d,
      (∫ t in Set.Icc (0:ℝ) 1, (if c k then 1 - G t else G t) * (if c k then 1 - t else t)))
      = ∏ k : Fin d, ((∫ t in Set.Icc (0:ℝ) 1, G t * t) + ∫ t in Set.Icc (0:ℝ) 1, (1 - G t) * (1 - t)) := by
    simp_rw [hifB]
    rw [Finset.prod_congr rfl (fun k _ => add_comm _ _)]
    rw [← cornerSum_prod d (fun k => ∫ t in Set.Icc (0:ℝ) 1, (1 - G t) * (1 - t))
      (fun k => ∫ t in Set.Icc (0:ℝ) 1, G t * t)]
  have hsumC : (∑ c : Corner d, ∏ k : Fin d,
      (∫ t in Set.Icc (0:ℝ) 1, (if c k then 1 - t else t)^2))
      = (2:ℝ)^d * ((1:ℝ)/3)^d := by
    simp_rw [hifC]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    simp [nsmul_eq_mul]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsumA, hsumB, hsumC]
  rw [add_div, sub_div]
  rw [show (2 * (∏ k : Fin d, ((∫ t in Set.Icc (0:ℝ) 1, G t * t) + ∫ t in Set.Icc (0:ℝ) 1, (1 - G t) * (1 - t)))) / (2:ℝ)^d
      = 2 * ((∏ k : Fin d, ((∫ t in Set.Icc (0:ℝ) 1, G t * t) + ∫ t in Set.Icc (0:ℝ) 1, (1 - G t) * (1 - t))) / (2:ℝ)^d) by ring]
  rw [prod_div_two_pow, prod_div_two_pow]
  field_simp

/-- For a marginal CDF `G` symmetric about `1/2` (`G(1−t) = 1 − G(t)` on
    `[0,1]`, e.g. every `Beta(α,α)`), the population corner-CvM functional is
    *independent of the corner* `c`, and equals
    `a^d − 2·b^d + 3^{−d}` with `a = ∫₀¹ G²`, `b = ∫₀¹ t·G(t)`.

    The two "high"/"low" branches coincide per coordinate because
    `∫(1−G)² = ∫G²` and `∫(1−t)(1−G) = ∫tG`, both by the measure-preserving
    change of variables `t ↦ 1−t` (`int_sub_left_Icc`) plus the symmetry. -/
theorem popCvmAtCorner_symmetric_closedForm {d : ℕ} (c : Corner d) (G : ℝ → ℝ)
    (hG : Measurable G) (hG1 : ∀ t, t ∈ Set.Icc (0:ℝ) 1 → G t ∈ Set.Icc (0:ℝ) 1)
    (hSym : ∀ t, t ∈ Set.Icc (0:ℝ) 1 → G (1 - t) = 1 - G t) :
    popCvmAtCornerMarginal c G =
      (∫ t in Set.Icc (0:ℝ) 1, (G t)^2)^d
      - 2 * (∫ t in Set.Icc (0:ℝ) 1, G t * t)^d
      + ((1:ℝ)/3)^d := by
  have hsym_sq : (∫ t in Set.Icc (0:ℝ) 1, (1 - G t)^2) = ∫ t in Set.Icc (0:ℝ) 1, (G t)^2 := by
    rw [← int_sub_left_Icc (fun t => (1 - G t)^2)]
    apply MeasureTheory.integral_congr_ae
    have hmem : (∀ᵐ a ∂(volume.restrict (Set.Icc (0:ℝ) 1)), a ∈ Set.Icc (0:ℝ) 1) := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      exact ae_of_all _ (fun a ha => ha)
    filter_upwards [hmem] with a ha
    congr 1
    have hst := hSym a ha
    linarith
  have hsym_mixed : (∫ t in Set.Icc (0:ℝ) 1, (1 - G t) * (1 - t)) = ∫ t in Set.Icc (0:ℝ) 1, G t * t := by
    rw [← int_sub_left_Icc (fun s => (1 - G s) * (1 - s))]
    apply MeasureTheory.integral_congr_ae
    have hmem : (∀ᵐ a ∂(volume.restrict (Set.Icc (0:ℝ) 1)), a ∈ Set.Icc (0:ℝ) 1) := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      exact ae_of_all _ (fun a ha => ha)
    filter_upwards [hmem] with a ha
    have hst := hSym a ha
    rw [show (1 - G (1 - a)) * (1 - (1 - a)) = a * (1 - G (1 - a)) by ring]
    rw [hst]
    ring
  rw [popCvmAtCorner_product_factorizes c G hG hG1]
  have hifA : ∀ k : Fin d,
      (∫ t in Set.Icc (0:ℝ) 1, (if c k then 1 - G t else G t)^2) = ∫ t in Set.Icc (0:ℝ) 1, (G t)^2 := by
    intro k
    by_cases hck : c k
    · simp [hck, hsym_sq]
    · simp [hck]
  have hifB : ∀ k : Fin d,
      (∫ t in Set.Icc (0:ℝ) 1, (if c k then 1 - G t else G t) * (if c k then 1 - t else t))
        = ∫ t in Set.Icc (0:ℝ) 1, G t * t := by
    intro k
    by_cases hck : c k
    · simp [hck, hsym_mixed]
    · simp [hck]
  have hifC : ∀ k : Fin d,
      (∫ t in Set.Icc (0:ℝ) 1, (if c k then 1 - t else t)^2) = (1:ℝ)/3 := by
    intro k
    by_cases hck : c k <;> simp [hck, int_sub_id_sq, int_id_sq]
  simp_rw [hifA, hifB, hifC]
  have hprod : ∀ a : ℝ, (∏ k : Fin d, a) = a^d := by
    intro a
    rw [Finset.prod_const]
    simp
  rw [hprod, hprod, hprod]

/-- For a marginal CDF `G` symmetric about `1/2` (e.g. every `Beta(α,α)`),
    the population signal is corner-independent and equals
    `a^d − 2·b^d + 3^{−d}` with `a = ∫₀¹ G²`, `b = ∫₀¹ t·G(t)`. -/
theorem popSignal_symmetric_closedForm {d : ℕ} (G : ℝ → ℝ) (hG : Measurable G)
    (hG1 : ∀ t, t ∈ Set.Icc (0:ℝ) 1 → G t ∈ Set.Icc (0:ℝ) 1)
    (hSym : ∀ t, t ∈ Set.Icc (0:ℝ) 1 → G (1 - t) = 1 - G t) :
    popSignal (d := d) G =
      (∫ t in Set.Icc (0:ℝ) 1, (G t)^2)^d
      - 2 * (∫ t in Set.Icc (0:ℝ) 1, G t * t)^d
      + ((1:ℝ)/3)^d := by
  unfold popSignal
  have hval : ∀ c : Corner d, popCvmAtCornerMarginal c G =
      (∫ t in Set.Icc (0:ℝ) 1, (G t)^2)^d
      - 2 * (∫ t in Set.Icc (0:ℝ) 1, G t * t)^d
      + ((1:ℝ)/3)^d := fun c => popCvmAtCorner_symmetric_closedForm c G hG hG1 hSym
  simp_rw [hval]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  simp [nsmul_eq_mul]
  field_simp

/-- The exact increment of the symmetric-family signal:
    `ω̄²_{d+1,∞} − ω̄²_{d,∞} = −a^d(1−a) + 2·b^d(1−b) − c^d(1−c)` with
    `a = ∫G²`, `b = ∫tG`, `c = 1/3`. The sign of this increment is *not*
    always positive: `popSignal_beta22_two_lt_one` shows it is negative at
    `Beta(2,2)`, `d = 1`. -/
theorem popSignal_symmetric_increment {d : ℕ} (G : ℝ → ℝ) (hG : Measurable G)
    (hG1 : ∀ t, t ∈ Set.Icc (0:ℝ) 1 → G t ∈ Set.Icc (0:ℝ) 1)
    (hSym : ∀ t, t ∈ Set.Icc (0:ℝ) 1 → G (1 - t) = 1 - G t) :
    popSignal (d := d + 1) G - popSignal (d := d) G =
      ((∫ t in Set.Icc (0:ℝ) 1, (G t)^2) - 1) * (∫ t in Set.Icc (0:ℝ) 1, (G t)^2)^d
      - 2 * ((∫ t in Set.Icc (0:ℝ) 1, G t * t) - 1) * (∫ t in Set.Icc (0:ℝ) 1, G t * t)^d
      + (((1:ℝ)/3) - 1) * ((1:ℝ)/3)^d := by
  rw [popSignal_symmetric_closedForm (d := d + 1) G hG hG1 hSym,
    popSignal_symmetric_closedForm (d := d) G hG hG1 hSym]
  ring

/-- `powCdf α` maps `[0,1]` into `[0,1]` and is measurable. -/
private lemma powCdf_meas (α : ℕ) : Measurable (powCdf α) := by
  unfold powCdf
  fun_prop

/-- `powCdf α` maps `[0,1]` into `[0,1]`. -/
private lemma powCdf_in_cube (α : ℕ) : ∀ t, t ∈ Set.Icc (0:ℝ) 1 → powCdf α t ∈ Set.Icc (0:ℝ) 1 := by
  intro t ht
  unfold powCdf
  constructor
  · exact pow_nonneg ht.1 α
  · exact pow_le_one₀ ht.1 ht.2

/-- `∫₀¹ (t^α)² dt = 1/(2α+1)`, for natural `α`. -/
private lemma int_powCdf_sq (α : ℕ) : (∫ t in Set.Icc (0:ℝ) 1, (t^α)^2) = (1:ℝ)/(2*α+1) := by
  have hsq : ∀ t : ℝ, (t^α)^2 = t^(2*α) := by
    intro t
    calc
      (t^α)^2 = t^(α*2) := (pow_mul t α 2).symm
      _ = t^(2*α) := by rw [Nat.mul_comm]
  simp_rw [hsq]
  simpa [Nat.cast_mul] using int_t_pow (2 * α)

/-- The exact population signal for the power-CDF family `G(t) = t^α`
    (`α : ℕ`):

    `ω̄²_{d,∞}(t^α) = A^d − 2·B^d + 3^{−d}` with
    `A = 1/2 − 1/(α+1) + 1/(2α+1)` and `B = 1/4 − 1/(2(α+1)) + 1/(α+2)`.

    The `α = 1` case reduces to `0 = 0` (the uniform null), and
    `popSignal_powCdf_two_lt_one` shows the signal *decreases* from `d = 1` to
    `d = 2` at `α = 2`, so monotonicity in `d` fails already in this family. -/
theorem popSignal_powCdf (α d : ℕ) :
    popSignal (d := d) (powCdf α) =
      ((1:ℝ)/2 - 1/(α+1) + 1/(2*α+1))^d
      - 2 * ((1:ℝ)/4 - 1/(2*(α+1)) + 1/(α+2))^d
      + ((1:ℝ)/3)^d := by
  rw [popSignal_product_closedForm (powCdf α) (powCdf_meas α) (powCdf_in_cube α)]
  have hG_sq : (∫ t in Set.Icc (0:ℝ) 1, ((powCdf α) t)^2) = (1:ℝ)/(2*α+1) := by
    unfold powCdf
    exact int_powCdf_sq α
  have hG_mixed : (∫ t in Set.Icc (0:ℝ) 1, (powCdf α t) * t) = (1:ℝ)/(α+2) := by
    unfold powCdf
    exact int_t_mul_t α
  have hGc_sq : (∫ t in Set.Icc (0:ℝ) 1, (1 - (powCdf α) t)^2) = (1:ℝ) - 2/(α+1) + 1/(2*α+1) := by
    unfold powCdf
    exact int_sq_minus_pow α
  have hGc_mixed : (∫ t in Set.Icc (0:ℝ) 1, (1 - (powCdf α) t) * (1 - t)) = (1:ℝ)/2 - 1/(α+1) + 1/(α+2) := by
    unfold powCdf
    exact int_mixed α
  simp_rw [hG_sq, hGc_sq, hG_mixed, hGc_mixed]
  have hA : ((1/(2*α+1) + ((1:ℝ) - 2/(α+1) + 1/(2*α+1))) / 2)
      = (1:ℝ)/2 - 1/(α+1) + 1/(2*α+1) := by
    ring
  have hB : ((1/(α+2) + ((1:ℝ)/2 - 1/(α+1) + 1/(α+2))) / 2)
      = (1:ℝ)/4 - 1/(2*(α+1)) + 1/(α+2) := by
    field_simp
    ring
  rw [hA, hB]
  have hprod : ∀ a : ℝ, (∏ k : Fin d, a) = a^d := by
    intro a
    rw [Finset.prod_const]
    simp
  rw [hprod, hprod]

/-- `Beta(2,2)` has CDF `G(t) = 3t² − 2t³`, which is symmetric about `1/2`
    (`G(1−t) = 1 − G(t)`), maps `[0,1]` into `[0,1]`, and is measurable. -/
private lemma beta22_sym : ∀ t, t ∈ Set.Icc (0:ℝ) 1 → beta22 (1 - t) = 1 - beta22 t := by
  intro t _
  unfold beta22
  ring

/-- `Beta(2,2)`'s CDF maps `[0,1]` into `[0,1]`. -/
private lemma beta22_in_cube : ∀ t, t ∈ Set.Icc (0:ℝ) 1 → beta22 t ∈ Set.Icc (0:ℝ) 1 := by
  intro t ht
  unfold beta22
  constructor
  · have hfac : 3*t^2 - 2*t^3 = t^2 * (3 - 2*t) := by ring
    rw [hfac]
    exact mul_nonneg (sq_nonneg t) (by linarith [ht.2] : (0:ℝ) ≤ 3 - 2*t)
  · have hfac : 1 - 3*t^2 + 2*t^3 = (1 - t)^2 * (2*t + 1) := by ring
    have hpos : (0:ℝ) ≤ 1 - 3*t^2 + 2*t^3 := by
      rw [hfac]
      exact mul_nonneg (sq_nonneg (1 - t)) (by linarith [ht.1] : (0:ℝ) ≤ 2*t + 1)
    nlinarith

/-- `Beta(2,2)`'s CDF is measurable. -/
private lemma beta22_meas : Measurable beta22 := by
  unfold beta22
  fun_prop

/-- `∫₀¹ (3t² − 2t³)² dt = 13/35`. -/
private lemma int_beta22_sq : (∫ t in Set.Icc (0:ℝ) 1, (beta22 t)^2) = (13:ℝ)/35 := by
  unfold beta22
  have hsq : ∀ t : ℝ, (3*t^2 - 2*t^3)^2 = 9*t^4 - 12*t^5 + 4*t^6 := by
    intro t
    ring
  simp_rw [hsq]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have h1 : ∫ x in (0:ℝ)..1, (9*x^4 - 12*x^5) + 4*x^6 =
      (∫ x in (0:ℝ)..1, (9*x^4 - 12*x^5)) + ∫ x in (0:ℝ)..1, 4*x^6 :=
    intervalIntegral.integral_add (f := fun x : ℝ => 9*x^4 - 12*x^5) (g := fun x => 4*x^6)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h2 : ∫ x in (0:ℝ)..1, (9*x^4 - 12*x^5) =
      (∫ x in (0:ℝ)..1, 9*x^4) - ∫ x in (0:ℝ)..1, 12*x^5 :=
    intervalIntegral.integral_sub (f := fun x : ℝ => 9*x^4) (g := fun x => 12*x^5)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h1, h2]
  simp [integral_pow]
  norm_num

/-- `∫₀¹ t·(3t² − 2t³) dt = 7/20`. -/
private lemma int_beta22_mixed : (∫ t in Set.Icc (0:ℝ) 1, beta22 t * t) = (7:ℝ)/20 := by
  unfold beta22
  have hmix : ∀ t : ℝ, (3*t^2 - 2*t^3) * t = 3*t^3 - 2*t^4 := by
    intro t
    ring
  simp_rw [hmix]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have h1 : ∫ x in (0:ℝ)..1, 3*x^3 - 2*x^4 =
      (∫ x in (0:ℝ)..1, 3*x^3) - ∫ x in (0:ℝ)..1, 2*x^4 :=
    intervalIntegral.integral_sub (f := fun x : ℝ => 3*x^3) (g := fun x => 2*x^4)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h1]
  simp [integral_pow]
  norm_num

/-- The exact population signal for `Beta(2,2)^d`:

    `ω̄²_{d,∞} = (13/35)^d − 2·(7/20)^d + 3^{−d}`.

    This is the `Beta(2,2)` instance of `popSignal_symmetric_closedForm` with
    `a = ∫₀¹ G² = 13/35` and `b = ∫₀¹ t·G = 7/20`. -/
theorem popSignal_beta22 (d : ℕ) :
    popSignal (d := d) beta22 = ((13:ℝ)/35)^d - 2 * ((7:ℝ)/20)^d + ((1:ℝ)/3)^d := by
  rw [popSignal_symmetric_closedForm beta22 beta22_meas beta22_in_cube beta22_sym]
  rw [int_beta22_sq, int_beta22_mixed]

/-- **Monotonicity in `d` fails.** For `Beta(2,2)^d`, the limiting signal
    *decreases* from `d = 1` to `d = 2`:
    `ω̄²_{2,∞} = 359/88200 < 1/210 = ω̄²_{1,∞}` (exact rational arithmetic).
    This refutes the claim "the limiting signal `ω̄²_{d,∞}` is monotone
    increasing in `d` for product alternatives" even within the paper's own
    `Beta(α₀,α₀)^d` family (`α₀ = 2` is one of the two values in Table 3). -/
theorem popSignal_beta22_two_lt_one :
    popSignal (d := 2) beta22 < popSignal (d := 1) beta22 := by
  rw [popSignal_beta22, popSignal_beta22]
  norm_num

/-- **Monotonicity in `d` fails for the power-CDF family too.** For
    `G(t) = t²`, `ω̄²_{2,∞} = 7/300 < 1/30 = ω̄²_{1,∞}` (exact rational
    arithmetic). -/
theorem popSignal_powCdf_two_lt_one :
    popSignal (d := 2) (powCdf 2) < popSignal (d := 1) (powCdf 2) := by
  rw [popSignal_powCdf, popSignal_powCdf]
  norm_num

end SteinGate
