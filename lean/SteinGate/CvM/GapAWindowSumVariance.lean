/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The window-sum variance bound (assembling items 1–3 into a local cgf input)

`VarianceScaledMixingCovariance.lean` gave the metric-scaled *pairwise* covariance bound
`abs_cov_linearizedTermDiff_le`; `GapAWindowSum.lean` gave the exact window-sum identity.
What remained (`docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md`'s "2-D lag-collection combinatorics,
not yet built") turns out to already exist in this repo: `SteinGate.Z2` (`LatticeCLT.lean`)
has exactly the ℤ²-lattice shell-counting machinery Bolthausen's own blocking computation
needs (`card_sphere_le`, `sum_dist_far_le`), built for an unrelated purpose (the lattice CLT)
but directly reusable here with no modification.

This file assembles:

* `sum_min_alpha_deltaF_le` — the **pure combinatorial/real-analysis core**, no probability
  content at all: for a finite window `s : Finset (ℤ×ℤ)` and a nonnegative decay `α : ℕ → ℝ`
  with `Σ k·√α(k) < ∞`,
  $$\sum_{a\in s}\sum_{b\in s}\min\bigl(16\alpha(\mathrm{distInf}(a,b)),\,\Delta F\bigr)
    \le |s|\cdot\Delta F + 32\,|s|\,\sqrt{\Delta F}\cdot{\textstyle\sum_{k\ge1}} k\sqrt{\alpha(k)}.$$
  Diagonal terms (`a=b`, `distInf=0`) contribute `≤ΔF` trivially (`min(x,ΔF)≤ΔF`); each
  off-diagonal row is bounded via AM–GM (`min(A,B)≤√(AB)`) then `Z2.sum_dist_far_le`.
* `windowSum_variance_le` — the probability-specific wiring: under a uniform field-mixing
  domination (`alphaMixCoef(fieldSigma X{a,a+t}, fieldSigma X{b,b+t}) ≤ α(distInf a b)`) and
  the independence/second-moment hypotheses `abs_cov_linearizedTermDiff_le` needs at every
  pair, `Var(Σ_{a∈s} W_a) ≤ s.card·ΔF + 32·s.card·√ΔF·Σ'_{k≥1}k√α(k)` — vanishing (relative
  to `s.card`) as `x'→x`, the input `BennettLocalCgf.lean`'s
  `local_cgf_bound_of_bounded_centered` needs to turn this test's window-sum increment into
  a genuine local cgf bound.

## What this still does not do

This is the variance input, not the finished local cgf bound or a tightness/chaining
argument. `BennettLocalCgf.lean`'s `local_cgf_bound_of_bounded_centered` still needs to be
applied to `Σ_{a∈s} W_a` directly (routine, given this file's variance bound and the uniform
`|W_a|≤2` boundedness already in `VarianceScaledMixingCovariance.lean`) — not done here to
keep this file's scope to the variance assembly alone. Beyond that, `BernsteinMaximal.lean`'s
`expected_max_bernstein` gives a maximal inequality over a *finite* net at a *fixed*
resolution; assembling multiple resolutions into a genuine chaining/tightness argument
(the SLT-style telescoping `dudley_chaining_bound_core` uses, rebuilt with
`expected_max_bernstein` at each level instead of a global sub-Gaussian bound) remains
substantial, not-yet-attempted work — confirmed in this session to require re-deriving,
not reusing, SLT's own ~1000-line chaining core, since it hard-requires
`IsSubGaussianProcess` (a global bound this test's increments do not have).
-/
import Mathlib
import SteinGate.CvM.VarianceScaledMixingCovariance
import SteinGate.Lattice.LatticeCLT
import SteinGate.Lattice.BlockingCLT
import SteinGate.CvM.BennettLocalCgf

namespace SteinGate

open MeasureTheory Set Finset ProbabilityTheory Real

/-! ## The pure combinatorial core -/

/-- **The window-summed interpolated-bound estimate.** *For a finite window `s : Finset
(ℤ×ℤ)` and a nonnegative decay `α : ℕ → ℝ` with `Σ k·√α(k) < ∞`,*
$$\sum_{a\in s}\sum_{b\in s}\min\bigl(16\alpha(\mathrm{distInf}(a,b)),\,\Delta F\bigr)
  \le |s|\Delta F + 32|s|\sqrt{\Delta F}\cdot{\textstyle\sum_{k\ge1}}k\sqrt{\alpha(k)}.$$
No probability content: pure real-analysis, reusing `Z2.sum_dist_far_le`
(`LatticeCLT.lean`)'s ℤ²-shell-counting bound, applied with `φ(k) := √α(k)`. -/
theorem sum_min_alpha_deltaF_le
    (s : Finset (ℤ × ℤ)) (ΔF : ℝ) (hΔF0 : 0 ≤ ΔF)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 ≤ α k)
    (hαsum : Summable (fun k : ℕ => (k : ℝ) * Real.sqrt (α k))) :
    ∑ a ∈ s, ∑ b ∈ s, min (16 * α (distInf a b)) ΔF
      ≤ s.card * ΔF + 32 * s.card * Real.sqrt ΔF
          * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0) := by
  set T : ℝ := ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0) with hT_def
  have hT0 : 0 ≤ T := by
    rw [hT_def]
    apply tsum_nonneg
    intro k
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _)
    · exact le_rfl
  have hrow : ∀ a ∈ s, ∑ b ∈ s, min (16 * α (distInf a b)) ΔF ≤ ΔF + 32 * Real.sqrt ΔF * T := by
    intro a _
    have hpart : ∑ b ∈ s, min (16 * α (distInf a b)) ΔF
        = ∑ b ∈ s.filter (fun b => distInf a b = 0), min (16 * α (distInf a b)) ΔF
          + ∑ b ∈ s.filter (fun b => 1 ≤ distInf a b), min (16 * α (distInf a b)) ΔF := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun b => distInf a b = 0)]
      congr 2
      apply Finset.filter_congr
      intro b _
      constructor <;> intro h <;> omega
    rw [hpart]
    have hdiag : ∑ b ∈ s.filter (fun b => distInf a b = 0), min (16 * α (distInf a b)) ΔF
        ≤ ΔF := by
      have hcard : (s.filter (fun b => distInf a b = 0)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro b hb c hc
        rw [Finset.mem_filter] at hb hc
        have hab : a = b := by
          have := hb.2
          unfold distInf at this
          have h1 : a.1 - b.1 = 0 := by omega
          have h2 : a.2 - b.2 = 0 := by omega
          have : a.1 = b.1 := by omega
          have : a.2 = b.2 := by omega
          ext <;> omega
        have hac : a = c := by
          have := hc.2
          unfold distInf at this
          have h1 : a.1 - c.1 = 0 := by omega
          have h2 : a.2 - c.2 = 0 := by omega
          ext <;> omega
        rw [← hab, ← hac]
      calc ∑ b ∈ s.filter (fun b => distInf a b = 0), min (16 * α (distInf a b)) ΔF
          ≤ ∑ b ∈ s.filter (fun b => distInf a b = 0), ΔF :=
            Finset.sum_le_sum (fun b _ => min_le_right _ _)
        _ = (s.filter (fun b => distInf a b = 0)).card * ΔF := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * ΔF := by
            apply mul_le_mul_of_nonneg_right _ hΔF0
            exact_mod_cast hcard
        _ = ΔF := by ring
    have hoffdiag : ∑ b ∈ s.filter (fun b => 1 ≤ distInf a b), min (16 * α (distInf a b)) ΔF
        ≤ 32 * Real.sqrt ΔF * T := by
      have hAMGM : ∀ b, min (16 * α (distInf a b)) ΔF
          ≤ 4 * Real.sqrt (α (distInf a b)) * Real.sqrt ΔF := by
        intro b
        have h1 : min (16 * α (distInf a b)) ΔF ≤ Real.sqrt (16 * α (distInf a b) * ΔF) := by
          rcases le_total (16 * α (distInf a b)) ΔF with h | h
          · rw [min_eq_left h]
            calc 16 * α (distInf a b)
                = Real.sqrt ((16 * α (distInf a b)) * (16 * α (distInf a b))) := by
                  rw [Real.sqrt_mul_self (mul_nonneg (by norm_num) (hα0 _))]
              _ ≤ Real.sqrt (16 * α (distInf a b) * ΔF) :=
                  Real.sqrt_le_sqrt (by nlinarith [hα0 (distInf a b)])
          · rw [min_eq_right h]
            calc ΔF = Real.sqrt (ΔF * ΔF) := by rw [Real.sqrt_mul_self hΔF0]
              _ ≤ Real.sqrt (16 * α (distInf a b) * ΔF) :=
                  Real.sqrt_le_sqrt (by nlinarith [hα0 (distInf a b)])
        calc min (16 * α (distInf a b)) ΔF
            ≤ Real.sqrt (16 * α (distInf a b) * ΔF) := h1
          _ = Real.sqrt 16 * Real.sqrt (α (distInf a b)) * Real.sqrt ΔF := by
              rw [show (16:ℝ) * α (distInf a b) * ΔF
                    = 16 * (α (distInf a b) * ΔF) from by ring,
                Real.sqrt_mul (by norm_num), Real.sqrt_mul (hα0 _)]
              ring
          _ = 4 * Real.sqrt (α (distInf a b)) * Real.sqrt ΔF := by
              rw [show (16:ℝ) = 4^2 from by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
      calc ∑ b ∈ s.filter (fun b => 1 ≤ distInf a b), min (16 * α (distInf a b)) ΔF
          ≤ ∑ b ∈ s.filter (fun b => 1 ≤ distInf a b),
              4 * Real.sqrt (α (distInf a b)) * Real.sqrt ΔF :=
            Finset.sum_le_sum (fun b _ => hAMGM b)
        _ = 4 * Real.sqrt ΔF * ∑ b ∈ s.filter (fun b => 1 ≤ distInf a b),
              Real.sqrt (α (distInf a b)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro b _; ring
        _ ≤ 4 * Real.sqrt ΔF * (8 * T) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have := sum_dist_far_le s a 0 (fun k => Real.sqrt (α k))
              (fun k => Real.sqrt_nonneg _) hαsum
            simpa using this
        _ = 32 * Real.sqrt ΔF * T := by ring
    linarith [hdiag, hoffdiag]
  calc ∑ a ∈ s, ∑ b ∈ s, min (16 * α (distInf a b)) ΔF
      ≤ ∑ a ∈ s, (ΔF + 32 * Real.sqrt ΔF * T) := Finset.sum_le_sum hrow
    _ = s.card * ΔF + 32 * s.card * Real.sqrt ΔF * T := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-! ## The probability-specific wiring: the window-sum variance bound -/

section WindowSumVariance

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The window-sum variance bound.** *For a window `s : Finset (ℤ×ℤ)`, under a uniform
field-mixing domination by `α` (`alphaMixCoef(fieldSigma X{a,a+t},fieldSigma X{b,b+t}) ≤
α(distInf a b)` for all `a,b ∈ s`) and the independence/second-moment hypotheses
`abs_cov_linearizedTermDiff_le` needs at every pair,*
$$\Bigl|\mathrm{Var}\Bigl(\sum_{a\in s}W_a\Bigr)\Bigr|
  \le |s|\,\Delta F + 32\,|s|\,\sqrt{\Delta F}\cdot{\textstyle\sum_{k\ge1}}k\sqrt{\alpha(k)},$$
*where `W_a := ψ_{a,x,y} − ψ_{a,x',y}` and `ΔF` uniformly bounds `∫W_a²` over `s`* —
vanishing (relative to `|s|`) as `x'→x`, the variance input
`BennettLocalCgf.lean`'s `local_cgf_bound_of_bounded_centered` needs for this test's
window-sum increment. Direct assembly of `abs_var_sum_le_sum_covBound`
(`BlockingCLT.lean`'s generic finite-family variance-expansion engine),
`abs_cov_linearizedTermDiff_le`, and `sum_min_alpha_deltaF_le` above — no new inequality. -/
theorem windowSum_variance_le
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ)
    (x x' y ΔF : ℝ) (hΔF0 : 0 ≤ ΔF)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 ≤ α k)
    (hαsum : Summable (fun k : ℕ => (k : ℝ) * Real.sqrt (α k)))
    (hmix : ∀ a ∈ s, ∀ b ∈ s, @alphaMixCoef Ω m0 μ
        (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) (fieldSigma X ({b, b + t} : Set (ℤ × ℤ)))
        ≤ α (distInf a b))
    (hindep1 : ∀ a ∈ s, indicatorCov μ {ω | X a ω ≤ x} {ω | X (a + t) ω ≤ y} = 0)
    (hindep2 : ∀ a ∈ s, indicatorCov μ {ω | X a ω ≤ x'} {ω | X (a + t) ω ≤ y} = 0)
    (hΔFbound : ∀ a ∈ s, |μ.real {ω | X a ω ≤ x} - μ.real {ω | X a ω ≤ x'}| ≤ ΔF)
    (hWWint : ∀ a ∈ s, ∀ b ∈ s, Integrable (fun ω =>
        (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)
          * (linearizedTerm μ X b t x y ω - linearizedTerm μ X b t x' y ω)) μ)
    (hW2int : ∀ a ∈ s, Integrable
        (fun ω => (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ^ 2) μ) :
    |(∫ ω, (∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)) ^ 2 ∂μ)
        - (∫ ω, ∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ∂μ) ^ 2|
      ≤ s.card * ΔF + 32 * s.card * Real.sqrt ΔF
          * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0) := by
  have hcov : ∀ a ∈ s, ∀ b ∈ s,
      |(∫ ω, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)
          * (linearizedTerm μ X b t x y ω - linearizedTerm μ X b t x' y ω) ∂μ)
        - (∫ ω, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ∂μ)
          * (∫ ω, (linearizedTerm μ X b t x y ω - linearizedTerm μ X b t x' y ω) ∂μ)|
      ≤ min (16 * α (distInf a b)) ΔF := by
    intro a ha b hb
    have hkey := abs_cov_linearizedTermDiff_le X hXm a b t x x' y
      (hindep1 a ha) (hindep2 a ha) (hindep1 b hb) (hindep2 b hb)
      (integral_sq_linearizedTerm_diff_le X a t x x' y (hXm a) (hXm (a + t)))
      (integral_sq_linearizedTerm_diff_le X b t x x' y (hXm b) (hXm (b + t)))
      (hWWint a ha b hb) (hW2int a ha) (hW2int b hb)
    have hmeanA : ∫ ω, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ∂μ = 0 :=
      integral_linearizedTermDiff_eq_zero_of_indep X a t x x' y (hXm a) (hXm (a + t))
        (hindep1 a ha) (hindep2 a ha)
    have hmeanB : ∫ ω, (linearizedTerm μ X b t x y ω - linearizedTerm μ X b t x' y ω) ∂μ = 0 :=
      integral_linearizedTermDiff_eq_zero_of_indep X b t x x' y (hXm b) (hXm (b + t))
        (hindep1 b hb) (hindep2 b hb)
    rw [hmeanA, hmeanB, zero_mul, sub_zero]
    apply le_min
    · calc |∫ ω, ((linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)
              * (linearizedTerm μ X b t x y ω - linearizedTerm μ X b t x' y ω)) ∂μ|
          ≤ 4 * (2:ℝ) * 2 * @alphaMixCoef Ω m0 μ
              (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) (fieldSigma X ({b, b + t} : Set (ℤ × ℤ))) :=
            hkey.trans (min_le_left _ _)
        _ ≤ 16 * α (distInf a b) := by
            have := hmix a ha b hb
            nlinarith [this]
    · calc |∫ ω, ((linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)
              * (linearizedTerm μ X b t x y ω - linearizedTerm μ X b t x' y ω)) ∂μ|
          ≤ Real.sqrt (|μ.real {ω | X a ω ≤ x} - μ.real {ω | X a ω ≤ x'}|
              * |μ.real {ω | X b ω ≤ x} - μ.real {ω | X b ω ≤ x'}|) :=
            hkey.trans (min_le_right _ _)
        _ ≤ Real.sqrt (ΔF * ΔF) :=
            Real.sqrt_le_sqrt (mul_le_mul (hΔFbound a ha) (hΔFbound b hb) (abs_nonneg _) hΔF0)
        _ = ΔF := Real.sqrt_mul_self hΔF0
  have hmeas : ∀ a, Measurable
      (fun ω => linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) := fun a =>
    (measurable_linearizedTerm X a t x y (hXm a) (hXm (a + t))).sub
      (measurable_linearizedTerm X a t x' y (hXm a) (hXm (a + t)))
  have hbdd : ∀ a ω, |linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω| ≤ (2:ℝ) :=
    fun a ω => abs_linearizedTermDiff_le_two X a t x x' y ω
  calc |(∫ ω, (∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)) ^ 2 ∂μ)
        - (∫ ω, ∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ∂μ) ^ 2|
      ≤ ∑ a ∈ s, ∑ b ∈ s, min (16 * α (distInf a b)) ΔF :=
        abs_var_sum_le_sum_covBound s
          (fun a ω => linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)
          hmeas hbdd hcov
    _ ≤ s.card * ΔF + 32 * s.card * Real.sqrt ΔF
          * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0) :=
        sum_min_alpha_deltaF_le s ΔF hΔF0 α hα0 hαsum

/-- **The `n`-uniform normalized window-sum increment.** `n^{-1/2}·Σ_{a∈s} W_a`, the object
`docs/SPATIAL_CVM_INDEPENDENCE_SCOPE.md`'s "item 1" window-sum identity is stated in terms of
(cf. `GapAWindowSum.lean`'s `D_{n,t}(x,y) = n^{-1/2}Σψ_{a,x,y} − R_n(x,y)`, up to the sign and
scaling convention there). -/
noncomputable def normalizedWindowSumDiff (μ : Measure Ω) (X : (ℤ × ℤ) → Ω → ℝ)
    (s : Finset (ℤ × ℤ)) (t : ℤ × ℤ) (x x' y : ℝ) (ω : Ω) : ℝ :=
  (Real.sqrt (s.card : ℝ))⁻¹
    * ∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)

/-- **The `n`-uniform normalized variance bound.** *Dividing `windowSum_variance_le`'s bound
by `n=|s|` gives a bound on `Var(n^{-1/2}Σ_a W_a)` that does **not** grow with `|s|`:*
$$\bigl|\mathrm{Var}(T_s)\bigr| \le \Delta F + 32\sqrt{\Delta F}\cdot{\textstyle\sum_{k\ge1}}
  k\sqrt{\alpha(k)}, \qquad T_s := |s|^{-1/2}\sum_{a\in s} W_a.$$
Pure rescaling of `windowSum_variance_le` (`Var(cX)=c²Var(X)`, `c=|s|^{-1/2}`) — no new
probabilistic content. -/
theorem normalizedWindowSum_variance_le
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (t : ℤ × ℤ) (x x' y ΔF : ℝ) (hΔF0 : 0 ≤ ΔF)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 ≤ α k)
    (hαsum : Summable (fun k : ℕ => (k : ℝ) * Real.sqrt (α k)))
    (hmix : ∀ a ∈ s, ∀ b ∈ s, @alphaMixCoef Ω m0 μ
        (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) (fieldSigma X ({b, b + t} : Set (ℤ × ℤ)))
        ≤ α (distInf a b))
    (hindep1 : ∀ a ∈ s, indicatorCov μ {ω | X a ω ≤ x} {ω | X (a + t) ω ≤ y} = 0)
    (hindep2 : ∀ a ∈ s, indicatorCov μ {ω | X a ω ≤ x'} {ω | X (a + t) ω ≤ y} = 0)
    (hΔFbound : ∀ a ∈ s, |μ.real {ω | X a ω ≤ x} - μ.real {ω | X a ω ≤ x'}| ≤ ΔF)
    (hWWint : ∀ a ∈ s, ∀ b ∈ s, Integrable (fun ω =>
        (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)
          * (linearizedTerm μ X b t x y ω - linearizedTerm μ X b t x' y ω)) μ)
    (hW2int : ∀ a ∈ s, Integrable
        (fun ω => (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ^ 2) μ) :
    |(∫ ω, (normalizedWindowSumDiff μ X s t x x' y ω) ^ 2 ∂μ)
        - (∫ ω, normalizedWindowSumDiff μ X s t x x' y ω ∂μ) ^ 2|
      ≤ ΔF + 32 * Real.sqrt ΔF
          * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0) := by
  have hn_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  set c : ℝ := (Real.sqrt (s.card : ℝ))⁻¹ with hc_def
  have hsqrtn_pos : 0 < Real.sqrt (s.card : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hc_sq : c ^ 2 = (s.card : ℝ)⁻¹ := by
    rw [hc_def, inv_pow, Real.sq_sqrt hn_pos.le]
  have hptw : ∀ ω, (normalizedWindowSumDiff μ X s t x x' y ω) ^ 2
      = c ^ 2 * (∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)) ^ 2 := by
    intro ω
    unfold normalizedWindowSumDiff
    rw [← hc_def, mul_pow]
  have hptw2 : ∀ ω, normalizedWindowSumDiff μ X s t x x' y ω
      = c * (∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)) := by
    intro ω; unfold normalizedWindowSumDiff; rw [← hc_def]
  have hmeas : ∀ a, Measurable
      (fun ω => linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) := fun a =>
    (measurable_linearizedTerm X a t x y (hXm a) (hXm (a + t))).sub
      (measurable_linearizedTerm X a t x' y (hXm a) (hXm (a + t)))
  have hSmeas : Measurable (fun ω => ∑ a ∈ s, (linearizedTerm μ X a t x y ω
      - linearizedTerm μ X a t x' y ω)) := Finset.measurable_sum s (fun a _ => hmeas a)
  have hSbdd : ∀ ω, |∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)|
      ≤ (s.card : ℝ) * 2 := by
    intro ω
    calc |∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)|
        ≤ ∑ a ∈ s, |linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ s, (2:ℝ) := Finset.sum_le_sum
          (fun a _ => abs_linearizedTermDiff_le_two X a t x x' y ω)
      _ = (s.card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hSint : Integrable (fun ω => ∑ a ∈ s, (linearizedTerm μ X a t x y ω
      - linearizedTerm μ X a t x' y ω)) μ :=
    Integrable.mono' (integrable_const ((s.card : ℝ) * 2)) hSmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hSbdd ω)
  have hS2int : Integrable (fun ω => (∑ a ∈ s, (linearizedTerm μ X a t x y ω
      - linearizedTerm μ X a t x' y ω)) ^ 2) μ := by
    apply Integrable.mono' (integrable_const (((s.card : ℝ) * 2) ^ 2))
      (hSmeas.pow_const 2).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc (∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)) ^ 2
        = |∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)| ^ 2 :=
          (sq_abs _).symm
      _ ≤ ((s.card : ℝ) * 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hSbdd ω) 2
  have hrw : |(∫ ω, (normalizedWindowSumDiff μ X s t x x' y ω) ^ 2 ∂μ)
        - (∫ ω, normalizedWindowSumDiff μ X s t x x' y ω ∂μ) ^ 2|
      = c ^ 2 * |(∫ ω, (∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)) ^ 2 ∂μ)
        - (∫ ω, ∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ∂μ) ^ 2| := by
    simp_rw [hptw, hptw2]
    rw [integral_const_mul, integral_const_mul, mul_pow]
    rw [show c ^ 2 * (∫ ω, (∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)) ^ 2 ∂μ)
          - c ^ 2 * (∫ ω, ∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ∂μ) ^ 2
        = c ^ 2 * ((∫ ω, (∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)) ^ 2 ∂μ)
          - (∫ ω, ∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ∂μ) ^ 2)
        from by ring]
    rw [abs_mul, abs_of_nonneg (sq_nonneg c)]
  rw [hrw, hc_sq]
  have hbound := windowSum_variance_le X hXm s t x x' y ΔF hΔF0 α hα0 hαsum hmix hindep1 hindep2
    hΔFbound hWWint hW2int
  rw [inv_mul_le_iff₀ hn_pos]
  calc |(∫ ω, (∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)) ^ 2 ∂μ)
        - (∫ ω, ∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ∂μ) ^ 2|
      ≤ s.card * ΔF + 32 * s.card * Real.sqrt ΔF
          * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0) := hbound
    _ = (ΔF + 32 * Real.sqrt ΔF
          * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0)) * s.card := by ring
    _ ≤ s.card * (ΔF + 32 * Real.sqrt ΔF
          * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0)) := le_of_eq (mul_comm _ _)

/-! ## The local cgf bound — and an honest limitation

**A direct application of `local_cgf_bound_of_bounded_centered` to `T_s :=
normalizedWindowSumDiff` gives a *valid* but, for the asymptotic (`|s|→∞`) regime this test
actually needs, *not yet useful* local cgf bound.** `T_s` is centered (each `W_a` is exactly
centered under the null, `integral_linearizedTermDiff_eq_zero_of_indep`) and bounded — but
only by `b_s := 2·√|s|`, which **grows** with the window size (no per-term independence to
substitute a fixed, `|s|`-independent bound the way
`local_cgf_bound_of_iid_bounded_centered_sum`'s iid proof does). The resulting local cgf
bound is valid only for `|t| ≤ (2√|s|)⁻¹` — a range that **shrinks** as `|s|→∞` — and if fed
into `BernsteinMaximal.lean`'s `expected_max_bernstein` naively, the `4·C·b·log n` term would
carry `b = 2√|s|`, **growing** rather than vanishing as the window grows. This is a genuine
mathematical obstruction, not a proof-engineering gap: without mixing-specific structure
(e.g. a blocking argument giving each *block* — not each site — a fixed, `|s|`-independent
bound and using approximate independence across blocks, exactly the machinery
`BlockingCLT.lean` already has for the CLT-convergence case but not yet adapted to a
tail/maximal-inequality case), there is no way to avoid this growing-`b` behaviour by
treating `T_s` as a single opaque bounded variable. This theorem is recorded honestly, with
the limitation stated, rather than omitted or glossed over. -/
theorem normalizedWindowSum_local_cgf_bound
    (X : (ℤ × ℤ) → Ω → ℝ) (hXm : ∀ i, Measurable (X i)) (s : Finset (ℤ × ℤ)) (hs : s.Nonempty)
    (t : ℤ × ℤ) (x x' y ΔF V : ℝ) (hΔF0 : 0 ≤ ΔF)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 ≤ α k)
    (hαsum : Summable (fun k : ℕ => (k : ℝ) * Real.sqrt (α k)))
    (hmix : ∀ a ∈ s, ∀ b ∈ s, @alphaMixCoef Ω m0 μ
        (fieldSigma X ({a, a + t} : Set (ℤ × ℤ))) (fieldSigma X ({b, b + t} : Set (ℤ × ℤ)))
        ≤ α (distInf a b))
    (hindep1 : ∀ a ∈ s, indicatorCov μ {ω | X a ω ≤ x} {ω | X (a + t) ω ≤ y} = 0)
    (hindep2 : ∀ a ∈ s, indicatorCov μ {ω | X a ω ≤ x'} {ω | X (a + t) ω ≤ y} = 0)
    (hΔFbound : ∀ a ∈ s, |μ.real {ω | X a ω ≤ x} - μ.real {ω | X a ω ≤ x'}| ≤ ΔF)
    (hWWint : ∀ a ∈ s, ∀ b ∈ s, Integrable (fun ω =>
        (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)
          * (linearizedTerm μ X b t x y ω - linearizedTerm μ X b t x' y ω)) μ)
    (hW2int : ∀ a ∈ s, Integrable
        (fun ω => (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ^ 2) μ)
    (hV : ΔF + 32 * Real.sqrt ΔF
        * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0) ≤ V)
    {tt : ℝ} (htt : |tt| ≤ (2 * Real.sqrt (s.card : ℝ))⁻¹) :
    cgf (normalizedWindowSumDiff μ X s t x x' y) μ tt ≤ tt ^ 2 * V := by
  have hn_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hsqrtn_pos : 0 < Real.sqrt (s.card : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hb_pos : (0:ℝ) < 2 * Real.sqrt (s.card : ℝ) := by positivity
  have hmeas : Measurable (normalizedWindowSumDiff μ X s t x x' y) := by
    unfold normalizedWindowSumDiff
    exact measurable_const.mul (Finset.measurable_sum s (fun a _ =>
      (measurable_linearizedTerm X a t x y (hXm a) (hXm (a + t))).sub
        (measurable_linearizedTerm X a t x' y (hXm a) (hXm (a + t)))))
  have hSbdd : ∀ ω, |∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)|
      ≤ (s.card : ℝ) * 2 := by
    intro ω
    calc |∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)|
        ≤ ∑ a ∈ s, |linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ s, (2:ℝ) := Finset.sum_le_sum
          (fun a _ => abs_linearizedTermDiff_le_two X a t x x' y ω)
      _ = (s.card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hbound : ∀ᵐ ω ∂μ, |normalizedWindowSumDiff μ X s t x x' y ω|
      ≤ 2 * Real.sqrt (s.card : ℝ) := by
    filter_upwards with ω
    unfold normalizedWindowSumDiff
    rw [abs_mul, abs_of_pos (inv_pos.mpr hsqrtn_pos)]
    calc (Real.sqrt (s.card : ℝ))⁻¹
          * |∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω)|
        ≤ (Real.sqrt (s.card : ℝ))⁻¹ * ((s.card : ℝ) * 2) :=
          mul_le_mul_of_nonneg_left (hSbdd ω) (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = 2 * Real.sqrt (s.card : ℝ) := by
          have h2 : (Real.sqrt (s.card : ℝ))⁻¹ * (s.card : ℝ) = Real.sqrt (s.card : ℝ) := by
            rw [mul_comm, ← div_eq_mul_inv, Real.div_sqrt]
          calc (Real.sqrt (s.card : ℝ))⁻¹ * ((s.card : ℝ) * 2)
              = ((Real.sqrt (s.card : ℝ))⁻¹ * (s.card : ℝ)) * 2 := by ring
            _ = Real.sqrt (s.card : ℝ) * 2 := by rw [h2]
            _ = 2 * Real.sqrt (s.card : ℝ) := by ring
  have hcenter : ∫ ω, normalizedWindowSumDiff μ X s t x x' y ω ∂μ = 0 := by
    unfold normalizedWindowSumDiff
    rw [integral_const_mul]
    have : ∫ ω, ∑ a ∈ s, (linearizedTerm μ X a t x y ω - linearizedTerm μ X a t x' y ω) ∂μ = 0 := by
      rw [integral_finsetSum]
      · apply Finset.sum_eq_zero
        intro a ha
        exact integral_linearizedTermDiff_eq_zero_of_indep X a t x x' y (hXm a) (hXm (a + t))
          (hindep1 a ha) (hindep2 a ha)
      · intro a ha
        exact (Integrable.mono' (integrable_const (2:ℝ))
          ((measurable_linearizedTerm X a t x y (hXm a) (hXm (a + t))).sub
            (measurable_linearizedTerm X a t x' y (hXm a) (hXm (a + t)))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs]; exact abs_linearizedTermDiff_le_two X a t x x' y ω))
    rw [this, mul_zero]
  have hkey := local_cgf_bound_of_bounded_centered hb_pos hmeas.aemeasurable hbound hcenter htt
  have hVar_le : ∫ ω, (normalizedWindowSumDiff μ X s t x x' y ω) ^ 2 ∂μ ≤ V := by
    have hvarbound := normalizedWindowSum_variance_le X hXm s hs t x x' y ΔF hΔF0 α hα0 hαsum
      hmix hindep1 hindep2 hΔFbound hWWint hW2int
    rw [hcenter] at hvarbound
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hvarbound
    calc ∫ ω, (normalizedWindowSumDiff μ X s t x x' y ω) ^ 2 ∂μ
        ≤ |∫ ω, (normalizedWindowSumDiff μ X s t x x' y ω) ^ 2 ∂μ| := le_abs_self _
      _ ≤ ΔF + 32 * Real.sqrt ΔF
            * ∑' k : ℕ, (if 1 ≤ k then (k : ℝ) * Real.sqrt (α k) else 0) := hvarbound
      _ ≤ V := hV
  calc cgf (normalizedWindowSumDiff μ X s t x x' y) μ tt
      ≤ tt ^ 2 * ∫ ω, (normalizedWindowSumDiff μ X s t x x' y ω) ^ 2 ∂μ := hkey
    _ ≤ tt ^ 2 * V := mul_le_mul_of_nonneg_left hVar_le (sq_nonneg tt)

end WindowSumVariance

end SteinGate
