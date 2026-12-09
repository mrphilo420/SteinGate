/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# Certified Gaussian interval-mass checker (numerics item 5)

**Plan-id:** general-*d* origin-invariant CvM dependency ledger, item 12, numerical
certification layer, design item 5. Given a rational partition `cuts` of `(a, b]` and a
Taylor order for each piece, `GaussianIntervalMassCertificate.verify` computes, entirely in
`ℚ` (never trusting a floating-point `exp`/`erf`/CDF), rectangle lower/upper bounds for the
standard-normal density on every piece — using `RationalExpBound.lean`'s certified
`exp(-q)` brackets and a certified rational bracket for `(2π)^{-1/2}` — and sums them.
`verify_sound` connects a `true` result back to the actual `(gaussianReal 0 1).real
(Set.Ioc a b)`. A separate certified tail bound (`gaussianReal_tail_le`, via Mathlib's
sub-Gaussian MGF machinery) controls the mass outside the finite cut range.

## Route

* **`invSqrtTwoPiLo`/`invSqrtTwoPiHi`**: a rational bracket for `(2π)^{-1/2}`, from
  Mathlib's `Real.pi_gt_d6`/`Real.pi_lt_d6` plus `Real.le_sqrt`/`Real.sqrt_le_left`.
* **`densityQBounds`**: for a rational sub-interval `[lo, hi]`, the min/max of `x²/2` over
  it — `0` if the interval straddles the origin, `min(lo², hi²)/2` otherwise (`x ↦ exp(-x²/2)`
  is largest where `x²` is smallest).
* **`densityBoundsOnInterval`**: combines `densityQBounds` with `expNegRatBounds` (applied
  at both the min and max, since `exp` is decreasing) and the `(2π)^{-1/2}` bracket into a
  rectangle `(lo, hi)` bound for `gaussianPDFReal 0 1`, proved sound
  (`densityBoundsOnInterval_sound`) via `mul_le_mul` on the two nonnegative factors.
* **`rectSums`**: a list-recursive fold pairing consecutive cut points with per-piece
  Taylor orders into cumulative rectangle lower/upper sums — structured to mirror
  `List.getLastD`'s own recursion, so `rectSums_sound` is a direct structural induction
  chained via `intervalIntegral.integral_add_adjacent_intervals`.
* **`GaussianIntervalMassCertificate`**, **`verify`**, **`verify_sound`** — the certificate,
  its executable `Bool` checker, and the soundness theorem connecting `verify = true` to the
  real-valued mass `(gaussianReal 0 1).real (Set.Ioc a b)`.
* **`gaussianReal_tail_le`** — `(gaussianReal 0 1).real {x | M < |x|} ≤ 2·exp(-M²/2)` for
  `M ≥ 0`, via `HasSubgaussianMGF`'s Chernoff bound applied to the standard Gaussian's exact
  MGF (`mgf_id_gaussianReal`), plus the distribution's symmetry.

## What remains open

The tail bound's right-hand side `exp(-M²/2)` is still `Real.exp`-valued here, not yet
bracketed in `ℚ` — a one-line application of `expNegRatBounds` at the call site
(`M²/2`, cast to `ℚ`) closes that gap wherever the tail bound is actually invoked; not
packaged as its own certificate since design item 6 is the first consumer.
-/
import Mathlib
import SteinGate.Numerics.RationalExpBound

namespace SteinGate

open Real MeasureTheory ProbabilityTheory Finset
open scoped NNReal

/-! ## A certified rational bracket for `(2π)^{-1/2}` -/

/-- Rational lower bound for `(2π)^{-1/2}`. -/
def invSqrtTwoPiLo : ℚ := 398941 / 1000000

/-- Rational upper bound for `(2π)^{-1/2}`. -/
def invSqrtTwoPiHi : ℚ := 398943 / 1000000

theorem sqrtTwoPi_bounds :
    (2506628 : ℝ) / 1000000 ≤ Real.sqrt (2 * π) ∧ Real.sqrt (2 * π) ≤ 2506629 / 1000000 := by
  have hpi1 : (3141592 : ℝ) / 1000000 < π := by
    have := Real.pi_gt_d6; norm_num at this ⊢; linarith
  have hpi2 : π < (3141593 : ℝ) / 1000000 := by
    have := Real.pi_lt_d6; norm_num at this ⊢; linarith
  refine ⟨?_, ?_⟩
  · rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
  · rw [Real.sqrt_le_left (by norm_num)]; nlinarith

theorem invSqrtTwoPiLo_le : (invSqrtTwoPiLo : ℝ) ≤ (Real.sqrt (2 * π))⁻¹ := by
  have hpos : (0:ℝ) < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  have step : (1:ℝ) / (2506629 / 1000000) ≤ (Real.sqrt (2 * π))⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le hpos sqrtTwoPi_bounds.2
  calc (invSqrtTwoPiLo : ℝ) ≤ 1 / (2506629 / 1000000) := by unfold invSqrtTwoPiLo; norm_num
    _ ≤ (Real.sqrt (2 * π))⁻¹ := step

theorem le_invSqrtTwoPiHi : (Real.sqrt (2 * π))⁻¹ ≤ (invSqrtTwoPiHi : ℝ) := by
  have ha : (0:ℝ) < 2506628 / 1000000 := by norm_num
  have step : (Real.sqrt (2 * π))⁻¹ ≤ 1 / (2506628 / 1000000) := by
    rw [← one_div]
    exact one_div_le_one_div_of_le ha sqrtTwoPi_bounds.1
  calc (Real.sqrt (2 * π))⁻¹ ≤ 1 / (2506628 / 1000000) := step
    _ ≤ (invSqrtTwoPiHi : ℝ) := by unfold invSqrtTwoPiHi; norm_num

/-! ## Rectangle bounds for the standard-normal density on a rational sub-interval -/

/-- Min/max of `x²/2` over `[lo, hi]` (rational endpoints): `0` if `0 ∈ [lo, hi]`
(`exp(-x²/2)` is maximized there), else `min(lo², hi²)/2`; the max is always
`max(lo², hi²)/2`, achieved at an endpoint. -/
def densityQBounds (lo hi : ℚ) : ℚ × ℚ :=
  let mn := if lo ≤ 0 ∧ 0 ≤ hi then 0 else min (lo ^ 2) (hi ^ 2)
  (mn / 2, max (lo ^ 2) (hi ^ 2) / 2)

theorem sq_div_two_mem_Icc {lo hi x : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    (if lo ≤ 0 ∧ 0 ≤ hi then (0:ℝ) else min (lo ^ 2) (hi ^ 2)) / 2 ≤ x ^ 2 / 2
      ∧ x ^ 2 / 2 ≤ max (lo ^ 2) (hi ^ 2) / 2 := by
  have hupper : x ^ 2 ≤ max (lo ^ 2) (hi ^ 2) := by
    by_cases hx : 0 ≤ x
    · exact (pow_le_pow_left₀ hx hhi 2).trans (le_max_right _ _)
    · push Not at hx
      have h2 : (-x) ^ 2 ≤ (-lo) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      rw [neg_sq, neg_sq] at h2
      exact h2.trans (le_max_left _ _)
  refine ⟨?_, by linarith⟩
  split_ifs with h
  · nlinarith [sq_nonneg x]
  · push Not at h
    by_cases hlo0 : lo ≤ 0
    · have hhi0 : hi < 0 := h hlo0
      have h1 : hi ^ 2 ≤ x ^ 2 := by
        have h2 : (-hi) ^ 2 ≤ (-x) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        rwa [neg_sq, neg_sq] at h2
      linarith [min_le_right (lo ^ 2) (hi ^ 2)]
    · push Not at hlo0
      have h1 : lo ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hlo0.le hlo 2
      linarith [min_le_left (lo ^ 2) (hi ^ 2)]

theorem densityQBounds_cast (lo hi : ℚ) :
    (((densityQBounds lo hi).1 : ℚ) : ℝ)
        = (if (lo:ℝ) ≤ 0 ∧ 0 ≤ (hi:ℝ) then (0:ℝ) else min ((lo:ℝ) ^ 2) ((hi:ℝ) ^ 2)) / 2
      ∧ (((densityQBounds lo hi).2 : ℚ) : ℝ) = max ((lo:ℝ) ^ 2) ((hi:ℝ) ^ 2) / 2 := by
  unfold densityQBounds
  constructor
  · by_cases h : lo ≤ 0 ∧ 0 ≤ hi
    · have hR : (lo:ℝ) ≤ 0 ∧ 0 ≤ (hi:ℝ) := ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
      simp [h, hR]
    · have hR : ¬((lo:ℝ) ≤ 0 ∧ 0 ≤ (hi:ℝ)) := by
        rintro ⟨h1, h2⟩
        exact h ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      simp only [h, hR, ite_false]
      push_cast [Rat.cast_min]
      rfl
  · push_cast [Rat.cast_max]
    rfl

theorem densityQBounds_nonneg (lo hi : ℚ) : 0 ≤ (densityQBounds lo hi).1 := by
  unfold densityQBounds
  split_ifs
  · simp
  · positivity

theorem densityQBounds_fst_le_snd (lo hi : ℚ) :
    (densityQBounds lo hi).1 ≤ (densityQBounds lo hi).2 := by
  unfold densityQBounds
  split_ifs with h
  · nlinarith [le_max_left (lo ^ 2) (hi ^ 2), sq_nonneg lo]
  · have : min (lo ^ 2) (hi ^ 2) ≤ max (lo ^ 2) (hi ^ 2) :=
      (min_le_left _ _).trans (le_max_left _ _)
    linarith

/-- **Rational rectangle bound for the standard-normal density on `[lo, hi]`.** -/
def densityBoundsOnInterval (lo hi : ℚ) (k n : ℕ) : ℚ × ℚ :=
  let qb := densityQBounds lo hi
  let expHi := (expNegRatBounds qb.1 k n).2
  let expLo := (expNegRatBounds qb.2 k n).1
  (invSqrtTwoPiLo * expLo, invSqrtTwoPiHi * expHi)

theorem expNegRatBounds_fst_nonneg (q : ℚ) (k n : ℕ) : 0 ≤ (expNegRatBounds q k n).1 := by
  unfold expNegRatBounds
  exact pow_nonneg (le_max_left 0 _) _

/-- **Soundness of the interval rectangle bound.** -/
theorem densityBoundsOnInterval_sound (lo hi : ℚ) (k n : ℕ) (hn : 0 < n)
    (hk : (densityQBounds lo hi).2 / (2 ^ k : ℕ) ≤ 1) (x : ℝ) (hlo : (lo : ℝ) ≤ x)
    (hhi : x ≤ (hi : ℝ)) :
    ((densityBoundsOnInterval lo hi k n).1 : ℝ) ≤ gaussianPDFReal 0 1 x
      ∧ gaussianPDFReal 0 1 x ≤ ((densityBoundsOnInterval lo hi k n).2 : ℝ) := by
  have hdens : gaussianPDFReal 0 1 x = (Real.sqrt (2 * π))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
    rw [gaussianPDFReal_def]
    norm_num
  rw [hdens]
  set qb := densityQBounds lo hi with hqbdef
  have hmem := sq_div_two_mem_Icc hlo hhi
  have hcast := densityQBounds_cast lo hi
  rw [← hcast.1, ← hqbdef] at hmem
  rw [← hcast.2, ← hqbdef] at hmem
  have hq1nn : (0:ℚ) ≤ qb.1 := densityQBounds_nonneg lo hi
  have hq2nn : (0:ℚ) ≤ qb.2 := hq1nn.trans (densityQBounds_fst_le_snd lo hi)
  have hk1 : qb.1 / (2 ^ k : ℕ) ≤ 1 := by
    have := densityQBounds_fst_le_snd lo hi
    have h2k : (0:ℚ) < (2 ^ k : ℕ) := by positivity
    rw [div_le_one h2k] at hk ⊢
    linarith
  have hb1 := expNegRatBounds_sound qb.1 hq1nn k n hn hk1
  have hb2 := expNegRatBounds_sound qb.2 hq2nn k n hn hk
  have hexpLo_nn : 0 ≤ ((expNegRatBounds qb.2 k n).1 : ℝ) := by
    exact_mod_cast expNegRatBounds_fst_nonneg qb.2 k n
  constructor
  · unfold densityBoundsOnInterval
    push_cast
    apply mul_le_mul invSqrtTwoPiLo_le _ hexpLo_nn
      (by positivity : (0:ℝ) ≤ (Real.sqrt (2 * π))⁻¹)
    calc ((expNegRatBounds qb.2 k n).1 : ℝ) ≤ Real.exp (-(qb.2 : ℝ)) := hb2.1
      _ ≤ Real.exp (-(x ^ 2) / 2) := by
          apply Real.exp_le_exp.mpr
          have := hmem.2
          linarith
  · unfold densityBoundsOnInterval
    push_cast
    apply mul_le_mul le_invSqrtTwoPiHi _ (Real.exp_pos _).le
      (by unfold invSqrtTwoPiHi; norm_num : (0:ℝ) ≤ (invSqrtTwoPiHi:ℝ))
    calc Real.exp (-(x ^ 2) / 2) ≤ Real.exp (-(qb.1 : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have := hmem.1
          linarith
      _ ≤ ((expNegRatBounds qb.1 k n).2 : ℝ) := hb1.2

/-! ## Chaining rectangle bounds over a partition -/

/-- The one-interval rectangle bound for an interval integral, given pointwise density
bounds on `[lo, hi]`. -/
theorem intervalIntegral_gaussianPDFReal_rect (lo hi : ℝ) (hlohi : lo ≤ hi) (bLo bHi : ℝ)
    (hb : ∀ x ∈ Set.Icc lo hi, bLo ≤ gaussianPDFReal 0 1 x ∧ gaussianPDFReal 0 1 x ≤ bHi) :
    bLo * (hi - lo) ≤ ∫ x in lo..hi, gaussianPDFReal 0 1 x
      ∧ (∫ x in lo..hi, gaussianPDFReal 0 1 x) ≤ bHi * (hi - lo) := by
  have hint : IntervalIntegrable (gaussianPDFReal 0 1) volume lo hi :=
    (integrable_gaussianPDFReal 0 1).intervalIntegrable
  constructor
  · have h1 := intervalIntegral.integral_mono_on hlohi intervalIntegrable_const hint
      (fun x hx => (hb x hx).1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith [h1]
  · have h2 := intervalIntegral.integral_mono_on hlohi hint intervalIntegrable_const
      (fun x hx => (hb x hx).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    linarith [h2]

/-- Recursive rectangle-sum fold: `rectSums k lo rest orders` sums certified rectangle
bounds over the consecutive pieces `lo`–`rest.head`–`rest.head.tail.head`–…, one piece per
entry of `orders` (its Taylor order), all sharing range-reduction depth `k`. -/
def rectSums (k : ℕ) (lo : ℚ) : List ℚ → List ℕ → ℚ × ℚ
  | [], _ => (0, 0)
  | (hi :: rest), (n :: nrest) =>
      let b := densityBoundsOnInterval lo hi k n
      let r := rectSums k hi rest nrest
      (b.1 * (hi - lo) + r.1, b.2 * (hi - lo) + r.2)
  | _, _ => (0, 0)

/-- Executable validity check mirroring `rectSums`' own recursion: consecutive cuts
increasing, every Taylor order positive, every piece's range-reduction hypothesis
satisfied. -/
def rectSumsValid (k : ℕ) (lo : ℚ) : List ℚ → List ℕ → Bool
  | [], _ => true
  | (hi :: rest), (n :: nrest) =>
      decide (lo ≤ hi) && decide (0 < n) &&
        decide ((densityQBounds lo hi).2 / (2 ^ k : ℕ) ≤ 1) && rectSumsValid k hi rest nrest
  | _, _ => false

theorem rectSumsValid_le_getLastD (k : ℕ) :
    ∀ (lo : ℚ) (rest : List ℚ) (orders : List ℕ),
      rectSumsValid k lo rest orders = true → lo ≤ rest.getLastD lo := by
  intro lo rest
  induction rest generalizing lo with
  | nil => intro orders _; rw [List.getLastD_nil]
  | cons hi rest ih =>
    intro orders hvalid
    cases orders with
    | nil => simp [rectSumsValid] at hvalid
    | cons n nrest =>
      unfold rectSumsValid at hvalid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
      obtain ⟨⟨⟨hlohi, _⟩, _⟩, hvalidrest⟩ := hvalid
      rw [List.getLastD_cons]
      exact hlohi.trans (ih hi nrest hvalidrest)

/-- **Soundness of the chained rectangle sums.** -/
theorem rectSums_sound (k : ℕ) :
    ∀ (lo : ℚ) (rest : List ℚ) (orders : List ℕ),
      rectSumsValid k lo rest orders = true →
      (rectSums k lo rest orders).1
          ≤ ∫ x in (lo : ℝ)..((rest.getLastD lo : ℚ) : ℝ), gaussianPDFReal 0 1 x
        ∧ (∫ x in (lo : ℝ)..((rest.getLastD lo : ℚ) : ℝ), gaussianPDFReal 0 1 x)
          ≤ (rectSums k lo rest orders).2 := by
  intro lo rest
  induction rest generalizing lo with
  | nil =>
    intro orders _
    rw [List.getLastD_nil]
    simp only [rectSums, intervalIntegral.integral_same, Rat.cast_zero]
    exact ⟨le_refl 0, le_refl 0⟩
  | cons hi rest ih =>
    intro orders hvalid
    cases orders with
    | nil => simp [rectSumsValid] at hvalid
    | cons n nrest =>
      have hvalid' := hvalid
      unfold rectSumsValid at hvalid'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid'
      obtain ⟨⟨⟨hlohi, hn⟩, hk⟩, hvalidrest⟩ := hvalid'
      have IH := ih hi nrest hvalidrest
      have hrectOne := densityBoundsOnInterval_sound lo hi k n hn hk
      have hrectBound := intervalIntegral_gaussianPDFReal_rect (lo:ℝ) (hi:ℝ) (by exact_mod_cast hlohi)
        ((densityBoundsOnInterval lo hi k n).1 : ℝ) ((densityBoundsOnInterval lo hi k n).2 : ℝ)
        (fun x hx => hrectOne x hx.1 hx.2)
      have hcast : ((hi:ℚ):ℝ) = (hi:ℝ) := rfl
      have hchain : (∫ x in (lo:ℝ)..(hi:ℝ), gaussianPDFReal 0 1 x)
          + (∫ x in (hi:ℝ)..((rest.getLastD hi:ℚ):ℝ), gaussianPDFReal 0 1 x)
          = ∫ x in (lo:ℝ)..((rest.getLastD hi:ℚ):ℝ), gaussianPDFReal 0 1 x :=
        intervalIntegral.integral_add_adjacent_intervals
          ((integrable_gaussianPDFReal 0 1).intervalIntegrable)
          ((integrable_gaussianPDFReal 0 1).intervalIntegrable)
      rw [List.getLastD_cons]
      simp only [rectSums]
      rw [← hchain]
      push_cast
      constructor
      · linarith [hrectBound.1, IH.1]
      · linarith [hrectBound.2, IH.2]

/-! ## The certificate -/

/-- **Certificate for the standard-normal mass of `(cuts.headD 0, cuts.getLastD 0]`.** -/
structure GaussianIntervalMassCertificate where
  lower : ℚ
  upper : ℚ
  cuts : List ℚ
  k : ℕ
  expOrders : List ℕ

/-- **The executable Boolean checker.** -/
def GaussianIntervalMassCertificate.verify (cert : GaussianIntervalMassCertificate) : Bool :=
  match cert.cuts with
  | [] => false
  | (lo :: rest) =>
      rectSumsValid cert.k lo rest cert.expOrders &&
      decide (cert.lower ≤ (rectSums cert.k lo rest cert.expOrders).1) &&
      decide ((rectSums cert.k lo rest cert.expOrders).2 ≤ cert.upper)

/-- **Soundness.** Whenever `verify` returns `true`, `cert.lower`/`cert.upper` genuinely
bracket the standard-normal mass of `(cuts.headD 0, cuts.getLastD 0]`. -/
theorem GaussianIntervalMassCertificate.verify_sound (cert : GaussianIntervalMassCertificate)
    (h : cert.verify = true) :
    (cert.lower : ℝ) ≤ (gaussianReal 0 1).real
        (Set.Ioc ((cert.cuts.headD 0 : ℚ) : ℝ) ((cert.cuts.getLastD 0 : ℚ) : ℝ))
      ∧ (gaussianReal 0 1).real
          (Set.Ioc ((cert.cuts.headD 0 : ℚ) : ℝ) ((cert.cuts.getLastD 0 : ℚ) : ℝ))
        ≤ (cert.upper : ℝ) := by
  unfold GaussianIntervalMassCertificate.verify at h
  rcases hcuts : cert.cuts with _ | ⟨lo, rest⟩
  · rw [hcuts] at h; simp at h
  · rw [hcuts] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hvalid, hlower⟩, hupper⟩ := h
    have hsound := rectSums_sound cert.k lo rest cert.expOrders hvalid
    have hlohiQ : lo ≤ rest.getLastD lo := rectSumsValid_le_getLastD cert.k lo rest cert.expOrders hvalid
    have hlohi : (lo:ℝ) ≤ ((rest.getLastD lo : ℚ) : ℝ) := by exact_mod_cast hlohiQ
    have hnn : (0:ℝ) ≤ ∫ x in (lo:ℝ)..((rest.getLastD lo:ℚ):ℝ), gaussianPDFReal 0 1 x := by
      rw [intervalIntegral.integral_of_le hlohi]
      exact setIntegral_nonneg measurableSet_Ioc (fun x _ => gaussianPDFReal_nonneg 0 1 x)
    have hbridge : (gaussianReal 0 1).real (Set.Ioc (lo:ℝ) ((rest.getLastD lo:ℚ):ℝ))
        = ∫ x in (lo:ℝ)..((rest.getLastD lo:ℚ):ℝ), gaussianPDFReal 0 1 x := by
      unfold MeasureTheory.Measure.real
      rw [gaussianReal_apply_eq_integral 0 (by norm_num) _,
        ← intervalIntegral.integral_of_le hlohi, ENNReal.toReal_ofReal hnn]
    have hheadD : (lo :: rest).headD 0 = lo := rfl
    have hgetLastD : (lo :: rest).getLastD 0 = rest.getLastD lo := List.getLastD_cons
    rw [hheadD, hgetLastD, hbridge]
    have hlowerR : (cert.lower : ℝ) ≤ ((rectSums cert.k lo rest cert.expOrders).1 : ℝ) := by
      exact_mod_cast hlower
    have hupperR : ((rectSums cert.k lo rest cert.expOrders).2 : ℝ) ≤ (cert.upper : ℝ) := by
      exact_mod_cast hupper
    constructor
    · exact hlowerR.trans hsound.1
    · exact hsound.2.trans hupperR

/-! ## Tail bound -/

/-- The standard Gaussian's exact MGF certifies `HasSubgaussianMGF id 1 (gaussianReal 0 1)`
with equality, not just an inequality. -/
theorem hasSubgaussianMGF_gaussianReal_zero_one :
    HasSubgaussianMGF id (1 : ℝ≥0) (gaussianReal 0 1) where
  integrable_exp_mul t := by
    simpa using integrable_exp_mul_gaussianReal (μ := (0:ℝ)) (v := (1:ℝ≥0)) t
  mgf_le t := by
    rw [mgf_id_gaussianReal (μ := (0:ℝ)) (v := (1:ℝ≥0))]
    simp

/-- **Certified tail bound.** `P(|Z| > M) ≤ 2·exp(-M²/2)` for `M ≥ 0`, via the Chernoff
bound for the (exact) MGF of the standard normal, applied to both tails. -/
theorem gaussianReal_tail_le (M : ℝ) (hM : 0 ≤ M) :
    (gaussianReal 0 1).real {x : ℝ | M < |x|} ≤ 2 * Real.exp (-M ^ 2 / 2) := by
  have hright : (gaussianReal 0 1).real {x : ℝ | M ≤ x} ≤ Real.exp (-M ^ 2 / 2) := by
    have hthis := hasSubgaussianMGF_gaussianReal_zero_one.measure_ge_le hM
    simpa using hthis
  have hleft : (gaussianReal 0 1).real {x : ℝ | x ≤ -M} ≤ Real.exp (-M ^ 2 / 2) := by
    have hint : Integrable (fun ω => Real.exp ((-M) * ω)) (gaussianReal (0:ℝ) (1:ℝ≥0)) :=
      integrable_exp_mul_gaussianReal (μ := (0:ℝ)) (v := (1:ℝ≥0)) (-M)
    have hcheb := measure_le_le_exp_mul_mgf (μ := gaussianReal (0:ℝ) (1:ℝ≥0)) (X := id)
      (t := -M) (-M) (by linarith) hint
    rw [mgf_id_gaussianReal (μ := (0:ℝ)) (v := (1:ℝ≥0))] at hcheb
    simp only [id] at hcheb
    calc (gaussianReal 0 1).real {x : ℝ | x ≤ -M}
        ≤ Real.exp (-(-M) * (-M)) * Real.exp (0 * (-M) + 1 * (-M) ^ 2 / 2) := hcheb
      _ = Real.exp (-M ^ 2 / 2) := by rw [← Real.exp_add]; ring_nf
  have hset : {x : ℝ | M < |x|} ⊆ {x : ℝ | M ≤ x} ∪ {x : ℝ | x ≤ -M} := by
    intro x hx
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hx ⊢
    by_cases hx0 : 0 ≤ x
    · left; rw [abs_of_nonneg hx0] at hx; linarith
    · push Not at hx0
      right; rw [abs_of_neg hx0] at hx; linarith
  calc (gaussianReal 0 1).real {x : ℝ | M < |x|}
      ≤ (gaussianReal 0 1).real ({x : ℝ | M ≤ x} ∪ {x : ℝ | x ≤ -M}) :=
        measureReal_mono hset (measure_ne_top _ _)
    _ ≤ (gaussianReal 0 1).real {x : ℝ | M ≤ x} + (gaussianReal 0 1).real {x : ℝ | x ≤ -M} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-M ^ 2 / 2) + Real.exp (-M ^ 2 / 2) := add_le_add hright hleft
    _ = 2 * Real.exp (-M ^ 2 / 2) := by ring

/-! ## Worked examples -/

/-- **A certificate for an interval crossing zero**, `(-1/2, 1/2]`: the checker accepts
`0.35 ≤ N(0,1)((-1/2,1/2]) ≤ 0.4` (the true mass is `≈ 0.3829`). -/
example :
    (GaussianIntervalMassCertificate.mk (35/100) (2/5) [-(1:ℚ)/2, 1/2] 0 [8]).verify = true := by
  unfold GaussianIntervalMassCertificate.verify rectSumsValid rectSums
  norm_num [densityQBounds, densityBoundsOnInterval, expNegRatBounds, expRatBoundsUnit,
    expTaylorSum, invSqrtTwoPiLo, invSqrtTwoPiHi, Finset.sum_range_succ, rectSumsValid, rectSums]

/-- **A certificate entirely in the right tail**, `(2, 3]`: the checker accepts
`0.003 ≤ N(0,1)((2,3]) ≤ 0.06` (the true mass is `≈ 0.0214`; the range-reduction/Taylor
slack here is loose, not tight — a real tail box would use a finer `expOrders`). Range-
reduction depth `k = 3` is enough since `9/2 / 2^3 = 0.5625 ≤ 1`. -/
example :
    (GaussianIntervalMassCertificate.mk (3/1000) (6/100) [(2:ℚ), 3] 3 [10]).verify = true := by
  unfold GaussianIntervalMassCertificate.verify rectSumsValid rectSums
  norm_num [densityQBounds, densityBoundsOnInterval, expNegRatBounds, expRatBoundsUnit,
    expTaylorSum, invSqrtTwoPiLo, invSqrtTwoPiHi, Finset.sum_range_succ, rectSumsValid, rectSums]

end SteinGate
