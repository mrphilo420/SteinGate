/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# M2c mechanism: Dobrushin's weighted contraction condition ⟹ exponential decay

**Main result.** *Encode Dobrushin's uniqueness coefficient condition (Dorlas–Savoie 2024,
Theorem 3.5, eqs. (3.12)–(3.13); Künsch 1982, Prop. 2.5) in its exponentially-tilted form
(Künsch 1982, Remark 3.5(iii) / Corollary 3.3) as a hypothesis structure
`DobrushinContraction`, and kernel-prove that it forces the per-site coefficient itself to
decay exponentially in the separation — `DobrushinContraction.coeff_le_exp_decay`. This is
the analytic mechanism underlying Künsch 1982 Theorem 3.2 / Corollary 3.3: "a decay of
correlation at the same speed as the [Dobrushin] coefficients."*

**What this closes and what it leaves open.** `KunschDecay.lean`'s `ExpDecayMixing`
previously assumed the exponential-decay conclusion (`le_expDecay`) wholesale, as a single
opaque structure field. This file shows that conclusion is not an independent assumption: it
follows, by a one-line convexity argument, from (a) the actual Dobrushin uniqueness
contraction condition on the coefficients `γ` (a finite, checkable, per-model condition — the
genuine content of Dobrushin's uniqueness theorem, see Dorlas–Savoie 2024 Thm 3.5) together
with (b) a raw, undecayed bound relating `alphaMixCoef` at two sites to the coefficient `γ`
between them (Künsch 1982's basic covariance/coefficient relation, eq. (3.1)/Prop. 2.5's base
case). Both (a) and (b) are still genuinely Gibbs/DLR-specific and hence external — Mathlib
has no specification/DLR formalism — but the *exponential-decay derivation itself* is now
kernel-proved rather than assumed. This mirrors the "mechanism closed, residual is the
Gibbs-specific instantiation" pattern used elsewhere in this development (e.g. obligation #1,
`KaracsonyInfill.lean`).

**Scope note.** Künsch 1982 Theorem 3.2 / Corollary 3.3 is stated and proved pointwise (for
functions localized near two individual sites `a, b`). The pre-existing `ExpDecayMixing`
interface in `KunschDecay.lean` instead bounds `alphaMixCoef` uniformly over *arbitrary finite
site sets* `A, B` by a single set-size-independent constant — a stronger uniformity than
Corollary 3.3 literally supplies (the raw bound genuinely accumulates over the sites of `A`
and `B`; see Künsch 1982 Prop. 2.5). Rather than force-fit a set-size-independent bound that
the source does not establish, this file supplies the pointwise mechanism directly (matching
Corollary 3.3's own scope) via `expDecay_singleton_of_dobrushinContraction`; the
`KunschDecay.expDecay_poly_summable` shell-counting machinery already in this development is
exactly the tool a consumer combines it with to reach the 2-D lattice sums the Bolthausen
blocking estimate needs.

**Keystones.**
- `DobrushinContraction` — the weighted Dobrushin coefficient data: a nonnegative coefficient
  kernel `γ`, a semimetric `d`, a tilting rate `lam > 0`, and the contraction bound
  `∑' a, γ a b * exp(lam * d a b) ≤ beta < 1` for every `b` (Dorlas–Savoie 2024 Thm 3.5
  (3.12)–(3.13), Künsch 1982 Remark 3.5(iii)).
- `DobrushinContraction.coeff_le_exp_decay` — the mechanism: `γ a b ≤ beta * exp(-lam * d a b)`,
  by bounding a single nonnegative term of a `tsum` by the sum itself and dividing through by
  the positive weight `exp(lam * d a b)`.
- `expDecay_singleton_of_dobrushinContraction` — the M2c-ready corollary: under a raw
  covariance-coefficient bound (the Gibbs-specific input), the pointwise `alphaMixCoef` between
  two singleton site σ-algebras decays exponentially in the site separation.

**References.**
- H. R. Künsch (1982), "Decay of correlations under Dobrushin's uniqueness condition and its
  applications," *Comm. Math. Phys.* **84**, 207–222 — Prop. 2.5, Thm 3.2, Cor. 3.3, Remark 3.5.
- T. C. Dorlas, B. Savoie (2024), "On the Wasserstein distance and the Dobrushin uniqueness
  theorem" — Theorem 3.5 (the modern, self-contained reformulation of Dobrushin's uniqueness
  condition, eqs. (3.12)–(3.13): coefficients `r(l,j) ≥ 0` with `∑_l r(l,j) < 1`).
-/
import Mathlib
import SteinGate.Lattice.CovarianceBound
import SteinGate.Lattice.FieldCovariance
import SteinGate.Lattice.Mixing
import SteinGate.Lattice.Integrability
import SteinGate.Lattice.KunschDecay

namespace SteinGate

open MeasureTheory Set
open scoped ENNReal Classical

/-! ## The weighted Dobrushin contraction condition -/

/-- **Dobrushin's weighted contraction condition** (Dorlas–Savoie 2024 Thm 3.5 eqs.
(3.12)–(3.13), exponentially tilted per Künsch 1982 Remark 3.5(iii)/Corollary 3.3). *A
nonnegative coefficient kernel `γ` on the site type `L`, a semimetric `d`, a tilting rate
`lam > 0`, and a contraction constant `beta < 1` such that for every site `b`, the
`lam`-tilted row sum `∑' a, γ a b * exp(lam · d a b)` is summable and bounded by `beta`.* This
is the actual content of Dobrushin's uniqueness theorem for the site type `L` — a finite,
per-model, checkable condition on the interaction coefficients, not a wholesale assumption of
correlation decay. -/
structure DobrushinContraction (L : Type*) where
  /-- **The Dobrushin coefficient kernel** `γ a b` (Dorlas–Savoie 2024's `r(a,b)`, Künsch
  1982's `γ_{ab}`). -/
  γ : L → L → ℝ
  /-- **Field: nonnegativity of `γ`.** -/
  γ_nonneg : ∀ a b, 0 ≤ γ a b
  /-- **Field: the semimetric `d` on sites** (nonnegative, symmetric). -/
  d : L → L → ℝ
  /-- **Field: `d` nonnegativity.** -/
  d_nonneg : ∀ a b, 0 ≤ d a b
  /-- **Field: `d` symmetry.** -/
  d_comm : ∀ a b, d a b = d b a
  /-- **Field: the tilting rate `lam`** (the exponential-decay rate the conclusion inherits). -/
  lam : ℝ
  /-- **Field: `lam` positivity.** -/
  lam_pos : 0 < lam
  /-- **Field: the contraction constant `beta`** (Dorlas–Savoie 2024's uniqueness threshold). -/
  beta : ℝ
  /-- **Field: `beta < 1`**, the Dobrushin uniqueness threshold. -/
  beta_lt_one : beta < 1
  /-- **Field: summability of the tilted row sum**, for every site `b`. -/
  summable_weighted : ∀ b, Summable (fun a => γ a b * Real.exp (lam * d a b))
  /-- **Field: the weighted Dobrushin condition itself** — for every site `b`, the tilted row
  sum is at most `beta`. This is Dorlas–Savoie 2024 Thm 3.5 (3.12)–(3.13) after Künsch's
  exponential tilting: the genuine, checkable content of Dobrushin's uniqueness theorem. -/
  weighted_dobrushin : ∀ b, (∑' a, γ a b * Real.exp (lam * d a b)) ≤ beta

namespace DobrushinContraction

variable {L : Type*}

/-- **The mechanism (Künsch 1982 Thm 3.2 / Cor. 3.3): the weighted Dobrushin condition forces
the coefficient itself to decay exponentially in the site separation**, at exactly the tilting
rate `lam` — Künsch's own headline description, "a decay of correlation at the same speed as
the coefficients." *Proof:* a single nonnegative term of the `tsum` in `weighted_dobrushin b`
is at most the whole sum, hence at most `beta`; dividing through by the positive weight
`exp(lam · d a b)` gives the claim. This is the entire analytic content of the mechanism — no
Gibbs/DLR structure is used, only that `γ` is nonnegative and `weighted_dobrushin` holds. -/
theorem coeff_le_exp_decay (h : DobrushinContraction L) (a b : L) :
    h.γ a b ≤ h.beta * Real.exp (-(h.lam) * h.d a b) := by
  have hpos : 0 < Real.exp (h.lam * h.d a b) := Real.exp_pos _
  have hterm : h.γ a b * Real.exp (h.lam * h.d a b)
      ≤ ∑' a', h.γ a' b * Real.exp (h.lam * h.d a' b) := by
    have := (h.summable_weighted b).sum_le_tsum {a}
      (fun a' _ => mul_nonneg (h.γ_nonneg a' b) (Real.exp_pos _).le)
    simpa using this
  have hle : h.γ a b * Real.exp (h.lam * h.d a b) ≤ h.beta :=
    hterm.trans (h.weighted_dobrushin b)
  have hdiv : h.γ a b ≤ h.beta / Real.exp (h.lam * h.d a b) := (le_div_iff₀ hpos).mpr hle
  rwa [div_eq_mul_inv, ← Real.exp_neg, ← neg_mul] at hdiv

end DobrushinContraction

/-! ## The finite-range bridge: plain Dobrushin ⟹ weighted Dobrushin -/

/-- **Künsch 1982 Remark 3.5(iii): the finite-range bridge from Dobrushin's original
(un-tilted) uniqueness condition to the weighted (tilted) one `DobrushinContraction`
needs.** *If the coefficient kernel `γ` is supported within range `N` of the diagonal
(`γ a b ≠ 0 ⟹ d a b ≤ N`) and satisfies the plain Dobrushin condition
`∑' a, γ a b ≤ gammaStar < 1` for every `b`, then for any tilting rate `lam` small enough
that `gammaStar · exp(lam · N) < 1`, the weighted condition holds with
`beta := gammaStar · exp(lam · N)`.* This is exactly Künsch's remark: "if `(p_V)` is of
finite range … then `∑ γ_ab ≤ γ* < 1` implies `∑ γ_ab exp(λ|a−b|) ≤ γ*exp(λN) < 1` if `λ`
is small enough" — the un-tilted Dobrushin uniqueness condition (Dorlas–Savoie 2024 Thm
3.5 (3.13)) is exactly what a finite-range Gibbs specification supplies, so this bridge is
the last analytic step needed before `DobrushinContraction.coeff_le_exp_decay` applies.
*Proof:* every nonzero term of the tilted row sum has `d a b ≤ N`, so
`γ a b · exp(lam·d a b) ≤ γ a b · exp(lam·N)` termwise (the zero terms trivially match);
summing and using `∑' a, γ a b ≤ gammaStar` gives the bound. -/
noncomputable def DobrushinContraction.ofFiniteRange {L : Type*} (γ : L → L → ℝ)
    (γ_nonneg : ∀ a b, 0 ≤ γ a b) (d : L → L → ℝ) (d_nonneg : ∀ a b, 0 ≤ d a b)
    (d_comm : ∀ a b, d a b = d b a) (N : ℝ)
    (hrange : ∀ a b, γ a b ≠ 0 → d a b ≤ N) (gammaStar : ℝ)
    (hsummable : ∀ b, Summable (fun a => γ a b))
    (hplain : ∀ b, (∑' a, γ a b) ≤ gammaStar) (lam : ℝ) (hlam_pos : 0 < lam)
    (hlam_small : gammaStar * Real.exp (lam * N) < 1) : DobrushinContraction L := by
  have htermle : ∀ b a, γ a b * Real.exp (lam * d a b) ≤ γ a b * Real.exp (lam * N) := by
    intro b a
    rcases eq_or_ne (γ a b) 0 with hz | hz
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [hrange a b hz])) (γ_nonneg a b)
  have hsummable_tilted : ∀ b, Summable (fun a => γ a b * Real.exp (lam * d a b)) := by
    intro b
    refine Summable.of_nonneg_of_le
      (fun a => mul_nonneg (γ_nonneg a b) (Real.exp_pos _).le) (htermle b)
      ((hsummable b).mul_right _)
  refine
    { γ := γ, γ_nonneg := γ_nonneg, d := d, d_nonneg := d_nonneg, d_comm := d_comm
      lam := lam, lam_pos := hlam_pos, beta := gammaStar * Real.exp (lam * N)
      beta_lt_one := hlam_small, summable_weighted := hsummable_tilted, weighted_dobrushin := ?_ }
  intro b
  calc ∑' a, γ a b * Real.exp (lam * d a b)
      ≤ ∑' a, γ a b * Real.exp (lam * N) :=
        Summable.tsum_le_tsum (htermle b) (hsummable_tilted b) ((hsummable b).mul_right _)
    _ = (∑' a, γ a b) * Real.exp (lam * N) := tsum_mul_right
    _ ≤ gammaStar * Real.exp (lam * N) :=
        mul_le_mul_of_nonneg_right (hplain b) (Real.exp_pos _).le

/-! ## M2c corollary: pointwise exponential decay of `alphaMixCoef` -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- **The M2c mechanism, wired into `alphaMixCoef`.** *Given a raw (undecayed) bound relating
the $\alpha$-mixing coefficient between two single-site $\sigma$-algebras to the Dobrushin
coefficient — Künsch 1982's basic covariance/coefficient relation, eq. (3.1)/Prop. 2.5's base
case, an honest Gibbs-specific input this artifact does not (and cannot, absent a Mathlib
DLR/specification formalism) discharge — the weighted Dobrushin contraction condition forces
`alphaMixCoef` itself to decay exponentially in the site separation.* This is the pointwise
(Künsch Cor. 3.3 scope) form of the previously wholesale-assumed `ExpDecayMixing.le_expDecay`
field of `KunschDecay.lean`: the exponential-decay *derivation* is now kernel-proved, and the
residual is exactly the two named Gibbs-specific hypotheses (the raw coefficient relation, and
the contraction condition's verification for a concrete specification). -/
theorem expDecay_singleton_of_dobrushinContraction
    (X : Plane → Ω → ℝ) (h : DobrushinContraction Plane)
    (hraw : ∀ a b : Plane,
      @alphaMixCoef Ω _ μ (fieldSigma X {a}) (fieldSigma X {b}) ≤ h.γ a b) :
    ∀ a b : Plane,
      @alphaMixCoef Ω _ μ (fieldSigma X {a}) (fieldSigma X {b})
        ≤ h.beta * Real.exp (-(h.lam) * h.d a b) :=
  fun a b => (hraw a b).trans (h.coeff_le_exp_decay a b)

/-! ## Föllmer's covariance estimate: the Neumann-series resolvent `D` and its exponential decay

**H. Föllmer (1982), "A Covariance Estimate for Gibbs Measures," *J. Funct. Anal.* 46,
387–395.** Föllmer's Lemma 2.3 shows, by direct induction on finite coordinate sets using only
the tower property of conditional expectation (no Wasserstein distance, no coupling), that
`|Cov_μ(f,g)| ≤ (1/4) Σᵢ Σₖ δᵢ(f) · D_ik · δₖ(g)`, where `D := Σₙ Cⁿ` is the Neumann series of
Dobrushin's coefficient matrix `C` (this file's `γ`). This removes the Wasserstein/coupling
requirement that four independent Gibbs-uniqueness papers (Dobrushin 1970, Wu 2006, and three
more surveyed 2026-07-05) confirmed as the genuine M2c barrier — the residual narrows to a
single named Gibbs/DLR-specific hypothesis (Föllmer's Lemma 2.3 conclusion itself), exactly the
hypothesis-interface pattern this development already uses elsewhere.

**What is proved here (sorry-free, `ℝ≥0∞`-valued to avoid summability side-conditions in the
Tonelli/Fubini-style `tsum` manipulations):**
- `Cpow γ n` — the iterated matrix power `γⁿ` (convolution via `tsum`), and
  `Cpow_col_sum_le`/`Cpow_tilted_col_sum_le` — its (tilted) column sums decay like `βⁿ`.
- `Dsum γ := Σₙ Cpow γ n` — Föllmer's `D`, and `Dsum_col_sum_le`/`Dsum_tilted_col_sum_le` — its
  (tilted) column sums are bounded by `(1-β)⁻¹` (the Neumann-series resolvent bound, the
  finiteness content of Dobrushin's/Föllmer's comparison theorem).
- `Dsum_pointwise_le`/`Dsum_toReal_pointwise_le` — **`D` itself decays exponentially** in the
  site separation, at rate `lam`, with constant `(1-β)⁻¹` — genuinely new content beyond
  Föllmer's own paper (which only needs finiteness of `D`, not its decay rate); this is exactly
  what `alphaMixCoef`'s consumers need.
- `Dsum_subset_le` — **the set-size-independent generalization**: for an *arbitrary* set `A` of
  sites (no finiteness needed) and a single site `k`, `Σᵢ∈A D_ik` is bounded by the *same*
  constant `(1-β)⁻¹`, decaying in `dist(A,k) := inf_{i∈A} d(i,k)`, with **no dependence on the
  size of `A`** — matching the `Set Plane` (not `Finset`) scope of `KunschDecay.ExpDecayMixing`.
  *Proof idea:* summing nonnegative terms over a subset of a tsum can never exceed the full
  tsum, so `Dsum_tilted_col_sum_le`'s `(1-β)⁻¹` bound applies verbatim to the weighted sum over
  `A`; the exponential factor is then pulled out using that every `i ∈ A` has
  `d(i,k) ≥ dist(A,k)`.
-/

variable {L : Type*}

/-- Iterated "matrix power" of a nonnegative coefficient kernel, valued in `ℝ≥0∞` so that
convolution (`tsum`) is always well-defined with no summability side conditions (Tonelli).
`Cpow γ 0` is the identity kernel; `Cpow γ (n+1) i j = ∑'_k Cpow γ n i k * γ k j`. -/
noncomputable def Cpow (γ : L → L → ℝ≥0∞) : ℕ → L → L → ℝ≥0∞
  | 0 => fun i j => if i = j then 1 else 0
  | (n+1) => fun i j => ∑' k, Cpow γ n i k * γ k j

/-- If `γ`'s column sums are all `≤ β`, then `Cpow γ n`'s column sums are all `≤ β^n`. -/
theorem Cpow_col_sum_le (γ : L → L → ℝ≥0∞) {β : ℝ≥0∞} (hle : ∀ b, (∑' a, γ a b) ≤ β) :
    ∀ n b, (∑' a, Cpow γ n a b) ≤ β ^ n := by
  intro n
  induction n with
  | zero =>
    intro b
    simp only [Cpow, pow_zero]
    rw [tsum_eq_single b (fun a hab => by simp [hab])]
    simp
  | succ n ih =>
    intro b
    calc ∑' a, Cpow γ (n+1) a b
        = ∑' a, ∑' k, Cpow γ n a k * γ k b := rfl
      _ = ∑' k, ∑' a, Cpow γ n a k * γ k b := ENNReal.tsum_comm
      _ = ∑' k, (∑' a, Cpow γ n a k) * γ k b := by
          congr 1; funext k; rw [ENNReal.tsum_mul_right]
      _ ≤ ∑' k, β ^ n * γ k b := by
          apply ENNReal.tsum_le_tsum
          intro k
          exact mul_le_mul_left (ih k) _
      _ = β ^ n * ∑' k, γ k b := ENNReal.tsum_mul_left
      _ ≤ β ^ n * β := mul_le_mul_right (hle b) _
      _ = β ^ (n+1) := by rw [pow_succ]

/-- The Neumann series `D = ∑_{n≥0} γ^n` (Föllmer's `D`), valued in `ℝ≥0∞`. -/
noncomputable def Dsum (γ : L → L → ℝ≥0∞) (i j : L) : ℝ≥0∞ := ∑' n, Cpow γ n i j

/-- **The Neumann-series resolvent bound** (the finiteness content of Dobrushin's/Föllmer's
comparison theorem): if `γ`'s column sums are uniformly `≤ β < 1`, then `D`'s column sums
are uniformly `≤ 1/(1-β)`. -/
theorem Dsum_col_sum_le (γ : L → L → ℝ≥0∞) {β : ℝ≥0∞} (_hβ1 : β < 1)
    (hle : ∀ b, (∑' a, γ a b) ≤ β) (j : L) :
    (∑' i, Dsum γ i j) ≤ (1 - β)⁻¹ := by
  have hcb := Cpow_col_sum_le γ hle
  calc ∑' i, Dsum γ i j = ∑' i, ∑' n, Cpow γ n i j := rfl
    _ = ∑' n, ∑' i, Cpow γ n i j := ENNReal.tsum_comm
    _ ≤ ∑' n, β ^ n := ENNReal.tsum_le_tsum (fun n => hcb n j)
    _ = (1 - β)⁻¹ := ENNReal.tsum_geometric β

/-- The weight `w a b := exp(lam * d a b)` is submultiplicative along the triangle
inequality: `w a b ≤ w a k * w k b`. -/
theorem weight_tri_le (d : L → L → ℝ) (lam : ℝ) (hlam0 : 0 ≤ lam)
    (dtri : ∀ a b c, d a c ≤ d a b + d b c) (a k b : L) :
    ENNReal.ofReal (Real.exp (lam * d a b))
      ≤ ENNReal.ofReal (Real.exp (lam * d a k)) * ENNReal.ofReal (Real.exp (lam * d k b)) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  nlinarith [dtri a k b]

/-- **Exponential decay of the tilted column sums of `Cpow`**: if `γ`'s tilted column sums
(`∑'_a γ a b · exp(lam · d a b)`) are all `≤ β`, and `d` satisfies the triangle inequality,
then `Cpow γ n`'s tilted column sums are also `≤ β^n`. This is the key step towards showing
`D` itself decays exponentially, not just is finite. -/
theorem Cpow_tilted_col_sum_le (γ : L → L → ℝ≥0∞) (d : L → L → ℝ) (lam : ℝ) (hlam0 : 0 ≤ lam)
    (dtri : ∀ a b c, d a c ≤ d a b + d b c) (dself : ∀ a, d a a = 0)
    {β : ℝ≥0∞} (hle : ∀ b, (∑' a, γ a b * ENNReal.ofReal (Real.exp (lam * d a b))) ≤ β) :
    ∀ n b, (∑' a, Cpow γ n a b * ENNReal.ofReal (Real.exp (lam * d a b))) ≤ β ^ n := by
  intro n
  induction n with
  | zero =>
    intro b
    simp only [Cpow, pow_zero]
    rw [tsum_eq_single b (fun a hab => by simp [hab])]
    simp [dself]
  | succ n ih =>
    intro b
    calc ∑' a, Cpow γ (n+1) a b * ENNReal.ofReal (Real.exp (lam * d a b))
        = ∑' a, (∑' k, Cpow γ n a k * γ k b) * ENNReal.ofReal (Real.exp (lam * d a b)) := rfl
      _ = ∑' a, ∑' k, Cpow γ n a k * γ k b * ENNReal.ofReal (Real.exp (lam * d a b)) := by
          congr 1; funext a; rw [ENNReal.tsum_mul_right]
      _ ≤ ∑' a, ∑' k, Cpow γ n a k * γ k b
            * (ENNReal.ofReal (Real.exp (lam * d a k))
              * ENNReal.ofReal (Real.exp (lam * d k b))) := by
          apply ENNReal.tsum_le_tsum; intro a
          apply ENNReal.tsum_le_tsum; intro k
          exact mul_le_mul_right (weight_tri_le d lam hlam0 dtri a k b) _
      _ = ∑' a, ∑' k, (Cpow γ n a k * ENNReal.ofReal (Real.exp (lam * d a k)))
            * (γ k b * ENNReal.ofReal (Real.exp (lam * d k b))) := by
          congr 1; funext a; congr 1; funext k; ring
      _ = ∑' k, ∑' a, (Cpow γ n a k * ENNReal.ofReal (Real.exp (lam * d a k)))
            * (γ k b * ENNReal.ofReal (Real.exp (lam * d k b))) := ENNReal.tsum_comm
      _ = ∑' k, (∑' a, Cpow γ n a k * ENNReal.ofReal (Real.exp (lam * d a k)))
            * (γ k b * ENNReal.ofReal (Real.exp (lam * d k b))) := by
          congr 1; funext k; rw [ENNReal.tsum_mul_right]
      _ ≤ ∑' k, β ^ n * (γ k b * ENNReal.ofReal (Real.exp (lam * d k b))) := by
          apply ENNReal.tsum_le_tsum; intro k
          exact mul_le_mul_left (ih k) _
      _ = β ^ n * ∑' k, γ k b * ENNReal.ofReal (Real.exp (lam * d k b)) := ENNReal.tsum_mul_left
      _ ≤ β ^ n * β := mul_le_mul_right (hle b) _
      _ = β ^ (n+1) := by rw [pow_succ]

theorem Dsum_tilted_col_sum_le (γ : L → L → ℝ≥0∞) (d : L → L → ℝ) (lam : ℝ) (hlam0 : 0 ≤ lam)
    (dtri : ∀ a b c, d a c ≤ d a b + d b c) (dself : ∀ a, d a a = 0)
    {β : ℝ≥0∞} (_hβ1 : β < 1)
    (hle : ∀ b, (∑' a, γ a b * ENNReal.ofReal (Real.exp (lam * d a b))) ≤ β) (j : L) :
    (∑' i, Dsum γ i j * ENNReal.ofReal (Real.exp (lam * d i j))) ≤ (1 - β)⁻¹ := by
  have hcb := Cpow_tilted_col_sum_le γ d lam hlam0 dtri dself hle
  calc ∑' i, Dsum γ i j * ENNReal.ofReal (Real.exp (lam * d i j))
      = ∑' i, (∑' n, Cpow γ n i j) * ENNReal.ofReal (Real.exp (lam * d i j)) := rfl
    _ = ∑' i, ∑' n, Cpow γ n i j * ENNReal.ofReal (Real.exp (lam * d i j)) := by
        congr 1; funext i; rw [ENNReal.tsum_mul_right]
    _ = ∑' n, ∑' i, Cpow γ n i j * ENNReal.ofReal (Real.exp (lam * d i j)) := ENNReal.tsum_comm
    _ ≤ ∑' n, β ^ n := ENNReal.tsum_le_tsum (fun n => hcb n j)
    _ = (1 - β)⁻¹ := ENNReal.tsum_geometric β

/-- **Pointwise exponential decay of `D` itself** (Föllmer's resolvent, the genuinely new
content beyond Föllmer's own paper): a single entry `D i j` is at most one term of the tilted
column-sum tsum bounded by `Dsum_tilted_col_sum_le`, so dividing by the positive weight gives
`D i j ≤ (1-β)⁻¹ · exp(-lam · d i j)` — exactly mirroring `coeff_le_exp_decay`'s single-term-vs-
tsum argument, now one level up the Neumann series. -/
theorem Dsum_pointwise_le (γ : L → L → ℝ≥0∞) (d : L → L → ℝ) (lam : ℝ) (hlam0 : 0 ≤ lam)
    (dtri : ∀ a b c, d a c ≤ d a b + d b c) (dself : ∀ a, d a a = 0)
    {β : ℝ≥0∞} (hβ1 : β < 1)
    (hle : ∀ b, (∑' a, γ a b * ENNReal.ofReal (Real.exp (lam * d a b))) ≤ β) (i j : L) :
    Dsum γ i j ≤ (1 - β)⁻¹ * ENNReal.ofReal (Real.exp (-(lam) * d i j)) := by
  have hterm : Dsum γ i j * ENNReal.ofReal (Real.exp (lam * d i j))
      ≤ ∑' i', Dsum γ i' j * ENNReal.ofReal (Real.exp (lam * d i' j)) :=
    ENNReal.le_tsum (f := fun i' => Dsum γ i' j * ENNReal.ofReal (Real.exp (lam * d i' j))) i
  have hle2 : Dsum γ i j * ENNReal.ofReal (Real.exp (lam * d i j)) ≤ (1 - β)⁻¹ :=
    hterm.trans (Dsum_tilted_col_sum_le γ d lam hlam0 dtri dself hβ1 hle j)
  have hwpos : 0 < Real.exp (lam * d i j) := Real.exp_pos _
  have hwlt : ENNReal.ofReal (Real.exp (lam * d i j)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hwne : ENNReal.ofReal (Real.exp (lam * d i j)) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le, hwpos]
  rw [← ENNReal.le_div_iff_mul_le (Or.inl hwne) (Or.inl hwlt)] at hle2
  refine hle2.trans_eq ?_
  rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hwpos, ← Real.exp_neg]
  ring_nf

/-- The real-valued Föllmer resolvent bound: `D i j`, converted to `ℝ` via `.toReal`, decays
exponentially in `d i j` at rate `lam`, with the explicit constant `(1-β)⁻¹.toReal`. -/
theorem Dsum_toReal_pointwise_le (γ : L → L → ℝ≥0∞) (d : L → L → ℝ) (lam : ℝ) (hlam0 : 0 ≤ lam)
    (dtri : ∀ a b c, d a c ≤ d a b + d b c) (dself : ∀ a, d a a = 0)
    {β : ℝ≥0∞} (hβ1 : β < 1)
    (hle : ∀ b, (∑' a, γ a b * ENNReal.ofReal (Real.exp (lam * d a b))) ≤ β) (i j : L) :
    (Dsum γ i j).toReal ≤ (1 - β)⁻¹.toReal * Real.exp (-(lam) * d i j) := by
  have hb := Dsum_pointwise_le γ d lam hlam0 dtri dself hβ1 hle i j
  have h1 : ((1 - β)⁻¹ * ENNReal.ofReal (Real.exp (-(lam) * d i j))).toReal
      = (1 - β)⁻¹.toReal * Real.exp (-(lam) * d i j) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [← h1]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by
    intro h; rw [tsub_eq_zero_iff_le] at h; exact absurd h (not_le.mpr hβ1)))
    ENNReal.ofReal_ne_top) hb

/-- **Set-size-independent tail bound**: for an *arbitrary* set `A` of sites (no finiteness
needed) and a single site `k`, the sum of `D i k` over `i ∈ A` is bounded by the same constant
`(1-β)⁻¹`, decaying exponentially in `dAk := inf over i ∈ A of d i k` — with **no dependence on
the size of `A`**. This is the genuine set generalization Föllmer's covariance estimate needs
(matching the `Set Plane` signature of `KunschDecay.ExpDecayMixing`, not merely a `Finset`):
summing only nonnegative terms over a *subset* of the column-sum tsum can never exceed the full
tsum (via the indicator trick), so the same `(1-β)⁻¹` bound from `Dsum_tilted_col_sum_le`
applies verbatim; the exponential factor is then pulled out using that every `i ∈ A` has
`d i k ≥ dAk`. -/
theorem Dsum_subset_le (γ : L → L → ℝ≥0∞) (d : L → L → ℝ) (lam : ℝ) (hlam0 : 0 ≤ lam)
    (dtri : ∀ a b c, d a c ≤ d a b + d b c) (dself : ∀ a, d a a = 0)
    {β : ℝ≥0∞} (hβ1 : β < 1)
    (hle : ∀ b, (∑' a, γ a b * ENNReal.ofReal (Real.exp (lam * d a b))) ≤ β)
    (A : Set L) (k : L) (dAk : ℝ) (hdAk : ∀ i ∈ A, dAk ≤ d i k) :
    (∑' i : A, Dsum γ (i : L) k) ≤ (1 - β)⁻¹ * ENNReal.ofReal (Real.exp (-(lam) * dAk)) := by
  set w0 : ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam * dAk)) with hw0def
  have hw0pos : 0 < Real.exp (lam * dAk) := Real.exp_pos _
  have hw0ne : w0 ≠ 0 := by simp [hw0def, ENNReal.ofReal_eq_zero, not_le, hw0pos]
  have hw0top : w0 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hstep : ∀ i : A, Dsum γ (i : L) k
      ≤ Dsum γ (i : L) k * ENNReal.ofReal (Real.exp (lam * d (i : L) k)) * w0⁻¹ := by
    intro i
    have hwge : w0 ≤ ENNReal.ofReal (Real.exp (lam * d (i : L) k)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have := hdAk (i : L) i.2
      nlinarith
    have hge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (lam * d (i : L) k)) * w0⁻¹ := by
      have hh := mul_le_mul_left hwge w0⁻¹
      rwa [ENNReal.mul_inv_cancel hw0ne hw0top] at hh
    calc Dsum γ (i : L) k = Dsum γ (i : L) k * 1 := (mul_one _).symm
      _ ≤ Dsum γ (i : L) k * (ENNReal.ofReal (Real.exp (lam * d (i : L) k)) * w0⁻¹) :=
          mul_le_mul_right hge1 _
      _ = Dsum γ (i : L) k * ENNReal.ofReal (Real.exp (lam * d (i : L) k)) * w0⁻¹ := by ring
  calc ∑' i : A, Dsum γ (i : L) k
      ≤ ∑' i : A, Dsum γ (i : L) k * ENNReal.ofReal (Real.exp (lam * d (i : L) k)) * w0⁻¹ :=
        ENNReal.tsum_le_tsum hstep
    _ = (∑' i : A, Dsum γ (i : L) k * ENNReal.ofReal (Real.exp (lam * d (i : L) k))) * w0⁻¹ := by
        rw [ENNReal.tsum_mul_right]
    _ ≤ (∑' i : L, Dsum γ i k * ENNReal.ofReal (Real.exp (lam * d i k))) * w0⁻¹ := by
        apply mul_le_mul_left
        rw [tsum_subtype A (fun i => Dsum γ i k * ENNReal.ofReal (Real.exp (lam * d i k)))]
        apply ENNReal.tsum_le_tsum
        intro i
        exact Set.indicator_apply_le (fun _ => le_refl _)
    _ ≤ (1 - β)⁻¹ * w0⁻¹ := by
        apply mul_le_mul_left
        exact Dsum_tilted_col_sum_le γ d lam hlam0 dtri dself hβ1 hle k
    _ = (1 - β)⁻¹ * ENNReal.ofReal (Real.exp (-(lam) * dAk)) := by
        rw [hw0def, ← ENNReal.ofReal_inv_of_pos hw0pos, ← Real.exp_neg]
        ring_nf

/-- **The `ENNReal`-cast tilted row-sum bound transfers from a `DobrushinContraction`'s
real-valued `weighted_dobrushin` field** — the bridge letting Föllmer's `ℝ≥0∞`-valued machinery
consume the project's existing real-valued Dobrushin data. -/
theorem ennreal_weighted_dobrushin_of_real {L : Type*} (γ : L → L → ℝ) (γ_nonneg : ∀ a b, 0 ≤ γ a b)
    (d : L → L → ℝ) (lam : ℝ) {beta : ℝ}
    (hsummable : ∀ b, Summable (fun a => γ a b * Real.exp (lam * d a b)))
    (hle : ∀ b, (∑' a, γ a b * Real.exp (lam * d a b)) ≤ beta) (b : L) :
    (∑' a, ENNReal.ofReal (γ a b) * ENNReal.ofReal (Real.exp (lam * d a b)))
      ≤ ENNReal.ofReal beta := by
  have hnonneg : ∀ a, 0 ≤ γ a b * Real.exp (lam * d a b) :=
    fun a => mul_nonneg (γ_nonneg a b) (Real.exp_pos _).le
  calc ∑' a, ENNReal.ofReal (γ a b) * ENNReal.ofReal (Real.exp (lam * d a b))
      = ∑' a, ENNReal.ofReal (γ a b * Real.exp (lam * d a b)) := by
        congr 1; funext a; rw [ENNReal.ofReal_mul (γ_nonneg a b)]
    _ = ENNReal.ofReal (∑' a, γ a b * Real.exp (lam * d a b)) :=
        (ENNReal.ofReal_tsum_of_nonneg hnonneg (hsummable b)).symm
    _ ≤ ENNReal.ofReal beta := ENNReal.ofReal_le_ofReal (hle b)

/-! ## M2c corollary: Föllmer's covariance estimate, wired to `alphaMixCoef` over arbitrary sets -/

omit [IsProbabilityMeasure μ] in
/-- **The Föllmer/M2c mechanism, wired into `alphaMixCoef` over an *arbitrary set* `A` of
sites against a single site `k`** — the genuine generalization beyond
`expDecay_singleton_of_dobrushinContraction`'s singleton-vs-singleton scope. *Given Föllmer's
raw (undecayed) covariance-estimate conclusion — an honest Gibbs/DLR-specific input this
artifact does not (and cannot, absent a Mathlib DLR/specification formalism) discharge — the
weighted Dobrushin contraction condition, together with the triangle inequality for `d` and
`d`'s vanishing on the diagonal, forces `alphaMixCoef(σ(X_A), σ(X_k))` to decay exponentially
in `dist(A,k) := inf_{i∈A} d(i,k)`, with a constant independent of `|A|`.* This is the
`Set Plane`-scoped advance the file's original scope note flagged as needed by
`KunschDecay.ExpDecayMixing` but not literally supplied by Künsch's own Corollary 3.3 — Föllmer's
D-weighted estimate supplies it directly via `Dsum_subset_le`. -/
theorem expDecay_subset_of_dobrushinContraction_follmer
    (X : Plane → Ω → ℝ) (h : DobrushinContraction Plane)
    (dtri : ∀ a b c, h.d a c ≤ h.d a b + h.d b c) (dself : ∀ a, h.d a a = 0)
    (A : Set Plane) (k : Plane) (dAk : ℝ) (hdAk : ∀ i ∈ A, dAk ≤ h.d i k)
    (hraw : @alphaMixCoef Ω _ μ (fieldSigma X A) (fieldSigma X {k})
      ≤ (∑' i : A, Dsum (fun a b => ENNReal.ofReal (h.γ a b)) (i : Plane) k).toReal) :
    @alphaMixCoef Ω _ μ (fieldSigma X A) (fieldSigma X {k})
      ≤ (1 - h.beta)⁻¹ * Real.exp (-(h.lam) * dAk) := by
  have hle : ∀ b, (∑' a, ENNReal.ofReal (h.γ a b)
      * ENNReal.ofReal (Real.exp (h.lam * h.d a b))) ≤ ENNReal.ofReal h.beta :=
    ennreal_weighted_dobrushin_of_real h.γ h.γ_nonneg h.d h.lam
      (h.summable_weighted) h.weighted_dobrushin
  have hβENN : ENNReal.ofReal h.beta < 1 := by
    have hβnonneg : 0 ≤ h.beta := le_trans
      (tsum_nonneg (fun a => mul_nonneg (h.γ_nonneg a k) (Real.exp_pos _).le))
      (h.weighted_dobrushin k)
    exact ENNReal.ofReal_lt_one.mpr h.beta_lt_one
  have hsub := Dsum_subset_le (fun a b => ENNReal.ofReal (h.γ a b)) h.d h.lam h.lam_pos.le
    dtri dself hβENN hle A k dAk hdAk
  have htoReal : (∑' i : A, Dsum (fun a b => ENNReal.ofReal (h.γ a b)) (i : Plane) k).toReal
      ≤ ((1 - ENNReal.ofReal h.beta)⁻¹ * ENNReal.ofReal (Real.exp (-(h.lam) * dAk))).toReal :=
    ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by
        intro heq; rw [tsub_eq_zero_iff_le] at heq; exact absurd heq (not_le.mpr hβENN)))
        ENNReal.ofReal_ne_top)
      hsub
  have hfinal : ((1 - ENNReal.ofReal h.beta)⁻¹ * ENNReal.ofReal (Real.exp (-(h.lam) * dAk))).toReal
      = (1 - ENNReal.ofReal h.beta)⁻¹.toReal * Real.exp (-(h.lam) * dAk) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hbetaEq : (1 - ENNReal.ofReal h.beta)⁻¹.toReal = (1 - h.beta)⁻¹ := by
    have hβnonneg : 0 ≤ h.beta := le_trans
      (tsum_nonneg (fun a => mul_nonneg (h.γ_nonneg a k) (Real.exp_pos _).le))
      (h.weighted_dobrushin k)
    have hβlt1 := h.beta_lt_one
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hβnonneg,
      ← ENNReal.ofReal_inv_of_pos (by linarith : (0:ℝ) < 1 - h.beta),
      ENNReal.toReal_ofReal (by positivity)]
  rw [hbetaEq] at hfinal
  calc @alphaMixCoef Ω _ μ (fieldSigma X A) (fieldSigma X {k})
      ≤ (∑' i : A, Dsum (fun a b => ENNReal.ofReal (h.γ a b)) (i : Plane) k).toReal := hraw
    _ ≤ _ := htoReal
    _ = _ := hfinal

/-! ## The bilateral generalization: arbitrary `A` vs. finite `B`

The previous theorem's scope is arbitrary `A` vs. a *singleton* `k`. Summing that one-sided
bound over a *finite* `B` gives a genuinely bilateral bound — size-independent in `A`, but
(inherently, as the file's earlier scope note on `KunschDecay.ExpDecayMixing` already
anticipated) linear in `|B|`. A bound with **no** dependence on either set's size does not
follow from this Neumann-series structure alone: for a *fixed* site `i`, the total mass
`Σ'_k D_ik` is bounded (via `Dsum_col_sum_le`), but summing that bound over `i ∈ A` scales with
`|A|` — genuine joint size-independence would need the lattice's shell-counting geometry
(`KunschDecay.expDecay_poly_summable`) to control the growth, not the Föllmer/Dobrushin
mechanism by itself. For the Bolthausen blocking estimate's actual use (finite, bounded-size
blocks), a linear-in-`|B|` bound is exactly what the existing shell-counting machinery already
combines with. -/

/-- Finiteness of the subset-restricted Dsum tsum (needed to transfer to `ℝ`). -/
theorem Dsum_subset_ne_top (γ : L → L → ℝ≥0∞) (d : L → L → ℝ) (lam : ℝ) (hlam0 : 0 ≤ lam)
    (dtri : ∀ a b c, d a c ≤ d a b + d b c) (dself : ∀ a, d a a = 0)
    {β : ℝ≥0∞} (hβ1 : β < 1)
    (hle : ∀ b, (∑' a, γ a b * ENNReal.ofReal (Real.exp (lam * d a b))) ≤ β)
    (A : Set L) (k : L) (dAk : ℝ) (hdAk : ∀ i ∈ A, dAk ≤ d i k) :
    (∑' i : A, Dsum γ (i : L) k) ≠ ⊤ := by
  have hb := Dsum_subset_le γ d lam hlam0 dtri dself hβ1 hle A k dAk hdAk
  refine ne_top_of_le_ne_top ?_ hb
  refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
  exact ENNReal.inv_ne_top.mpr (by
    intro heq; rw [tsub_eq_zero_iff_le] at heq; exact absurd heq (not_le.mpr hβ1))

/-- The real-valued version of `Dsum_subset_le`. -/
theorem Dsum_subset_toReal_le (γ : L → L → ℝ≥0∞) (d : L → L → ℝ) (lam : ℝ) (hlam0 : 0 ≤ lam)
    (dtri : ∀ a b c, d a c ≤ d a b + d b c) (dself : ∀ a, d a a = 0)
    {β : ℝ≥0∞} (hβ1 : β < 1)
    (hle : ∀ b, (∑' a, γ a b * ENNReal.ofReal (Real.exp (lam * d a b))) ≤ β)
    (A : Set L) (k : L) (dAk : ℝ) (hdAk : ∀ i ∈ A, dAk ≤ d i k) :
    (∑' i : A, Dsum γ (i : L) k).toReal ≤ (1 - β)⁻¹.toReal * Real.exp (-(lam) * dAk) := by
  have hb := Dsum_subset_le γ d lam hlam0 dtri dself hβ1 hle A k dAk hdAk
  have h1 : ((1 - β)⁻¹ * ENNReal.ofReal (Real.exp (-(lam) * dAk))).toReal
      = (1 - β)⁻¹.toReal * Real.exp (-(lam) * dAk) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [← h1]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by
    intro heq; rw [tsub_eq_zero_iff_le] at heq; exact absurd heq (not_le.mpr hβ1)))
    ENNReal.ofReal_ne_top) hb

omit [IsProbabilityMeasure μ] in
/-- **The bilateral Föllmer/M2c bridge**: `alphaMixCoef` between an *arbitrary set* `A`
(no finiteness needed) and a *finite* set `B`, bounded by a constant that is size-independent
in `A` and linear in `|B|`, decaying exponentially in `dist(A,B)`. This generalizes
`expDecay_subset_of_dobrushinContraction_follmer` (arbitrary `A` vs. a single site) to
arbitrary `A` vs. finite `B`, by summing the one-sided bound over `k ∈ B`. -/
theorem expDecay_finset_of_dobrushinContraction_follmer
    (X : Plane → Ω → ℝ) (h : DobrushinContraction Plane)
    (dtri : ∀ a b c, h.d a c ≤ h.d a b + h.d b c) (dself : ∀ a, h.d a a = 0)
    (A : Set Plane) (B : Finset Plane) (dAB : ℝ) (hdAB : ∀ i ∈ A, ∀ k ∈ B, dAB ≤ h.d i k)
    (hraw : @alphaMixCoef Ω _ μ (fieldSigma X A) (fieldSigma X (↑B : Set Plane))
      ≤ ∑ k ∈ B, (∑' i : A, Dsum (fun a b => ENNReal.ofReal (h.γ a b)) (i : Plane) k).toReal) :
    @alphaMixCoef Ω _ μ (fieldSigma X A) (fieldSigma X (↑B : Set Plane))
      ≤ (B.card : ℝ) * (1 - h.beta)⁻¹ * Real.exp (-(h.lam) * dAB) := by
  have hle : ∀ b, (∑' a, ENNReal.ofReal (h.γ a b)
      * ENNReal.ofReal (Real.exp (h.lam * h.d a b))) ≤ ENNReal.ofReal h.beta :=
    ennreal_weighted_dobrushin_of_real h.γ h.γ_nonneg h.d h.lam (h.summable_weighted)
      h.weighted_dobrushin
  have hβnonneg : ∀ k, 0 ≤ h.beta := fun k => le_trans
    (tsum_nonneg (fun a => mul_nonneg (h.γ_nonneg a k) (Real.exp_pos _).le))
    (h.weighted_dobrushin k)
  have hβENN : ENNReal.ofReal h.beta < 1 := ENNReal.ofReal_lt_one.mpr h.beta_lt_one
  have hstep : ∀ k ∈ B, (∑' i : A, Dsum (fun a b => ENNReal.ofReal (h.γ a b)) (i : Plane) k).toReal
      ≤ (1 - h.beta)⁻¹ * Real.exp (-(h.lam) * dAB) := by
    intro k hk
    have hd : ∀ i ∈ A, dAB ≤ h.d i k := fun i hi => hdAB i hi k hk
    have hb := Dsum_subset_toReal_le (fun a b => ENNReal.ofReal (h.γ a b)) h.d h.lam
      h.lam_pos.le dtri dself hβENN hle A k dAB hd
    have hbetaEq : (1 - ENNReal.ofReal h.beta)⁻¹.toReal = (1 - h.beta)⁻¹ := by
      have hβlt1 := h.beta_lt_one
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (hβnonneg k),
        ← ENNReal.ofReal_inv_of_pos (by linarith : (0:ℝ) < 1 - h.beta),
        ENNReal.toReal_ofReal (by positivity)]
    rwa [hbetaEq] at hb
  calc @alphaMixCoef Ω _ μ (fieldSigma X A) (fieldSigma X (↑B : Set Plane))
      ≤ ∑ k ∈ B, (∑' i : A, Dsum (fun a b => ENNReal.ofReal (h.γ a b)) (i : Plane) k).toReal := hraw
    _ ≤ ∑ _k ∈ B, (1 - h.beta)⁻¹ * Real.exp (-(h.lam) * dAB) := Finset.sum_le_sum hstep
    _ = (B.card : ℝ) * (1 - h.beta)⁻¹ * Real.exp (-(h.lam) * dAB) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ## The bilateral bridge for arbitrary (possibly infinite) `B : Set Plane`

`expDecay_finset_of_dobrushinContraction_follmer` above is genuinely restricted to `Finset B`:
its conclusion is *linear in `|B|`*, which is vacuous (and undefined, since `Set.ncard`/`.card`
has no meaning for a literal infinite set here) the moment `B` is allowed to be infinite. The
file's own scope note already anticipated the fix: replacing the *uniform* worst-case distance
`dAB` (shared by every `k ∈ B`) with a *per-site* distance function `dA : Plane → ℝ`, so that the
`k`-indexed sum becomes `Σ'_{k:B} exp(-λ·dA k)` instead of `|B| · exp(-λ·dAB)` — a quantity that
can converge even for infinite `B`, *if* the caller supplies a finite bound on it (the genuinely
new ingredient the Föllmer/Dobrushin Neumann-series mechanism cannot supply by itself; per-site
distance geometry / shell-counting is a caller-side responsibility, exactly as the scope note
above says). -/

omit [IsProbabilityMeasure μ] in
/-- **The bilateral Föllmer/M2c bridge, for arbitrary `B : Set Plane`.** Generalizes
`expDecay_finset_of_dobrushinContraction_follmer` from `Finset` to `Set`: given a per-site
distance function `dA` (a valid lower bound on `d(i,k)` for `i ∈ A`, at each `k ∈ B`) and an
externally-supplied finite bound `S` on the distance-weighted tail `Σ'_{k:B} exp(-λ·dA k)`, the
mixing coefficient decays by `(1-β)⁻¹ · S` — no dependence on `|B|` at all (`S` already absorbs
whatever growth `B` has, however that bound was obtained). -/
theorem expDecay_set_of_dobrushinContraction_follmer
    (X : Plane → Ω → ℝ) (h : DobrushinContraction Plane)
    (dtri : ∀ a b c, h.d a c ≤ h.d a b + h.d b c) (dself : ∀ a, h.d a a = 0)
    (A B : Set Plane) (dA : Plane → ℝ) (hdA : ∀ k ∈ B, ∀ i ∈ A, dA k ≤ h.d i k)
    (S : ℝ) (hS_nonneg : 0 ≤ S)
    (hStail : (∑' k : B, ENNReal.ofReal (Real.exp (-(h.lam) * dA k))) ≤ ENNReal.ofReal S)
    (hraw : @alphaMixCoef Ω _ μ (fieldSigma X A) (fieldSigma X B)
      ≤ (∑' k : B, ∑' i : A, Dsum (fun a b => ENNReal.ofReal (h.γ a b)) (i : Plane) k).toReal) :
    @alphaMixCoef Ω _ μ (fieldSigma X A) (fieldSigma X B)
      ≤ (1 - h.beta)⁻¹ * S := by
  have hle : ∀ b, (∑' a, ENNReal.ofReal (h.γ a b)
      * ENNReal.ofReal (Real.exp (h.lam * h.d a b))) ≤ ENNReal.ofReal h.beta :=
    ennreal_weighted_dobrushin_of_real h.γ h.γ_nonneg h.d h.lam (h.summable_weighted)
      h.weighted_dobrushin
  have hβnonneg : 0 ≤ h.beta := le_trans
    (tsum_nonneg (fun a => mul_nonneg (h.γ_nonneg a (Classical.arbitrary Plane))
      (Real.exp_pos _).le)) (h.weighted_dobrushin (Classical.arbitrary Plane))
  have hβENN : ENNReal.ofReal h.beta < 1 := ENNReal.ofReal_lt_one.mpr h.beta_lt_one
  have hcol_le : ∀ k ∈ B, (∑' i : A, Dsum (fun a b => ENNReal.ofReal (h.γ a b)) (i : Plane) k)
      ≤ (1 - ENNReal.ofReal h.beta)⁻¹ * ENNReal.ofReal (Real.exp (-(h.lam) * dA k)) := fun k hk =>
    Dsum_subset_le (fun a b => ENNReal.ofReal (h.γ a b)) h.d h.lam h.lam_pos.le
      dtri dself hβENN hle A k (dA k) (hdA k hk)
  have hY_le : (∑' k : B, ∑' i : A, Dsum (fun a b => ENNReal.ofReal (h.γ a b)) (i : Plane) k)
      ≤ (1 - ENNReal.ofReal h.beta)⁻¹ * ENNReal.ofReal S := by
    calc ∑' k : B, ∑' i : A, Dsum (fun a b => ENNReal.ofReal (h.γ a b)) (i : Plane) k
        ≤ ∑' k : B, (1 - ENNReal.ofReal h.beta)⁻¹
            * ENNReal.ofReal (Real.exp (-(h.lam) * dA k)) := by
          apply ENNReal.tsum_le_tsum
          intro k
          exact hcol_le k k.2
      _ = (1 - ENNReal.ofReal h.beta)⁻¹
            * ∑' k : B, ENNReal.ofReal (Real.exp (-(h.lam) * dA k)) := by
          rw [ENNReal.tsum_mul_left]
      _ ≤ (1 - ENNReal.ofReal h.beta)⁻¹ * ENNReal.ofReal S := mul_le_mul_right hStail _
  have hY_ne_top : (∑' k : B, ∑' i : A, Dsum (fun a b => ENNReal.ofReal (h.γ a b)) (i : Plane) k)
      ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by
      intro heq; rw [tsub_eq_zero_iff_le] at heq; exact absurd heq (not_le.mpr hβENN)))
      ENNReal.ofReal_ne_top) hY_le
  have htoReal : (∑' k : B, ∑' i : A,
      Dsum (fun a b => ENNReal.ofReal (h.γ a b)) (i : Plane) k).toReal
      ≤ ((1 - ENNReal.ofReal h.beta)⁻¹ * ENNReal.ofReal S).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by
      intro heq; rw [tsub_eq_zero_iff_le] at heq; exact absurd heq (not_le.mpr hβENN)))
      ENNReal.ofReal_ne_top) hY_le
  have hβlt1 := h.beta_lt_one
  have hfinal : ((1 - ENNReal.ofReal h.beta)⁻¹ * ENNReal.ofReal S).toReal
      = (1 - h.beta)⁻¹ * S := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hS_nonneg]
    congr 1
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hβnonneg,
      ← ENNReal.ofReal_inv_of_pos (by linarith : (0:ℝ) < 1 - h.beta),
      ENNReal.toReal_ofReal (inv_nonneg.mpr (by linarith : (0:ℝ) ≤ 1 - h.beta))]
  rw [hfinal] at htoReal
  exact hraw.trans htoReal

end SteinGate
