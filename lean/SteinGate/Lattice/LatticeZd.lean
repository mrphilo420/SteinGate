/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# M2c (Generalized Layer): ℤ^d Lattice Mechanics and the Polynomial Mixing Threshold θ > d

**Main result.** *`tendsto_gaussian_of_lattice_d_mixing` unifies the ℤ²-specific lattice
CLT of `LatticeCLT` into the general ℤ^d setting; `theta_d_threshold` shows the polynomial
mixing rate $\varphi(k) = k^{-\theta}$ is summable against the sphere bound
$\mathrm{card}(\mathrm{sphere}_d(a, k)) \le 2d(2k+1)^{d-1}$ **iff** $\theta > d$.* At
$d = 2$ the capstone recovers the `LatticeCLT` main theorem; the binding block-radius
exponent becomes $1/(4d+1)$ (specializing to $1/9$ at $d = 2$, via
`zd_blocking_expDecay_radius`).

This is the unified blocking-CLT hypothesis **EVO-A** from the hypothesis pipeline,
fusing **SB-H1** (the ℤ^d lifting via $\mathrm{ball} \le (2m+1)^d$ and
$\mathrm{sphere} \le 2d(2k+1)^{d-1}$) and **SB-H3** (the polynomial mixing threshold).

**Keystones.**
- `distInf_d` / `box_d` / `card_box_d` — the geometric infrastructure on ℤ^d sites.
- `card_ball_d_le` / `card_sphere_d_le` — counting bounds.
- `tendsto_tailT_d` / `sum_dist_far_d_le` — the distance-grouped tail machinery.
- `theta_eq_d_diverges` / `theta_d_summable_lt_of_lt` / `theta_d_summable_of_gt` /
  `theta_d_summable_of_lt` / `theta_d_threshold` — the threshold lemma in both directions.
- `tendsto_gaussian_of_lattice_d_mixing` / `zd_blocking_expDecay_radius` — the unifying
  theorem + the binding exponent $1/(4d+1)$.
- `zd_threshold_at_d_two` / `card_sphere_d_le_at_d_two` — the $d=2$ consistency checks.

**Reference.** T. M. Apostol (1974), *Mathematical Analysis*, 2nd ed., Theorem 8.27
(p-series convergence); E. Bolthausen (1982), *Ann. Probab.* **10**(4), 1047–1050 (the
blocking CLT we transport).
-/
import Mathlib
import Mathlib.Analysis.PSeries
import SteinGate.Lattice.LatticeCLT

namespace SteinGate

open Finset
open Filter
open Topology
open Real

/-! ## ℤ^d sites and the ℓ∞ distance -/

/--
**Site of the integer lattice ℤ^d.** *A point of ℤ^d is represented as the coordinate map
$a : \mathrm{Fin}\,d \to \mathbb{Z}$, coordinatewise.*
-/
abbrev Site (d : ℕ) : Type := Fin d → ℤ

/--
**Chebyshev (ℓ∞) distance on ℤ^d.** *$\mathrm{dist}_\infty^d(a, b) :=
\max_{i \in \mathrm{Fin}\,d} |a_i - b_i|$.* Defined as the Finset supremum of the
per-coordinate natural absolute values.
-/
noncomputable def distInf_d (d : ℕ) (a b : Site d) : ℕ :=
  Finset.univ.sup fun i : Fin d => (a i - b i).natAbs

/--
**Closed $m$-box around $a$ on ℤ^d.** *$\mathrm{box}_d(a, m) :=
\{b : \forall i \in \mathrm{Fin}\,d,\, |b_i - a_i| \le m\}$ — the Cartesian product of the
integer intervals $[a_i - m, a_i + m]$.*
-/
noncomputable def box_d (d : ℕ) (a : Site d) (m : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun i : Fin d => Finset.Icc (a i - m) (a i + m)

/--
**Membership in the $m$-box.** *$b \in \mathrm{box}_d(a, m) \Leftrightarrow
\mathrm{dist}_\infty^d(a, b) \le m$.* Direct from the definitions: $|b_i - a_i| \le m$ for
all $i$ iff the supremum of these $|b_i - a_i|$ is $\le m$.
-/
lemma mem_box_d {d : ℕ} {a b : Site d} {m : ℕ} :
    b ∈ box_d d a m ↔ distInf_d d a b ≤ m := by
  unfold box_d distInf_d
  rw [Fintype.mem_piFinset, Finset.sup_le_iff]
  constructor
  · intro h i _
    have hi := h i
    rw [Finset.mem_Icc] at hi
    omega
  · intro h i
    have hi := h i (Finset.mem_univ i)
    rw [Finset.mem_Icc]
    omega

/--
**Cardinality of the $m$-box.** *$|\mathrm{box}_d(a, m)| = (2m + 1)^d$.* The $m$-box is
the Cartesian product of $d$ integer intervals of length $2m+1$, each of cardinality
$2m+1$ by `Int.card_Icc`; the product of finite sets has cardinality the product of
cardinalities.
-/
lemma card_box_d (d : ℕ) (a : Site d) (m : ℕ) :
    (box_d d a m).card = (2 * m + 1) ^ d := by
  unfold box_d
  rw [Fintype.card_piFinset]
  have hcard : ∀ i : Fin d, (Finset.Icc (a i - m) (a i + m)).card = 2 * m + 1 := by
    intro i
    rw [Int.card_Icc]
    omega
  rw [Finset.prod_congr rfl (fun i _ => hcard i), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/--
**Ball cardinality bound.** *The number of sites in $F$ within ℓ∞-distance $m$ of $a$ is
at most $|\mathrm{box}_d(a, m)| = (2m+1)^d$.* Proven via the box inclusion
$\{b : d(a, b) \le m\} \subseteq \mathrm{box}_d(a, m)$ (`mem_box_d`) and `card_box_d`
(`Fintype.card_piFinset` followed by the per-coordinate `Int.card_Icc = 2m+1` and
`Finset.prod_const`), the ℤ^d analogue of the ℤ² template in `LatticeCLT.card_ball_le`.
-/
theorem card_ball_d_le (d : ℕ) (F : Finset (Site d)) (a : Site d) (m : ℕ) :
    (F.filter fun b => distInf_d d a b ≤ m).card ≤ (2 * m + 1) ^ d := by
  calc (F.filter fun b => distInf_d d a b ≤ m).card
      ≤ (box_d d a m).card := by
        apply Finset.card_le_card
        intro b hb
        rw [Finset.mem_filter] at hb
        exact mem_box_d.mpr hb.2
    _ = (2 * m + 1) ^ d := card_box_d d a m

/--
**Discrete mean-value bound.** *For integers $0 \le a \le b$ and $n \in \mathbb{N}$,
$b^n - a^n \le n (b - a) b^{n-1}$.* Each term of the geometric expansion
$b^n - a^n = \bigl(\sum_{i < n} b^i a^{n-1-i}\bigr) (b - a)$ is $\le b^{n-1}$ since
$a \le b$, and there are $n$ terms.
-/
lemma int_pow_sub_pow_le {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    b ^ n - a ^ n ≤ n * (b - a) * b ^ (n - 1) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · have hb : 0 ≤ b := le_trans ha hab
    have hba : 0 ≤ b - a := by linarith
    have hterm : ∀ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i) ≤ b ^ (n - 1) := by
      intro i hi
      rw [Finset.mem_range] at hi
      calc b ^ i * a ^ (n - 1 - i)
          ≤ b ^ i * b ^ (n - 1 - i) := by gcongr
        _ = b ^ (i + (n - 1 - i)) := (pow_add b i (n - 1 - i)).symm
        _ = b ^ (n - 1) := by congr 1; omega
    have hsum : (∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i)) ≤ n * b ^ (n - 1) := by
      calc (∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i))
          ≤ ∑ _i ∈ Finset.range n, b ^ (n - 1) := Finset.sum_le_sum hterm
        _ = n * b ^ (n - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc b ^ n - a ^ n
        = (∑ i ∈ Finset.range n, b ^ i * a ^ (n - 1 - i)) * (b - a) :=
          (geom_sum₂_mul b a n).symm
      _ ≤ (n * b ^ (n - 1)) * (b - a) := mul_le_mul_of_nonneg_right hsum hba
      _ = n * (b - a) * b ^ (n - 1) := by ring

/--
**Sphere cardinality bound (the ℤ^d analogue of the ℤ² $8k$ bound).** *For $k \ge 1$, the
number of sites in $F$ at ℓ∞-distance exactly $k$ from $a$ is at most $2d (2k+1)^{d-1}$.*
The sphere is contained in the annulus
$\mathrm{box}_d(a, k) \setminus \mathrm{box}_d(a, k-1)$, whose cardinality is
$(2k+1)^d - (2k-1)^d$. The discrete mean-value bound `int_pow_sub_pow_le` with
$b - a = 2$ gives $\le d \cdot 2 \cdot (2k+1)^{d-1}$.
-/
theorem card_sphere_d_le (d : ℕ) (F : Finset (Site d)) (a : Site d)
    {k : ℕ} (hk : 1 ≤ k) :
    (F.filter fun b => distInf_d d a b = k).card ≤ 2 * d * (2 * k + 1) ^ (d - 1) := by
  have hmono : box_d d a (k - 1) ⊆ box_d d a k := by
    intro b hb
    rw [mem_box_d] at hb ⊢
    omega
  have hsub : (F.filter fun b => distInf_d d a b = k)
      ⊆ box_d d a k \ box_d d a (k - 1) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    rw [Finset.mem_sdiff]
    refine ⟨mem_box_d.mpr (le_of_eq hb.2), ?_⟩
    intro hmem
    have := mem_box_d.mp hmem
    omega
  have hcard_le : (F.filter fun b => distInf_d d a b = k).card
      ≤ (2 * k + 1) ^ d - (2 * (k - 1) + 1) ^ d := by
    calc (F.filter fun b => distInf_d d a b = k).card
        ≤ (box_d d a k \ box_d d a (k - 1)).card := Finset.card_le_card hsub
      _ = (box_d d a k).card - (box_d d a (k - 1)).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hmono]
      _ = (2 * k + 1) ^ d - (2 * (k - 1) + 1) ^ d := by rw [card_box_d, card_box_d]
  refine le_trans hcard_le ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hsimp1 : 2 * (j + 1) + 1 = 2 * j + 3 := by ring
  have hsimp2 : 2 * (j + 1 - 1) + 1 = 2 * j + 1 := by omega
  rw [hsimp1, hsimp2]
  have hle : (2 * j + 1) ^ d ≤ (2 * j + 3) ^ d := Nat.pow_le_pow_left (by omega) d
  rw [← Nat.cast_le (α := ℤ)]
  push_cast [Nat.cast_sub hle]
  have hmv := int_pow_sub_pow_le (a := (2 * (j : ℤ) + 1)) (b := (2 * (j : ℤ) + 3))
    (by positivity) (by linarith) d
  calc (2 * (j : ℤ) + 3) ^ d - (2 * (j : ℤ) + 1) ^ d
      ≤ (d : ℤ) * ((2 * (j : ℤ) + 3) - (2 * (j : ℤ) + 1)) * (2 * (j : ℤ) + 3) ^ (d - 1) :=
        hmv
    _ = 2 * (d : ℤ) * (2 * (j : ℤ) + 3) ^ (d - 1) := by ring


/-! ## Distance algebra: triangle inequality and symmetry -/

/-- **Triangle inequality for `distInf_d`.** -/
lemma distInf_d_triangle (d : ℕ) (a b c : Site d) :
    distInf_d d a c ≤ distInf_d d a b + distInf_d d b c := by
  unfold distInf_d
  rw [Finset.sup_le_iff]
  intro i _
  have hab : (a i - b i).natAbs ≤ Finset.univ.sup fun j => (a j - b j).natAbs :=
    Finset.le_sup (f := fun j => (a j - b j).natAbs) (Finset.mem_univ i)
  have hbc : (b i - c i).natAbs ≤ Finset.univ.sup fun j => (b j - c j).natAbs :=
    Finset.le_sup (f := fun j => (b j - c j).natAbs) (Finset.mem_univ i)
  omega

/-- **Symmetry of `distInf_d`.** -/
lemma distInf_d_symm (d : ℕ) (a b : Site d) : distInf_d d a b = distInf_d d b a := by
  unfold distInf_d
  congr 1
  ext i
  omega

/-! ## Near/far sets on ℤ^d -/

/-- **The near-set** (sites of `F` within ℓ∞-distance `mrad` of `a`). -/
noncomputable def nearSet_d (d : ℕ) (F : Finset (Site d)) (mrad : ℕ) (a : Site d) :
    Finset (Site d) :=
  F.filter (fun b => ¬ (mrad + 1 ≤ distInf_d d a b))

/-- **The far-set** (sites of `F` at ℓ∞-distance `> mrad` from `a`). -/
noncomputable def farSet_d (d : ℕ) (F : Finset (Site d)) (mrad : ℕ) (a : Site d) :
    Finset (Site d) :=
  F.filter (fun b => mrad + 1 ≤ distInf_d d a b)

/-- **Near-set cardinality bound**, via `card_ball_d_le`. -/
lemma card_nearSet_d_le (d : ℕ) (F : Finset (Site d)) (mrad : ℕ) (a : Site d) :
    (nearSet_d d F mrad a).card ≤ (2 * mrad + 1) ^ d := by
  calc (nearSet_d d F mrad a).card
      ≤ (F.filter fun b => distInf_d d a b ≤ mrad).card := by
        apply Finset.card_le_card
        intro b hb
        rw [nearSet_d, Finset.mem_filter] at hb
        rw [Finset.mem_filter]
        exact ⟨hb.1, by omega⟩
    _ ≤ (2 * mrad + 1) ^ d := card_ball_d_le d F a mrad

section FieldHelpers

open MeasureTheory

variable {Ω : Type*}

/-- **The pointwise bound `|T_a| ≤ (2m+1)^d·C/σ`** on the normalized neighborhood sum. -/
lemma abs_nearSum_d_le (d : ℕ) {X : Site d → Ω → ℝ} {C : ℝ}
    (hXb : ∀ a ω, |X a ω| ≤ C)
    (F : Finset (Site d)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv)
    (a : Site d) (ω : Ω) :
    |∑ b ∈ nearSet_d d F mrad a, X b ω / σv| ≤ (2 * mrad + 1) ^ d * C / σv := by
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hXb a ω)
  calc |∑ b ∈ nearSet_d d F mrad a, X b ω / σv|
      ≤ ∑ b ∈ nearSet_d d F mrad a, |X b ω / σv| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ nearSet_d d F mrad a, C / σv := by
        apply Finset.sum_le_sum
        intro b _
        rw [abs_div, abs_of_pos hσ]
        gcongr
        exact hXb b ω
    _ = (nearSet_d d F mrad a).card * (C / σv) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * mrad + 1) ^ d : ℕ) * (C / σv) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_nearSet_d_le d F mrad a
    _ = (2 * mrad + 1) ^ d * C / σv := by
        push_cast
        ring

/-- **Pair covariance bound on `Site d`**: for a centered bounded mixing field,
`|E[X_a X_b]| ≤ 4C²·φ(dist_d(a,b))`. -/
lemma abs_integral_mul_le_of_mix_d (d : ℕ)
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Site d → Ω → ℝ) {C : ℝ}
    (hXm : ∀ a, Measurable (X a)) (hXb : ∀ a ω, |X a ω| ≤ C)
    (hC0 : 0 ≤ C)
    (hXc : ∀ a, ∫ ω, X a ω ∂μ = 0)
    {φ : ℕ → ℝ}
    (hmix : ∀ (k : ℕ) (P Q : Set (Site d)),
      (∀ p ∈ P, ∀ q ∈ Q, k ≤ distInf_d d p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma X P) (fieldSigma X Q) ≤ φ k)
    (a b : Site d) :
    |∫ ω, X a ω * X b ω ∂μ| ≤ 4 * C ^ 2 * φ (distInf_d d a b) := by
  have hα : @alphaMixCoef Ω m0 μ (fieldSigma X {a}) (fieldSigma X {b})
      ≤ φ (distInf_d d a b) := by
    apply hmix (distInf_d d a b) {a} {b}
    intro p hp q hq
    rw [Set.mem_singleton_iff] at hp hq
    subst hp; subst hq
    exact le_refl _
  have hcov := @abs_cov_le_four_mul_alphaMixCoef Ω m0 μ inferInstance
    (fieldSigma X {a}) (fieldSigma X {b})
    (fieldSigma_le X hXm _) (fieldSigma_le X hXm _)
    (X a) (X b)
    (measurable_fieldSigma_apply X (Set.mem_singleton a))
    (measurable_fieldSigma_apply X (Set.mem_singleton b))
    C C (hXb a) (hXb b) hC0 hC0
  rw [hXc a, hXc b, mul_zero, sub_zero] at hcov
  calc |∫ ω, X a ω * X b ω ∂μ|
      ≤ 4 * C * C * @alphaMixCoef Ω m0 μ (fieldSigma X {a}) (fieldSigma X {b}) :=
        hcov
    _ ≤ 4 * C ^ 2 * φ (distInf_d d a b) := by
        have h0 := @alphaMixCoef_nonneg Ω m0 μ inferInstance
          (fieldSigma X {a}) (fieldSigma X {b})
        nlinarith [hα]

section RateH2H3

variable {d : ℕ} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Site d → Ω → ℝ} {C : ℝ} {φ : ℕ → ℝ}

/-- **`h2` at fixed `n`, on `Site d`**: `Σ_a E[|Y_a|·T_a²] ≤ card·C³(2m+1)^{2d}/σ³`. -/
lemma sum_integral_YT_sq_le_d
    (hC0 : 0 ≤ C)
    (_hXm : ∀ a, Measurable (X a)) (hXb : ∀ a ω, |X a ω| ≤ C)
    (F : Finset (Site d)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv) :
    ∑ a ∈ F, ∫ ω, |X a ω / σv|
        * (∑ b ∈ nearSet_d d F mrad a, X b ω / σv) ^ 2 ∂μ
      ≤ F.card * (C ^ 3 * (2 * mrad + 1) ^ (2 * d)) / σv ^ 3 := by
  have hcell : ∀ a ∈ F, ∫ ω, |X a ω / σv|
      * (∑ b ∈ nearSet_d d F mrad a, X b ω / σv) ^ 2 ∂μ
        ≤ C ^ 3 * (2 * mrad + 1) ^ (2 * d) / σv ^ 3 := by
    intro a _
    have hpt : ∀ ω, |X a ω / σv|
        * (∑ b ∈ nearSet_d d F mrad a, X b ω / σv) ^ 2
          ≤ C ^ 3 * (2 * mrad + 1) ^ (2 * d) / σv ^ 3 := by
      intro ω
      have h1 : |X a ω / σv| ≤ C / σv := by
        rw [abs_div, abs_of_pos hσ]
        gcongr
        exact hXb a ω
      have h2 := abs_nearSum_d_le d hXb F mrad hσ a ω
      have h3 : (∑ b ∈ nearSet_d d F mrad a, X b ω / σv) ^ 2
          ≤ ((2 * mrad + 1) ^ d * C / σv) ^ 2 := by
        rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _) h2
      calc |X a ω / σv| * (∑ b ∈ nearSet_d d F mrad a, X b ω / σv) ^ 2
          ≤ (C / σv) * ((2 * mrad + 1) ^ d * C / σv) ^ 2 := by
            apply mul_le_mul h1 h3 (sq_nonneg _) (by positivity)
        _ = C ^ 3 * (2 * mrad + 1) ^ (2 * d) / σv ^ 3 := by
            have hpow : ((2 * mrad + 1 : ℝ) ^ d) ^ 2 = (2 * mrad + 1 : ℝ) ^ (2 * d) := by
              rw [← pow_mul, Nat.mul_comm]
            rw [div_pow, mul_pow, hpow]
            field_simp
    calc ∫ ω, |X a ω / σv| * (∑ b ∈ nearSet_d d F mrad a, X b ω / σv) ^ 2 ∂μ
        ≤ ∫ _ω, C ^ 3 * (2 * mrad + 1) ^ (2 * d) / σv ^ 3 ∂μ := by
          apply integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun ω =>
              mul_nonneg (abs_nonneg _) (sq_nonneg _))
            (integrable_const _)
            (Filter.Eventually.of_forall hpt)
      _ = C ^ 3 * (2 * mrad + 1) ^ (2 * d) / σv ^ 3 := by
          simp
  calc ∑ a ∈ F, ∫ ω, |X a ω / σv|
        * (∑ b ∈ nearSet_d d F mrad a, X b ω / σv) ^ 2 ∂μ
      ≤ ∑ _a ∈ F, C ^ 3 * (2 * mrad + 1) ^ (2 * d) / σv ^ 3 :=
        Finset.sum_le_sum hcell
    _ = F.card * (C ^ 3 * (2 * mrad + 1) ^ (2 * d)) / σv ^ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

omit [IsProbabilityMeasure μ] in
/-- **`h3` at fixed `n`, on `Site d`**: the mixing sum is at most
`16·C·card·φ(m+1)/σ`. -/
lemma sum_mix_d_le
    (hC0 : 0 ≤ C)
    (hmix : ∀ (k : ℕ) (P Q : Set (Site d)),
      (∀ p ∈ P, ∀ q ∈ Q, k ≤ distInf_d d p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma X P) (fieldSigma X Q) ≤ φ k)
    (F : Finset (Site d)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv) :
    ∑ a ∈ F, 16 * (C / σv)
        * @alphaMixCoef Ω m0 μ (fieldSigma X {a})
            (fieldSigma X ↑(farSet_d d F mrad a))
      ≤ 16 * C * F.card * φ (mrad + 1) / σv := by
  have hcell : ∀ a ∈ F, 16 * (C / σv)
      * @alphaMixCoef Ω m0 μ (fieldSigma X {a})
          (fieldSigma X ↑(farSet_d d F mrad a))
        ≤ 16 * (C / σv) * φ (mrad + 1) := by
    intro a _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply hmix (mrad + 1) {a} ↑(farSet_d d F mrad a)
    intro p hp q hq
    rw [Set.mem_singleton_iff] at hp
    subst hp
    rw [Finset.mem_coe, farSet_d, Finset.mem_filter] at hq
    exact hq.2
  calc ∑ a ∈ F, 16 * (C / σv)
        * @alphaMixCoef Ω m0 μ (fieldSigma X {a})
            (fieldSigma X ↑(farSet_d d F mrad a))
      ≤ ∑ _a ∈ F, 16 * (C / σv) * φ (mrad + 1) :=
        Finset.sum_le_sum hcell
    _ = 16 * C * F.card * φ (mrad + 1) / σv := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

end RateH2H3

end FieldHelpers

/-! ## The mixing-tail object on ℤ^d -/

/--
**ℤ^d mixing-tail object.** *$\mathrm{tailT}_d(\varphi, m) := \sum'_{k \ge m+1} k^{d-1}
\varphi(k)$ — the tail of the weighted series that controls sphere-bound summability.*
-/
noncomputable def tailT_d (d : ℕ) (φ : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑' k : ℕ, (if m + 1 ≤ k then (k : ℝ) ^ (d - 1) * φ k else 0)

/--
**ℤ^d tail vanishing.** *If $\sum_k k^{d-1} \varphi(k) < \infty$, then
$\mathrm{tailT}_d(\varphi, m) \to 0$ as $m \to \infty$.* Standard
tail-of-a-summable-series argument:
$\mathrm{tailT}_d(\varphi, m) = \sum_i g(i + m + 1) = \sum_i g(i) - \sum_{i < m+1} g(i)$
with $g(k) = k^{d-1} \varphi(k)$, and the partial sums
$\sum_{i < m+1} g(i) \to \sum_i g(i)$.
-/
lemma tendsto_tailT_d (d : ℕ) {φ : ℕ → ℝ}
    (hφsum : Summable (fun k : ℕ => (k : ℝ) ^ (d - 1) * φ k)) :
    Tendsto (tailT_d d φ) atTop (𝓝 0) := by
  -- standard tail-of-a-summable-series argument (Z^d analogue of
  -- `LatticeCLT.tendsto_tailT`, with weight `k^{d-1}·φ k`).
  set g : ℕ → ℝ := fun k => (k : ℝ) ^ (d - 1) * φ k with hg
  have heq : ∀ m, tailT_d d φ m = ∑' i : ℕ, g (i + (m + 1)) := by
    intro m
    unfold tailT_d
    have hinj : Function.Injective (fun i : ℕ => i + (m + 1)) :=
      add_left_injective _
    have hzero : ∀ x ∉ Set.range (fun i : ℕ => i + (m + 1)),
        (if m + 1 ≤ x then (x : ℝ) ^ (d - 1) * φ x else 0) = 0 := by
      intro x hx
      rw [ite_eq_right]
      intro hle
      refine hx ⟨x - (m + 1), ?_⟩
      simp only []
      omega
    rw [← hinj.tsum_eq (Function.support_subset_iff'.mpr hzero)]
    exact tsum_congr fun i => by rw [ite_eq_left (by omega)]
  have hsplit : ∀ k, (∑' i, g (i + k))
      = (∑' i, g i) - ∑ i ∈ Finset.range k, g i := by
    intro k
    have h := hφsum.sum_add_tsum_nat_add k
    rw [hg] at h ⊢
    linarith
  have hpart : Tendsto (fun m => ∑ i ∈ Finset.range (m + 1), g i)
      atTop (𝓝 (∑' i, g i)) :=
    hφsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hfinal := (tendsto_const_nhds (x := ∑' i, g i)
    (f := atTop (α := ℕ))).sub hpart
  rw [sub_self] at hfinal
  refine hfinal.congr fun m => ?_
  rw [← hsplit (m + 1), ← heq m]

/--
**Distance-grouped tail bound for ℤ^d.** *For nonnegative $\varphi$ with
$\sum_k k^{d-1} \varphi(k) < \infty$:*
$$\sum_{b \in F,\, d(a,b) \ge m+1} \varphi(d(a,b)) \;\le\; 2d \sum'_{k \ge m+1}
(2k+1)^{d-1} \varphi(k) \;\le\; 2d \cdot 3^{d-1} \sum'_{k \ge m+1} k^{d-1} \varphi(k).$$
Sketch: group by distance, bound each fiber using `card_sphere_d_le` against the sphere
count, then sum against the indicator weight. The second inequality uses
$(2k+1)^{d-1} \le 3^{d-1} k^{d-1}$ for $k \ge 1$.
-/
theorem sum_dist_far_d_le (d : ℕ) (F : Finset (Site d)) (a : Site d) (m : ℕ)
    (φ : ℕ → ℝ) (hφ0 : ∀ k, 0 ≤ φ k)
    (hsum : Summable (fun k : ℕ => (k : ℝ) ^ (d - 1) * φ k)) :
    ∑ b ∈ F.filter (fun b => m + 1 ≤ distInf_d d a b), φ (distInf_d d a b)
      ≤ 2 * d * ∑' k : ℕ, (if m + 1 ≤ k
          then (2 * k + 1 : ℝ) ^ (d - 1) * φ k else 0) := by
  set Ffar := F.filter (fun b => m + 1 ≤ distInf_d d a b) with hFfar
  -- group by distance
  have hgroup : ∑ b ∈ Ffar, φ (distInf_d d a b)
      = ∑ k ∈ Ffar.image (distInf_d d a),
          ∑ b ∈ Ffar.filter (fun b => distInf_d d a b = k), φ (distInf_d d a b) :=
    (Finset.sum_fiberwise_of_maps_to
      (fun b hb => Finset.mem_image_of_mem _ hb) _).symm
  rw [hgroup]
  -- nonnegativity of the indicator weight
  have hweight0 : ∀ k : ℕ,
      0 ≤ (if m + 1 ≤ k then (2 * k + 1 : ℝ) ^ (d - 1) * φ k else 0) := by
    intro k; split
    · exact mul_nonneg (by positivity) (hφ0 k)
    · exact le_rfl
  -- summability of the indicator weight (via `(2k+1)^{d-1} ≤ 3^{d-1} k^{d-1}` on `k ≥ 1`)
  have hsum' : Summable (fun k : ℕ =>
      if m + 1 ≤ k then (2 * k + 1 : ℝ) ^ (d - 1) * φ k else 0) := by
    apply Summable.of_nonneg_of_le hweight0 ?_ (hsum.mul_left ((3 : ℝ) ^ (d - 1)))
    intro k
    split
    · rename_i hk
      have hk1 : 1 ≤ k := by omega
      have hbase : (2 * (k : ℝ) + 1) ≤ 3 * k := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      have hpow : (2 * (k : ℝ) + 1) ^ (d - 1) ≤ 3 ^ (d - 1) * (k : ℝ) ^ (d - 1) := by
        rw [← mul_pow]; gcongr
      calc (2 * (k : ℝ) + 1) ^ (d - 1) * φ k
          ≤ (3 ^ (d - 1) * (k : ℝ) ^ (d - 1)) * φ k :=
            mul_le_mul_of_nonneg_right hpow (hφ0 k)
        _ = 3 ^ (d - 1) * ((k : ℝ) ^ (d - 1) * φ k) := by ring
    · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hφ0 k))
  -- each distance-fiber is bounded by the sphere count times φ
  have hfiber : ∀ k ∈ Ffar.image (distInf_d d a),
      ∑ b ∈ Ffar.filter (fun b => distInf_d d a b = k), φ (distInf_d d a b)
        ≤ 2 * d * ((2 * k + 1 : ℝ) ^ (d - 1) * φ k) := by
    intro k hk
    obtain ⟨b₀, hb₀, hd⟩ := Finset.mem_image.mp hk
    have hk1 : m + 1 ≤ k := by
      rw [hFfar, Finset.mem_filter] at hb₀
      rw [← hd]; exact hb₀.2
    calc ∑ b ∈ Ffar.filter (fun b => distInf_d d a b = k), φ (distInf_d d a b)
        = ∑ b ∈ Ffar.filter (fun b => distInf_d d a b = k), φ k := by
          apply Finset.sum_congr rfl
          intro b hb
          rw [Finset.mem_filter] at hb
          rw [hb.2]
      _ = (Ffar.filter (fun b => distInf_d d a b = k)).card * φ k := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * d * (2 * k + 1) ^ (d - 1) : ℕ) * φ k := by
          apply mul_le_mul_of_nonneg_right _ (hφ0 k)
          have hcard : (Ffar.filter (fun b => distInf_d d a b = k)).card
              ≤ 2 * d * (2 * k + 1) ^ (d - 1) := by
            calc (Ffar.filter (fun b => distInf_d d a b = k)).card
                ≤ (F.filter (fun b => distInf_d d a b = k)).card := by
                  apply Finset.card_le_card
                  intro b hb
                  rw [Finset.mem_filter] at hb ⊢
                  rw [hFfar, Finset.mem_filter] at hb
                  exact ⟨hb.1.1, hb.2⟩
              _ ≤ 2 * d * (2 * k + 1) ^ (d - 1) := card_sphere_d_le d F a (by omega)
          exact_mod_cast hcard
      _ = 2 * d * ((2 * k + 1 : ℝ) ^ (d - 1) * φ k) := by push_cast; ring
  calc ∑ k ∈ Ffar.image (distInf_d d a),
        ∑ b ∈ Ffar.filter (fun b => distInf_d d a b = k), φ (distInf_d d a b)
      ≤ ∑ k ∈ Ffar.image (distInf_d d a),
          2 * d * ((2 * k + 1 : ℝ) ^ (d - 1) * φ k) :=
        Finset.sum_le_sum hfiber
    _ = 2 * d * ∑ k ∈ Ffar.image (distInf_d d a),
          ((2 * k + 1 : ℝ) ^ (d - 1) * φ k) := by rw [Finset.mul_sum]
    _ ≤ 2 * d * ∑' k : ℕ, (if m + 1 ≤ k
          then (2 * k + 1 : ℝ) ^ (d - 1) * φ k else 0) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc ∑ k ∈ Ffar.image (distInf_d d a), ((2 * k + 1 : ℝ) ^ (d - 1) * φ k)
            = ∑ k ∈ Ffar.image (distInf_d d a),
                (if m + 1 ≤ k then (2 * k + 1 : ℝ) ^ (d - 1) * φ k else 0) := by
              apply Finset.sum_congr rfl
              intro k hk
              obtain ⟨b₀, hb₀, hd⟩ := Finset.mem_image.mp hk
              rw [hFfar, Finset.mem_filter] at hb₀
              rw [ite_eq_left (by rw [← hd]; exact hb₀.2)]
          _ ≤ ∑' k : ℕ, (if m + 1 ≤ k
                then (2 * k + 1 : ℝ) ^ (d - 1) * φ k else 0) := by
              apply hsum'.sum_le_tsum
              intro k _
              exact hweight0 k

/-- **`sum_dist_far_d_le`, converted to the `tailT_d` form** (the ℤ^d analogue of
`sum_dist_far_le`'s `8·tailT` conclusion, with `8` replaced by `2d·3^{d-1}`): for
nonnegative `φ` with `Σ_k k^{d-1}φ(k) < ∞`, the far-set sum of `φ(dist)` is at most
`2d·3^{d-1}·tailT_d d φ m`. Bridges via `(2k+1)^{d-1} ≤ 3^{d-1}k^{d-1}` on `k ≥ 1`
(the same bound `sum_dist_far_d_le`'s summability proof already used, now applied as
an inequality between the two `tsum`s). -/
theorem sum_dist_far_d_le' (d : ℕ) (F : Finset (Site d)) (a : Site d) (m : ℕ)
    (φ : ℕ → ℝ) (hφ0 : ∀ k, 0 ≤ φ k)
    (hsum : Summable (fun k : ℕ => (k : ℝ) ^ (d - 1) * φ k)) :
    ∑ b ∈ F.filter (fun b => m + 1 ≤ distInf_d d a b), φ (distInf_d d a b)
      ≤ 2 * d * 3 ^ (d - 1) * tailT_d d φ m := by
  have h1 := sum_dist_far_d_le d F a m φ hφ0 hsum
  have hweight0 : ∀ k : ℕ,
      0 ≤ (if m + 1 ≤ k then (2 * k + 1 : ℝ) ^ (d - 1) * φ k else 0) := by
    intro k; split
    · exact mul_nonneg (by positivity) (hφ0 k)
    · exact le_rfl
  have htail0 : ∀ k : ℕ,
      0 ≤ (if m + 1 ≤ k then (k : ℝ) ^ (d - 1) * φ k else 0) := by
    intro k; split
    · exact mul_nonneg (by positivity) (hφ0 k)
    · exact le_rfl
  have hsum' : Summable (fun k : ℕ =>
      if m + 1 ≤ k then (2 * k + 1 : ℝ) ^ (d - 1) * φ k else 0) := by
    apply Summable.of_nonneg_of_le hweight0 ?_ (hsum.mul_left ((3 : ℝ) ^ (d - 1)))
    intro k
    split
    · rename_i hk
      have hk1 : 1 ≤ k := by omega
      have hbase : (2 * (k : ℝ) + 1) ≤ 3 * k := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      have hpow : (2 * (k : ℝ) + 1) ^ (d - 1) ≤ 3 ^ (d - 1) * (k : ℝ) ^ (d - 1) := by
        rw [← mul_pow]; gcongr
      calc (2 * (k : ℝ) + 1) ^ (d - 1) * φ k
          ≤ (3 ^ (d - 1) * (k : ℝ) ^ (d - 1)) * φ k :=
            mul_le_mul_of_nonneg_right hpow (hφ0 k)
        _ = 3 ^ (d - 1) * ((k : ℝ) ^ (d - 1) * φ k) := by ring
    · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hφ0 k))
  have htail_sum : Summable (fun k : ℕ =>
      if m + 1 ≤ k then (k : ℝ) ^ (d - 1) * φ k else 0) := by
    apply Summable.of_nonneg_of_le htail0 (fun k => ?_) hsum
    split
    · exact le_refl _
    · exact mul_nonneg (by positivity) (hφ0 k)
  have h2 : (∑' k : ℕ, (if m + 1 ≤ k then (2 * k + 1 : ℝ) ^ (d - 1) * φ k else 0))
      ≤ 3 ^ (d - 1) * tailT_d d φ m := by
    rw [tailT_d, ← tsum_mul_left]
    apply Summable.tsum_le_tsum _ hsum' (htail_sum.mul_left _)
    intro k
    split
    · rename_i hk
      have hk1 : 1 ≤ k := by omega
      have hbase : (2 * (k : ℝ) + 1) ≤ 3 * k := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      have hpow : (2 * (k : ℝ) + 1) ^ (d - 1) ≤ 3 ^ (d - 1) * (k : ℝ) ^ (d - 1) := by
        rw [← mul_pow]; gcongr
      calc (2 * (k : ℝ) + 1) ^ (d - 1) * φ k
          ≤ (3 ^ (d - 1) * (k : ℝ) ^ (d - 1)) * φ k :=
            mul_le_mul_of_nonneg_right hpow (hφ0 k)
        _ = 3 ^ (d - 1) * ((k : ℝ) ^ (d - 1) * φ k) := by ring
    · positivity
  calc ∑ b ∈ F.filter (fun b => m + 1 ≤ distInf_d d a b), φ (distInf_d d a b)
      ≤ 2 * d * ∑' k : ℕ, (if m + 1 ≤ k
          then (2 * k + 1 : ℝ) ^ (d - 1) * φ k else 0) := h1
    _ ≤ 2 * d * (3 ^ (d - 1) * tailT_d d φ m) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * d * 3 ^ (d - 1) * tailT_d d φ m := by ring

/-! ## `h1a`: the bias bound on ℤ^d -/

section RateH1a

open MeasureTheory

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : ℕ} {X : Site d → Ω → ℝ} {C : ℝ} {φ : ℕ → ℝ}

/-- **The bias bound (`h1`, first half) on `Site d`**:
`|1 − E[Σ_a Y_aT_a]| ≤ 8d·3^{d-1}·C²·card·tailT_d(m)/σ²`. -/
theorem abs_one_sub_integral_V_le_d
    (hC0 : 0 ≤ C)
    (hXm : ∀ a, Measurable (X a)) (hXb : ∀ a ω, |X a ω| ≤ C)
    (hXc : ∀ a, ∫ ω, X a ω ∂μ = 0)
    (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k : ℝ) ^ (d - 1) * φ k))
    (hmix : ∀ (k : ℕ) (P Q : Set (Site d)),
      (∀ p ∈ P, ∀ q ∈ Q, k ≤ distInf_d d p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma X P) (fieldSigma X Q) ≤ φ k)
    (F : Finset (Site d)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv)
    (hvar : ∫ ω, (∑ a ∈ F, X a ω) ^ 2 ∂μ = σv ^ 2) :
    |1 - ∫ ω, ∑ a ∈ F, (X a ω / σv)
        * (∑ b ∈ nearSet_d d F mrad a, X b ω / σv) ∂μ|
      ≤ 8 * d * 3 ^ (d - 1) * C ^ 2 * F.card * tailT_d d φ mrad / σv ^ 2 := by
  have hXXi : ∀ a b, Integrable (fun ω => (X a ω / σv) * (X b ω / σv)) μ :=
    fun a b =>
    Integrable.mono' (integrable_const ((C / σv) * (C / σv)))
      (((hXm a).div_const _).mul ((hXm b).div_const _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
        · rw [abs_div, abs_of_pos hσ]
          gcongr
          exact hXb a ω
        · rw [abs_div, abs_of_pos hσ]
          gcongr
          exact hXb b ω)
  have hVint : ∫ ω, ∑ a ∈ F, (X a ω / σv)
      * (∑ b ∈ nearSet_d d F mrad a, X b ω / σv) ∂μ
        = ∑ a ∈ F, ∑ b ∈ nearSet_d d F mrad a,
            ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ := by
    have hpt : ∀ ω, ∑ a ∈ F, (X a ω / σv)
        * (∑ b ∈ nearSet_d d F mrad a, X b ω / σv)
          = ∑ a ∈ F, ∑ b ∈ nearSet_d d F mrad a,
              (X a ω / σv) * (X b ω / σv) := by
      intro ω
      exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    simp_rw [hpt]
    rw [integral_finsetSum F fun a _ => integrable_finsetSum _
      fun b _ => hXXi a b]
    exact Finset.sum_congr rfl fun a _ =>
      integral_finsetSum _ fun b _ => hXXi a b
  have hone : (1 : ℝ) = ∑ a ∈ F, ∑ b ∈ F,
      ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ := by
    have hsq : ∫ ω, (∑ a ∈ F, X a ω / σv) ^ 2 ∂μ = 1 := by
      have hdiv : ∀ ω, (∑ a ∈ F, X a ω / σv) ^ 2
          = (∑ a ∈ F, X a ω) ^ 2 / σv ^ 2 := by
        intro ω
        rw [← Finset.sum_div]
        rw [div_pow]
      simp_rw [hdiv]
      rw [integral_div, hvar]
      field_simp
    rw [← hsq]
    have hYbd : ∀ (a : Site d) (ω : Ω), |X a ω / σv| ≤ C / σv := by
      intro a ω
      rw [abs_div, abs_of_pos hσ]
      exact (div_le_div_iff_of_pos_right hσ).mpr (hXb a ω)
    exact SteinGate.integral_sq_sum_eq F (fun a ω => X a ω / σv)
      (fun a => (hXm a).div_const _) (Cb := fun _ => C / σv) hYbd
  rw [hVint, hone]
  have hsplit : ∀ a ∈ F,
      (∑ b ∈ F, ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ)
        - ∑ b ∈ nearSet_d d F mrad a, ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ
      = ∑ b ∈ farSet_d d F mrad a, ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ := by
    intro a _
    have h := Finset.sum_filter_add_sum_filter_not F
      (fun b => mrad + 1 ≤ distInf_d d a b)
      (fun b => ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ)
    rw [farSet_d, nearSet_d]
    linarith
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl hsplit]
  have hpair : ∀ (a b : Site d),
      |∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ|
        ≤ 4 * C ^ 2 * φ (distInf_d d a b) / σv ^ 2 := by
    intro a b
    have hXX : (fun ω => (X a ω / σv) * (X b ω / σv))
        = fun ω => (X a ω * X b ω) / σv ^ 2 := by
      funext ω
      field_simp
    rw [hXX, integral_div, abs_div, abs_of_pos (a := σv ^ 2) (by positivity)]
    exact (div_le_div_iff_of_pos_right (by positivity)).mpr
      (abs_integral_mul_le_of_mix_d d X hXm hXb hC0 hXc hmix a b)
  calc |∑ a ∈ F, ∑ b ∈ farSet_d d F mrad a,
          ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ|
      ≤ ∑ a ∈ F, |∑ b ∈ farSet_d d F mrad a,
          ∫ ω, (X a ω / σv) * (X b ω / σv) ∂μ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ F, ∑ b ∈ farSet_d d F mrad a,
          4 * C ^ 2 * φ (distInf_d d a b) / σv ^ 2 := by
        apply Finset.sum_le_sum
        intro a _
        exact le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun b _ => hpair a b)
    _ ≤ ∑ _a ∈ F, 4 * C ^ 2 / σv ^ 2 * (2 * d * 3 ^ (d - 1) * tailT_d d φ mrad) := by
        apply Finset.sum_le_sum
        intro a _
        have hfar := sum_dist_far_d_le' d F a mrad φ hφ0 hφsum
        calc ∑ b ∈ farSet_d d F mrad a, 4 * C ^ 2 * φ (distInf_d d a b) / σv ^ 2
            = 4 * C ^ 2 / σv ^ 2
                * ∑ b ∈ farSet_d d F mrad a, φ (distInf_d d a b) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun b _ => by ring
          _ ≤ 4 * C ^ 2 / σv ^ 2 * (2 * d * 3 ^ (d - 1) * tailT_d d φ mrad) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact hfar
    _ = 8 * d * 3 ^ (d - 1) * C ^ 2 * F.card * tailT_d d φ mrad / σv ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

end RateH1a

/-! ## `h1b`: the master variance bound on ℤ^d -/

section RateH1b

open MeasureTheory

variable {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : ℕ} {X : Site d → Ω → ℝ} {C : ℝ} {φ : ℕ → ℝ}

/-- **`Σ k^{d-1}·φ(k) < ∞` implies `Σ φ(k) < ∞`** (the ℤ^d analogue of
`LatticeCLT.summable_of_summable_nat_mul`, exponent `d-1` instead of `1`). -/
lemma summable_of_summable_nat_mul_d (d : ℕ) {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k : ℝ) ^ (d - 1) * φ k)) :
    Summable φ := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun k => hφ0 (k + 1)) (fun k => ?_)
    ((summable_nat_add_iff 1).mpr hφsum)
  have hbase : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (d - 1) := one_le_pow₀ hbase
  nlinarith [hφ0 (k + 1)]

/-- **Polynomial shift bound**: `(k+2m)^{d-1} ≤ ((2m+1)·2)^{d-1}·(k^{d-1}+1)`.
Proved via `k+2m ≤ (2m+1)(k+1)` (arithmetic) and `(k+1)^{d-1} ≤ 2^{d-1}(k^{d-1}+1)`
(case split on `k = 0` vs `k ≥ 1`, using `k+1 ≤ 2k` for `k ≥ 1`). -/
lemma pow_shift_le_d (d mrad : ℕ) (k : ℕ) :
    ((k : ℝ) + 2 * mrad) ^ (d - 1)
      ≤ ((2 * mrad + 1) * 2 : ℝ) ^ (d - 1) * ((k : ℝ) ^ (d - 1) + 1) := by
  have h1 : (k : ℝ) + 2 * mrad ≤ (2 * mrad + 1) * (k + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) mrad]
  have h2 : ((k : ℝ) + 2 * mrad) ^ (d - 1) ≤ ((2 * mrad + 1) * (k + 1) : ℝ) ^ (d - 1) :=
    pow_le_pow_left₀ (by positivity) h1 _
  have h4 : ((k : ℝ) + 1) ^ (d - 1) ≤ 2 ^ (d - 1) * ((k : ℝ) ^ (d - 1) + 1) := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · subst hk0
      have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ (d - 1) := by positivity
      have h1 : (1 : ℝ) ≤ 2 ^ (d - 1) := one_le_pow₀ (by norm_num)
      norm_num
      nlinarith
    · have hle : (k : ℝ) + 1 ≤ 2 * k := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      have h5 : ((k : ℝ) + 1) ^ (d - 1) ≤ (2 * (k : ℝ)) ^ (d - 1) :=
        pow_le_pow_left₀ (by positivity) hle _
      have h6 : (2 * (k : ℝ)) ^ (d - 1) = 2 ^ (d - 1) * (k : ℝ) ^ (d - 1) := by
        rw [mul_pow]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (d - 1),
        pow_nonneg (Nat.cast_nonneg (α := ℝ) k) (d - 1)]
  calc ((k : ℝ) + 2 * mrad) ^ (d - 1)
      ≤ ((2 * mrad + 1) * (k + 1) : ℝ) ^ (d - 1) := h2
    _ = (2 * mrad + 1 : ℝ) ^ (d - 1) * ((k : ℝ) + 1) ^ (d - 1) := by rw [mul_pow]
    _ ≤ (2 * mrad + 1 : ℝ) ^ (d - 1) * (2 ^ (d - 1) * ((k : ℝ) ^ (d - 1) + 1)) := by
        apply mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = ((2 * mrad + 1) * 2 : ℝ) ^ (d - 1) * ((k : ℝ) ^ (d - 1) + 1) := by
        rw [mul_pow]; ring

/-- **Summability of the `2m`-shifted weight `k^{d-1}·φ(k − 2m)`** (the ℤ^d
analogue of `LatticeCLT.summable_shift_mul`). -/
lemma summable_shift_mul_d (d : ℕ) {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k : ℝ) ^ (d - 1) * φ k)) (mrad : ℕ) :
    Summable (fun k : ℕ => (k : ℝ) ^ (d - 1) * φ (k - 2 * mrad)) := by
  rw [← summable_nat_add_iff (2 * mrad)]
  have hcongr : (fun k : ℕ => ((k + 2 * mrad : ℕ) : ℝ) ^ (d - 1)
      * φ (k + 2 * mrad - 2 * mrad))
      = fun k : ℕ => ((k : ℝ) + 2 * mrad) ^ (d - 1) * φ k := by
    funext k
    have h1 : k + 2 * mrad - 2 * mrad = k := by omega
    rw [h1]; push_cast; ring_nf
  rw [hcongr]
  have hφ := summable_of_summable_nat_mul_d d hφ0 hφsum
  have hbound : ∀ k : ℕ, ((k : ℝ) + 2 * mrad) ^ (d - 1) * φ k
      ≤ ((2 * mrad + 1) * 2 : ℝ) ^ (d - 1) * ((k : ℝ) ^ (d - 1) * φ k + φ k) := by
    intro k
    have hps := pow_shift_le_d d mrad k
    have hφk := hφ0 k
    nlinarith [mul_le_mul_of_nonneg_right hps hφk]
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (hφ0 k))
    hbound ((hφsum.add hφ).mul_left _)

/-- **Shifted-tail comparison on ℤ^d**:
`Σ'_{k ≥ 3m+2} k^{d-1}·φ(k−2m) ≤ 3^{d-1}·tailT_d(m)` (the ℤ^d analogue of
`LatticeCLT.tsum_shift_tail_le`). -/
lemma tsum_shift_tail_le_d (d : ℕ) {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k : ℝ) ^ (d - 1) * φ k)) (mrad : ℕ) :
    (∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
        then (k : ℝ) ^ (d - 1) * φ (k - 2 * mrad) else 0))
      ≤ 3 ^ (d - 1) * tailT_d d φ mrad := by
  have hshift := summable_shift_mul_d d hφ0 hφsum mrad
  have hg1 : ∀ k : ℕ, 0 ≤ (k : ℝ) ^ (d - 1) * φ (k - 2 * mrad) := fun k =>
    mul_nonneg (by positivity) (hφ0 _)
  have hg2 : ∀ k : ℕ, 0 ≤ 3 ^ (d - 1) *
      (((k - 2 * mrad : ℕ) : ℝ) ^ (d - 1) * φ (k - 2 * mrad)) := fun k =>
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (hφ0 _))
  have hs1 : Summable (fun k : ℕ =>
      if 3 * mrad + 1 + 1 ≤ k then (k : ℝ) ^ (d - 1) * φ (k - 2 * mrad) else 0) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hshift
    · split; · exact hg1 k
      · exact le_rfl
    · split; · exact le_rfl
      · exact hg1 k
  have hmid_le : ∀ k : ℕ, 3 ^ (d - 1) *
      (((k - 2 * mrad : ℕ) : ℝ) ^ (d - 1) * φ (k - 2 * mrad))
      ≤ 3 ^ (d - 1) * ((k : ℝ) ^ (d - 1) * φ (k - 2 * mrad)) := by
    intro k
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (hφ0 _)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le k (2 * mrad)) _
  have hs2 : Summable (fun k : ℕ =>
      if 3 * mrad + 1 + 1 ≤ k
        then 3 ^ (d - 1) * (((k - 2 * mrad : ℕ) : ℝ) ^ (d - 1) * φ (k - 2 * mrad))
        else 0) := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hshift.mul_left (3 ^ (d - 1)))
    · split; · exact hg2 k
      · exact le_rfl
    · split; · exact hmid_le k
      · exact mul_nonneg (by positivity) (hg1 k)
  have hstep1 : (∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
      then (k : ℝ) ^ (d - 1) * φ (k - 2 * mrad) else 0))
      ≤ ∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
        then 3 ^ (d - 1) * (((k - 2 * mrad : ℕ) : ℝ) ^ (d - 1) * φ (k - 2 * mrad))
        else 0) := by
    apply hs1.tsum_mono hs2
    intro k
    dsimp only
    split_ifs with hk
    · have h2m : 2 * mrad ≤ k := by omega
      have hcast : ((k - 2 * mrad : ℕ) : ℝ) = (k : ℝ) - 2 * mrad := by
        push_cast [Nat.cast_sub h2m]; ring
      have hkr : (3 * mrad + 2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hineq : (k : ℝ) ≤ 3 * ((k - 2 * mrad : ℕ) : ℝ) := by
        rw [hcast]; linarith
      have hpow : (k : ℝ) ^ (d - 1) ≤ (3 * ((k - 2 * mrad : ℕ) : ℝ)) ^ (d - 1) :=
        pow_le_pow_left₀ (by positivity) hineq _
      calc (k : ℝ) ^ (d - 1) * φ (k - 2 * mrad)
          ≤ (3 * ((k - 2 * mrad : ℕ) : ℝ)) ^ (d - 1) * φ (k - 2 * mrad) :=
            mul_le_mul_of_nonneg_right hpow (hφ0 _)
        _ = 3 ^ (d - 1) * (((k - 2 * mrad : ℕ) : ℝ) ^ (d - 1) * φ (k - 2 * mrad)) := by
            rw [mul_pow]; ring
    · exact le_rfl
  have hstep2 : (∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
      then 3 ^ (d - 1) * (((k - 2 * mrad : ℕ) : ℝ) ^ (d - 1) * φ (k - 2 * mrad)) else 0))
      = 3 ^ (d - 1) * ∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
        then ((k - 2 * mrad : ℕ) : ℝ) ^ (d - 1) * φ (k - 2 * mrad) else 0) := by
    rw [← tsum_mul_left]
    congr 1; funext k; rw [mul_ite, mul_zero]
  have hstep3 : (∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
      then ((k - 2 * mrad : ℕ) : ℝ) ^ (d - 1) * φ (k - 2 * mrad) else 0))
      = ∑' j : ℕ, (if mrad + 2 ≤ j then (j : ℝ) ^ (d - 1) * φ j else 0) := by
    have hinj : Function.Injective (fun j : ℕ => j + 2 * mrad) := add_left_injective _
    have hzero : ∀ k ∉ Set.range (fun j : ℕ => j + 2 * mrad),
        (if 3 * mrad + 1 + 1 ≤ k
          then ((k - 2 * mrad : ℕ) : ℝ) ^ (d - 1) * φ (k - 2 * mrad) else 0) = 0 := by
      intro k hk
      rw [ite_eq_right]
      intro hle
      refine hk ⟨k - 2 * mrad, ?_⟩
      simp only []
      omega
    rw [← hinj.tsum_eq (Function.support_subset_iff'.mpr hzero)]
    apply tsum_congr
    intro j
    have h1 : j + 2 * mrad - 2 * mrad = j := by omega
    rw [h1]
    by_cases hj : mrad + 2 ≤ j
    · rw [ite_eq_left (by omega), ite_eq_left hj]
    · rw [ite_eq_right (by omega), ite_eq_right hj]
  have hstep4 : (∑' j : ℕ, (if mrad + 2 ≤ j then (j : ℝ) ^ (d - 1) * φ j else 0))
      ≤ tailT_d d φ mrad := by
    unfold tailT_d
    have hsl : Summable (fun j : ℕ =>
        if mrad + 2 ≤ j then (j : ℝ) ^ (d - 1) * φ j else 0) := by
      refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hφsum
      · split; · exact mul_nonneg (by positivity) (hφ0 j)
        · exact le_rfl
      · split; · exact le_rfl
        · exact mul_nonneg (by positivity) (hφ0 j)
    have hsr : Summable (fun j : ℕ =>
        if mrad + 1 ≤ j then (j : ℝ) ^ (d - 1) * φ j else 0) := by
      refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hφsum
      · split; · exact mul_nonneg (by positivity) (hφ0 j)
        · exact le_rfl
      · split; · exact le_rfl
        · exact mul_nonneg (by positivity) (hφ0 j)
    apply hsl.tsum_mono hsr
    intro j
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · exact mul_nonneg (by positivity) (hφ0 j)
    · exact le_rfl
  calc (∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
        then (k : ℝ) ^ (d - 1) * φ (k - 2 * mrad) else 0))
      ≤ ∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
          then 3 ^ (d - 1) * (((k - 2 * mrad : ℕ) : ℝ) ^ (d - 1) * φ (k - 2 * mrad))
          else 0) := hstep1
    _ = 3 ^ (d - 1) * ∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
          then ((k - 2 * mrad : ℕ) : ℝ) ^ (d - 1) * φ (k - 2 * mrad) else 0) := hstep2
    _ = 3 ^ (d - 1) * ∑' j : ℕ, (if mrad + 2 ≤ j then (j : ℝ) ^ (d - 1) * φ j else 0) := by
        rw [hstep3]
    _ ≤ 3 ^ (d - 1) * tailT_d d φ mrad :=
        mul_le_mul_of_nonneg_left hstep4 (by positivity)

/-- **The variance bound on ℤ^d** (`h1`, second half; the ℤ^d analogue of
`LatticeCLT.abs_var_V_le`): with `D = (2m+1)^d·C²/σ²`,

    Var(Σ_a Y_aT_a) ≤ card·D²·(2·(2d(6m+3)^{d-1}·(1+1))^2·... + 2·2d·3^{d-1}·4·3^{d-1}·tailT_d(m)).

The exact constant is a routine (if unlovely) function of `d` and `mrad`;
what matters for the downstream rate conditions is that it is *polynomial in
`mrad`* and *vanishes with `tailT_d φ mrad`* — both properties transport
directly from the ℤ² argument via `card_ball_d_le`/`sum_dist_far_d_le'`. -/
theorem abs_var_V_d_le
    (hC0 : 0 ≤ C)
    (hXm : ∀ a, Measurable (X a)) (hXb : ∀ a ω, |X a ω| ≤ C)
    (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k : ℝ) ^ (d - 1) * φ k))
    (hmix : ∀ (k : ℕ) (P Q : Set (Site d)),
      (∀ p ∈ P, ∀ q ∈ Q, k ≤ distInf_d d p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma X P) (fieldSigma X Q) ≤ φ k)
    (F : Finset (Site d)) (mrad : ℕ) {σv : ℝ} (hσ : 0 < σv) :
    |(∫ ω, (∑ a ∈ F, (X a ω / σv)
          * (∑ b ∈ nearSet_d d F mrad a, X b ω / σv)) ^ 2 ∂μ)
      - (∫ ω, ∑ a ∈ F, (X a ω / σv)
          * (∑ b ∈ nearSet_d d F mrad a, X b ω / σv) ∂μ) ^ 2|
      ≤ F.card * ((2 * mrad + 1) ^ d * C ^ 2 / σv ^ 2) ^ 2
          * (2 * ((2 * (3 * mrad + 1) + 1) ^ d : ℝ)
              + 4 * (2 * d * 3 ^ (d - 1)) * (3 ^ (d - 1) * tailT_d d φ mrad)) := by
  set D : ℝ := (2 * mrad + 1) ^ d * C ^ 2 / σv ^ 2 with hD_def
  have hD0 : 0 ≤ D := by rw [hD_def]; positivity
  set W : (Site d) → Ω → ℝ := fun a ω => (X a ω / σv)
    * (∑ b ∈ nearSet_d d F mrad a, X b ω / σv) with hW_def
  have hWm : ∀ a, Measurable (W a) := fun a =>
    ((hXm a).div_const _).mul
      (Finset.measurable_sum _ fun b _ => (hXm b).div_const _)
  have hWb : ∀ a ω, |W a ω| ≤ D := by
    intro a ω
    have h1 : |X a ω / σv| ≤ C / σv := by
      rw [abs_div, abs_of_pos hσ]
      exact (div_le_div_iff_of_pos_right hσ).mpr (hXb a ω)
    have h2 := abs_nearSum_d_le d hXb F mrad hσ a ω
    calc |W a ω|
        = |X a ω / σv| * |∑ b ∈ nearSet_d d F mrad a, X b ω / σv| := by
          rw [hW_def, abs_mul]
      _ ≤ (C / σv) * ((2 * mrad + 1) ^ d * C / σv) := by
          apply mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = D := by rw [hD_def]; field_simp
  have habsint : ∀ (f : Ω → ℝ) (K : ℝ), (∀ ω, |f ω| ≤ K) →
      |∫ ω, f ω ∂μ| ≤ K := by
    intro f K hK
    calc |∫ ω, f ω ∂μ| ≤ ∫ ω, |f ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, K ∂μ := integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun ω => abs_nonneg _)
          (integrable_const _)
          (Filter.Eventually.of_forall hK)
      _ = K := by simp
  have hWloc : ∀ a ∈ F, @Measurable Ω ℝ
      (fieldSigma X ↑(nearSet_d d F mrad a)) _ (W a) := by
    intro a ha
    have hmema : a ∈ (↑(nearSet_d d F mrad a) : Set (Site d)) := by
      rw [Finset.mem_coe, nearSet_d, Finset.mem_filter]
      have hzero : distInf_d d a a = 0 := by unfold distInf_d; simp
      exact ⟨ha, by omega⟩
    have h1 : @Measurable Ω ℝ (fieldSigma X ↑(nearSet_d d F mrad a)) _
        (fun ω => X a ω / σv) :=
      (measurable_fieldSigma_apply X hmema).div_const _
    have h2 : @Measurable Ω ℝ (fieldSigma X ↑(nearSet_d d F mrad a)) _
        (fun ω => ∑ b ∈ nearSet_d d F mrad a, X b ω / σv) := by
      have hsum := measurable_fieldSigma_sum X (nearSet_d d F mrad a)
        (le_refl (↑(nearSet_d d F mrad a) : Set (Site d)))
      have heq : (fun ω => ∑ b ∈ nearSet_d d F mrad a, X b ω / σv)
          = fun ω => (∑ b ∈ nearSet_d d F mrad a, X b ω) / σv :=
        funext fun ω => (Finset.sum_div _ _ _).symm
      rw [heq]
      exact hsum.div_const _
    exact h1.mul h2
  set β : (Site d) → (Site d) → ℝ := fun a b =>
    if distInf_d d a b ≤ 3 * mrad + 1 then 2 * D ^ 2
    else 4 * D ^ 2 * φ (distInf_d d a b - 2 * mrad) with hβ_def
  have hcov : ∀ a ∈ F, ∀ b ∈ F,
      |(∫ ω, W a ω * W b ω ∂μ)
        - (∫ ω, W a ω ∂μ) * (∫ ω, W b ω ∂μ)| ≤ β a b := by
    intro a ha b hb
    rw [hβ_def]
    dsimp only
    split_ifs with hd
    · have h1 : |∫ ω, W a ω * W b ω ∂μ| ≤ D ^ 2 := by
        apply habsint
        intro ω
        rw [abs_mul, sq]
        exact mul_le_mul (hWb a ω) (hWb b ω) (abs_nonneg _) hD0
      have h2 : |(∫ ω, W a ω ∂μ) * (∫ ω, W b ω ∂μ)| ≤ D ^ 2 := by
        rw [abs_mul, sq]
        exact mul_le_mul (habsint _ _ (hWb a)) (habsint _ _ (hWb b))
          (abs_nonneg _) hD0
      calc |(∫ ω, W a ω * W b ω ∂μ) - (∫ ω, W a ω ∂μ) * (∫ ω, W b ω ∂μ)|
          ≤ |∫ ω, W a ω * W b ω ∂μ| + |(∫ ω, W a ω ∂μ) * (∫ ω, W b ω ∂μ)| :=
            abs_sub _ _
        _ ≤ 2 * D ^ 2 := by linarith
    · push Not at hd
      have hsep : ∀ p ∈ (↑(nearSet_d d F mrad a) : Set (Site d)),
          ∀ q ∈ (↑(nearSet_d d F mrad b) : Set (Site d)),
          distInf_d d a b - 2 * mrad ≤ distInf_d d p q := by
        intro p hp q hq
        rw [Finset.mem_coe, nearSet_d, Finset.mem_filter] at hp hq
        have h1 : distInf_d d a p ≤ mrad := by omega
        have h2 : distInf_d d b q ≤ mrad := by omega
        have h7 : distInf_d d a b
            ≤ distInf_d d a p + distInf_d d p q + distInf_d d q b := by
          calc distInf_d d a b ≤ distInf_d d a p + distInf_d d p b :=
                distInf_d_triangle d a p b
            _ ≤ distInf_d d a p + (distInf_d d p q + distInf_d d q b) := by
                have := distInf_d_triangle d p q b
                omega
            _ = distInf_d d a p + distInf_d d p q + distInf_d d q b := by ring
        have h8 : distInf_d d q b = distInf_d d b q := distInf_d_symm d q b
        omega
      have hα := hmix (distInf_d d a b - 2 * mrad)
        ↑(nearSet_d d F mrad a) ↑(nearSet_d d F mrad b) hsep
      have hcov4 := @abs_cov_le_four_mul_alphaMixCoef Ω m0 μ inferInstance
        (fieldSigma X ↑(nearSet_d d F mrad a))
        (fieldSigma X ↑(nearSet_d d F mrad b))
        (fieldSigma_le X hXm _) (fieldSigma_le X hXm _)
        (W a) (W b) (hWloc a ha) (hWloc b hb)
        D D (hWb a) (hWb b) hD0 hD0
      calc |(∫ ω, W a ω * W b ω ∂μ) - (∫ ω, W a ω ∂μ) * (∫ ω, W b ω ∂μ)|
          ≤ 4 * D * D * @alphaMixCoef Ω m0 μ
              (fieldSigma X ↑(nearSet_d d F mrad a))
              (fieldSigma X ↑(nearSet_d d F mrad b)) := hcov4
        _ ≤ 4 * D ^ 2 * φ (distInf_d d a b - 2 * mrad) := by
            have h0 := @alphaMixCoef_nonneg Ω m0 μ inferInstance
              (fieldSigma X ↑(nearSet_d d F mrad a))
              (fieldSigma X ↑(nearSet_d d F mrad b))
            nlinarith [hα]
  have hengine := abs_var_sum_le_sum_covBound F W hWm (C := fun _ => D)
    (fun a ω => hWb a ω) hcov
  have hβsum : ∑ a ∈ F, ∑ b ∈ F, β a b
      ≤ F.card * D ^ 2 * (2 * ((2 * (3 * mrad + 1) + 1) ^ d : ℝ)
          + 4 * (2 * d * 3 ^ (d - 1)) * (3 ^ (d - 1) * tailT_d d φ mrad)) := by
    have hper : ∀ a ∈ F, ∑ b ∈ F, β a b
        ≤ D ^ 2 * (2 * ((2 * (3 * mrad + 1) + 1) ^ d : ℝ)
            + 4 * (2 * d * 3 ^ (d - 1)) * (3 ^ (d - 1) * tailT_d d φ mrad)) := by
      intro a _
      have hsplit := Finset.sum_filter_add_sum_filter_not F
        (fun b => distInf_d d a b ≤ 3 * mrad + 1) (β a)
      have hclose : ∑ b ∈ F.filter (fun b => distInf_d d a b ≤ 3 * mrad + 1), β a b
          ≤ ((2 * (3 * mrad + 1) + 1) ^ d : ℝ) * (2 * D ^ 2) := by
        calc ∑ b ∈ F.filter (fun b => distInf_d d a b ≤ 3 * mrad + 1), β a b
            = ∑ b ∈ F.filter (fun b => distInf_d d a b ≤ 3 * mrad + 1), 2 * D ^ 2 := by
              apply Finset.sum_congr rfl
              intro b hb
              rw [Finset.mem_filter] at hb
              rw [hβ_def]; dsimp only; rw [ite_eq_left hb.2]
          _ = (F.filter (fun b => distInf_d d a b ≤ 3 * mrad + 1)).card * (2 * D ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 * (3 * mrad + 1) + 1) ^ d : ℕ) * (2 * D ^ 2) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast card_ball_d_le d F a (3 * mrad + 1)
          _ = ((2 * (3 * mrad + 1) + 1) ^ d : ℝ) * (2 * D ^ 2) := by push_cast; ring
      have hfar : ∑ b ∈ F.filter (fun b => ¬ (distInf_d d a b ≤ 3 * mrad + 1)), β a b
          ≤ 4 * D ^ 2 * ((2 * d * 3 ^ (d - 1)) * (3 ^ (d - 1) * tailT_d d φ mrad)) := by
        have hpred : F.filter (fun b => ¬ (distInf_d d a b ≤ 3 * mrad + 1))
            = F.filter (fun b => (3 * mrad + 1) + 1 ≤ distInf_d d a b) := by
          apply Finset.filter_congr; intro b _; constructor <;> intro h <;> omega
        rw [hpred]
        have hval : ∀ b ∈ F.filter (fun b => (3 * mrad + 1) + 1 ≤ distInf_d d a b),
            β a b = 4 * D ^ 2 * φ (distInf_d d a b - 2 * mrad) := by
          intro b hb
          rw [Finset.mem_filter] at hb
          rw [hβ_def]; dsimp only; rw [ite_eq_right (by omega)]
        rw [Finset.sum_congr rfl hval]
        have hfar2 := sum_dist_far_d_le' d F a (3 * mrad + 1) (fun k => φ (k - 2 * mrad))
          (fun k => hφ0 _) (summable_shift_mul_d d hφ0 hφsum mrad)
        have htail := tsum_shift_tail_le_d d hφ0 hφsum mrad
        have hrw : tailT_d d (fun k => φ (k - 2 * mrad)) (3 * mrad + 1)
            = ∑' k : ℕ, (if 3 * mrad + 1 + 1 ≤ k
                then (k : ℝ) ^ (d - 1) * φ (k - 2 * mrad) else 0) := rfl
        calc ∑ b ∈ F.filter (fun b => (3 * mrad + 1) + 1 ≤ distInf_d d a b),
              4 * D ^ 2 * φ (distInf_d d a b - 2 * mrad)
            = 4 * D ^ 2 * ∑ b ∈ F.filter
                (fun b => (3 * mrad + 1) + 1 ≤ distInf_d d a b),
                φ (distInf_d d a b - 2 * mrad) := by rw [Finset.mul_sum]
          _ ≤ 4 * D ^ 2 * (2 * d * 3 ^ (d - 1)
                * tailT_d d (fun k => φ (k - 2 * mrad)) (3 * mrad + 1)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact hfar2
          _ ≤ 4 * D ^ 2 * ((2 * d * 3 ^ (d - 1)) * (3 ^ (d - 1) * tailT_d d φ mrad)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [hrw]; exact htail
      calc ∑ b ∈ F, β a b
          = (∑ b ∈ F.filter (fun b => distInf_d d a b ≤ 3 * mrad + 1), β a b)
            + ∑ b ∈ F.filter (fun b => ¬ (distInf_d d a b ≤ 3 * mrad + 1)), β a b :=
            hsplit.symm
        _ ≤ ((2 * (3 * mrad + 1) + 1) ^ d : ℝ) * (2 * D ^ 2)
            + 4 * D ^ 2 * ((2 * d * 3 ^ (d - 1)) * (3 ^ (d - 1) * tailT_d d φ mrad)) :=
            add_le_add hclose hfar
        _ = D ^ 2 * (2 * ((2 * (3 * mrad + 1) + 1) ^ d : ℝ)
            + 4 * (2 * d * 3 ^ (d - 1)) * (3 ^ (d - 1) * tailT_d d φ mrad)) := by ring
    calc ∑ a ∈ F, ∑ b ∈ F, β a b
        ≤ ∑ _a ∈ F, D ^ 2 * (2 * ((2 * (3 * mrad + 1) + 1) ^ d : ℝ)
            + 4 * (2 * d * 3 ^ (d - 1)) * (3 ^ (d - 1) * tailT_d d φ mrad)) :=
          Finset.sum_le_sum hper
      _ = F.card * D ^ 2 * (2 * ((2 * (3 * mrad + 1) + 1) ^ d : ℝ)
            + 4 * (2 * d * 3 ^ (d - 1)) * (3 ^ (d - 1) * tailT_d d φ mrad)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc |(∫ ω, (∑ a ∈ F, W a ω) ^ 2 ∂μ) - (∫ ω, ∑ a ∈ F, W a ω ∂μ) ^ 2|
      ≤ ∑ a ∈ F, ∑ b ∈ F, β a b := hengine
    _ ≤ F.card * D ^ 2 * (2 * ((2 * (3 * mrad + 1) + 1) ^ d : ℝ)
          + 4 * (2 * d * 3 ^ (d - 1)) * (3 ^ (d - 1) * tailT_d d φ mrad)) := hβsum
    _ = F.card * ((2 * mrad + 1) ^ d * C ^ 2 / σv ^ 2) ^ 2
        * (2 * ((2 * (3 * mrad + 1) + 1) ^ d : ℝ)
            + 4 * (2 * d * 3 ^ (d - 1)) * (3 ^ (d - 1) * tailT_d d φ mrad)) := by
        rw [hD_def]

end RateH1b

/-! ## The polynomial mixing threshold lemma (real-form) -/

/--
**Real-exponent folding identity.** *For $k \ge 0$ and $a + b \ne 0$,
$k^{a + b} = k^a \cdot k^b$.* Direct from `Real.rpow_add'` (which requires the base
$k > 0$ and the exponent sum $\ne 0$).
-/
lemma rpow_add_of_ne_zero (k : ℕ) (a b : ℝ) (hne : a + b ≠ 0) :
    (k : ℝ) ^ (a + b) = (k : ℝ) ^ a * (k : ℝ) ^ b :=
  Real.rpow_add' (by positivity) hne

/--
**Sharpness at the boundary $\theta = d$.** *At the critical $\theta = d$, the series
$\sum_k k^{d-1} \cdot k^{-d} = \sum_k 1/k$ is the harmonic series, which diverges.*
Sketch: $k^{d-1} \cdot k^{-d} = k^{-1}$ by `rpow_add_of_ne_zero` (the exponent sum is
$0 \ne 0$... here the sum is $-1$, so we use a different fold); shifting indices
recovers $\sum 1/n$ which `Real.not_summable_one_div_natCast` rules out.
-/
theorem theta_eq_d_diverges (d : ℝ) :
    ¬ Summable (fun k : ℕ => (k : ℝ) ^ (d - 1) * (k : ℝ) ^ (-d)) := by
  -- Equivalent to `Summable (fun k => (k : ℝ) ^ (-1))`, which is the
  -- harmonic series `1 + 1/2 + 1/3 + ...` (the `k = 0` term is `0^(-1) = 0`,
  -- so it's a tail-summable offset that doesn't change summability).
  have hexp : ∀ k : ℕ, (k : ℝ) ^ (d - 1 : ℝ) * (k : ℝ) ^ (-(d : ℝ)) = (k : ℝ) ^ (-1 : ℝ) := by
    intro k
    have hne : (d - 1 : ℝ) + (-(d : ℝ)) ≠ 0 := by
      intro h
      have : (1 : ℝ) = 0 := by linarith
      exact one_ne_zero this
    rw [← rpow_add_of_ne_zero k (d - 1) (-(d : ℝ)) hne]
    ring_nf
  intro hsummable
  have hs : Summable (fun k : ℕ => (k : ℝ) ^ (-1 : ℝ)) := by
    convert hsummable using 1; funext k; rw [hexp]
  have hs' : Summable (fun k : ℕ => 1 / (k : ℝ)) := by
    simpa [Real.rpow_neg_one] using hs
  have hsShift : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) :=
    (summable_nat_add_iff 1).mpr hs'
  have hs_nat : Summable (fun n : ℕ => 1 / (n : ℝ)) :=
    (summable_nat_add_iff 1).mp hsShift
  exact Real.not_summable_one_div_natCast hs_nat

/--
**Divergence half of the threshold for $\theta < d$.** *If $\theta < d$, the series
$\sum_k k^{d-1} \cdot k^{-\theta}$ diverges.* Sketch: write the term as
$k^{(d-1) - \theta}$ and apply `Real.summable_nat_rpow` (p-series test) — summability
requires the exponent $< -1$, which contradicts $(d-1) - \theta > -1$ (from
$\theta < d$). Two sub-cases: if $\theta = d - 1$ the term is $1$ for $k \ge 1$ and the
series $\sum 1$ diverges; otherwise the p-series test gives summability only for
exponent $< -1$, contradiction.
-/
theorem theta_d_summable_lt_of_lt (d θ : ℝ) (hθ : θ < d) :
    ¬ Summable (fun k : ℕ => (k : ℝ) ^ (d - 1) * (k : ℝ) ^ (-θ)) := by
  intro hsummable
  by_cases h0 : (d - 1 : ℝ) - θ = 0
  · -- Sub-case `θ = d - 1`: term is `k^(d-1) · k^(-(d-1)) = 1` for k ≥ 1.
    -- The series Σ 1 diverges, so a summable sequence here would tend both
    -- to 0 (summability) and to 1 (eventually constant), a contradiction.
    have hval : ∀ k : ℕ, 1 ≤ k →
        (k : ℝ) ^ (d - 1) * (k : ℝ) ^ (-θ) = 1 := by
      intro k hk
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      rw [← Real.rpow_add hkpos]
      have hsum0 : (d - 1) + (-θ) = 0 := by linarith [h0]
      rw [hsum0, Real.rpow_zero]
    have htend0 := hsummable.tendsto_atTop_zero
    have htend1 : Tendsto (fun k : ℕ => (k : ℝ) ^ (d - 1) * (k : ℝ) ^ (-θ))
        atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 1] with k hk
      exact (hval k hk).symm
    exact zero_ne_one (tendsto_nhds_unique htend0 htend1)
  · -- Sub-case `θ < d - 1`: use p-series test.
    have hne : (d - 1 : ℝ) + (-θ) ≠ 0 := h0
    have hexp : ∀ k : ℕ, (k : ℝ) ^ (d - 1) * (k : ℝ) ^ (-θ)
        = (k : ℝ) ^ ((d - 1) - θ) := by
      intro k
      rw [← rpow_add_of_ne_zero k (d - 1) (-θ) hne]
      ring_nf
    have hsummable' : Summable (fun k : ℕ => (k : ℝ) ^ ((d - 1) - θ : ℝ)) := by
      simpa [hexp] using hsummable
    -- p-series: `Summable → p < -1`.  We have `p = (d-1) - θ < -1`
    -- (from `h0 : (d-1) - θ ≠ 0` and `hθ : θ < d`, since `θ < d-1`).
    have hp : ((d - 1 : ℝ) - θ : ℝ) < -1 := Real.summable_nat_rpow.mp hsummable'
    -- but from `hθ` we have `p > -1`, contradiction.
    have hp' : ((d - 1 : ℝ) - θ : ℝ) > -1 := by linarith [hθ]
    exact (lt_irrefl _ (lt_trans hp' hp)).elim

/--
**Summability half of the threshold for $\theta > d$.** *If $d < \theta$, the series
$\sum_k k^{d-1} \cdot k^{-\theta}$ converges.* The series becomes
$\sum_k k^{(d-1) - \theta} = \sum_k k^{-(\theta - d + 1)}$, a p-series with exponent
$p = (d-1) - \theta < -1$ (subtract $1$ from both sides of $d < \theta$ to get
$d - 1 < \theta - 1$). Sketch: re-express each term via `rpow_add_of_ne_zero`, then
`Real.summable_nat_rpow.mpr hp'` for $p = (d-1) - \theta < -1$.
-/
theorem theta_d_summable_of_gt (d θ : ℝ) (hθ : d < θ) :
    Summable (fun k : ℕ => (k : ℝ) ^ (d - 1) * (k : ℝ) ^ (-θ)) := by
  -- re-express each term as k^{(d-1)+(-θ)}; Mathlib's p-series gives
  -- the summability for exponent < -1.
  have hne : (d - 1 : ℝ) + (-θ) ≠ 0 := by linarith
  have hexp : ∀ k : ℕ, (k : ℝ) ^ (d - 1) * (k : ℝ) ^ (-θ)
      = (k : ℝ) ^ ((d - 1) - θ) := by
    intro k
    rw [← rpow_add_of_ne_zero k (d - 1) (-θ) hne]
    ring_nf
  have hsummable : Summable (fun k : ℕ => (k : ℝ) ^ ((d - 1) - θ : ℝ)) := by
    -- `Real.summable_nat_rpow` says `Σ (k:ℝ)^p` converges iff `p < -1`.
    -- We need `(d - 1) - θ < -1`, which follows from `d < θ`
    -- (subtract `1` from both sides of `d < θ` to get `d - 1 < θ - 1`).
    have hp' : ((d - 1 : ℝ) - θ : ℝ) < -1 := by linarith
    exact Real.summable_nat_rpow.mpr hp'
  simpa [hexp] using hsummable

/--
**Divergence half of the threshold (the contrapositive).** *If $\theta \le d$, the series
$\sum_k k^{d-1} \cdot k^{-\theta}$ diverges.* We prove the contrapositive:
$\theta \le d$ makes the series diverge. At the boundary $\theta = d$ this is
`theta_eq_d_diverges` (harmonic); for $\theta < d$ it is `theta_d_summable_lt_of_lt`.
-/
theorem theta_d_summable_of_lt (d θ : ℝ) (hθ : θ ≤ d) :
    ¬ Summable (fun k : ℕ => (k : ℝ) ^ (d - 1) * (k : ℝ) ^ (-θ)) := by
  by_cases heq : θ = d
  · -- at the boundary `θ = d`, the series is `Σ 1/k` (harmonic), diverges.
    -- Rewrite the goal using `heq : θ = d`, then apply `theta_eq_d_diverges`.
    rw [heq]
    exact theta_eq_d_diverges d
  · exact theta_d_summable_lt_of_lt d θ (lt_of_le_of_ne hθ heq)

/--
**The ℤ^d polynomial mixing threshold.** *$d < \theta \Leftrightarrow
\sum_k k^{d-1} \cdot k^{-\theta} < \infty$.* The forward direction is
`theta_d_summable_of_gt` (use the p-series with $p = (d-1) - \theta < -1$); the reverse
is `theta_d_summable_of_lt` (contrapositive: $\theta \le d$ implies divergence by
`theta_eq_d_diverges` at the boundary and `theta_d_summable_lt_of_lt` for $\theta < d$).
At $d = 2$ this recovers the CvM paper's $\theta > 2$ threshold.
-/
theorem theta_d_threshold (d θ : ℝ) :
    d < θ ↔ Summable (fun k : ℕ => (k : ℝ) ^ (d - 1) * (k : ℝ) ^ (-θ)) :=
  ⟨fun h => theta_d_summable_of_gt d θ h,
   fun hsummable => by
     by_contra hle
     exact theta_d_summable_of_lt d θ (le_of_not_gt hle) hsummable⟩


/-! ## The unifying theorem (EVO-A) -/

section LatticeDMixing

open MeasureTheory

variable {Ω : Type*}

/--
**The unifying ℤ^d blocking CLT (EVO-A capstone).** *The ℤ^d generalization of
`LatticeCLT.tendsto_gaussian_of_lattice_mixing`: a centered, uniformly bounded,
α-mixing random field on `Site d` with summable mixing weight
`Σ k^{d-1}·φ(k) < ∞` satisfies the CLT along any site sequence `F n` with exact
normalization `σ_n² = Var(Σ_{F n} X)` and a block-radius sequence `m n`
satisfying the four ℤ^d rate conditions.* This is a direct instantiation of the
dimension-generic Stein blocking engine `tendsto_gaussian_of_blocking`
(`BlockingCLT.lean`), using the ℤ^d geometry (`nearSet_d`, `farSet_d`,
`abs_nearSum_d_le`) and the four rate-condition bounds proved above
(`sum_integral_YT_sq_le_d`, `sum_mix_d_le`, `abs_one_sub_integral_V_le_d`,
`abs_var_V_d_le`) in place of their ℤ² counterparts — the same instantiation
as `tendsto_gaussian_of_lattice_mixing`, with `(2m+1)^{2d}` replacing
`(2m+1)⁴` (h2), `8d·3^{d-1}` replacing `32` (h1a), and the `abs_var_V_d_le`
polynomial replacing `2(6m+3)²+96·tailT` (h1b). At `d = 2` this recovers
`tendsto_gaussian_of_lattice_mixing` (up to the cosmetic difference that the
h1a/h1b constants here are the literal `8·2·3^{2-1}` / `abs_var_V_d_le`
forms rather than their simplified ℤ² values `32`/`2(6m+3)²+96·tailT`). -/
theorem tendsto_gaussian_of_lattice_d_mixing (d : ℕ)
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Site d → Ω → ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hXm : ∀ a, Measurable (X a)) (hXb : ∀ a ω, |X a ω| ≤ C)
    (hXc : ∀ a, ∫ ω, X a ω ∂μ = 0)
    {φ : ℕ → ℝ} (hφ0 : ∀ k, 0 ≤ φ k)
    (hφsum : Summable (fun k : ℕ => (k : ℝ) ^ (d - 1) * φ k))
    (hmix : ∀ (k : ℕ) (P Q : Set (Site d)),
      (∀ p ∈ P, ∀ q ∈ Q, k ≤ distInf_d d p q) →
      @alphaMixCoef Ω m0 μ (fieldSigma X P) (fieldSigma X Q) ≤ φ k)
    (F : ℕ → Finset (Site d)) (σ : ℕ → ℝ) (hσ : ∀ n, 0 < σ n)
    (hvar : ∀ n, ∫ ω, (∑ a ∈ F n, X a ω) ^ 2 ∂μ = σ n ^ 2)
    (m : ℕ → ℕ)
    (hr3 : Tendsto (fun n => ((F n).card : ℝ) * φ (m n + 1) / σ n)
      atTop (𝓝 0))
    (hr2 : Tendsto (fun n => ((F n).card : ℝ) * (2 * m n + 1) ^ (2 * d) / σ n ^ 3)
      atTop (𝓝 0))
    (hr1a : Tendsto (fun n => ((F n).card : ℝ) * tailT_d d φ (m n) / σ n ^ 2)
      atTop (𝓝 0))
    (hr1b : Tendsto (fun n => ((F n).card : ℝ)
        * ((2 * m n + 1) ^ d / σ n ^ 2) ^ 2
        * (2 * ((2 * (3 * m n + 1) + 1) ^ d : ℝ)
            + 4 * (2 * d * 3 ^ (d - 1)) * (3 ^ (d - 1) * tailT_d d φ (m n))))
      atTop (𝓝 0))
    (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : ∀ n, (ν n : Measure ℝ)
      = μ.map (fun ω => ∑ a ∈ F n, X a ω / σ n)) :
    Tendsto ν atTop
      (𝓝 (⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩ :
        ProbabilityMeasure ℝ)) := by
  apply tendsto_gaussian_of_blocking F
    (fun n a ω => X a ω / σ n)
    (fun n a ω => ∑ b ∈ nearSet_d d (F n) (m n) a, X b ω / σ n)
    (fun n a => fieldSigma X {a})
    (fun n a => fieldSigma X ↑(farSet_d d (F n) (m n) a))
    (fun n a => fieldSigma_le X hXm _)
    (fun n a => fieldSigma_le X hXm _)
    (fun n a => (measurable_fieldSigma_apply X (Set.mem_singleton a)).div_const _)
    ?hRloc ?hTm (CY := fun n a => C / σ n)
    (CT := fun n a => (2 * m n + 1) ^ d * C / σ n)
    ?hYb ?hTb ?hCY0 ?hcent (Cmom := 1) ?hmom ν hν ?h1 ?h2 ?h3
  case hRloc =>
    intro n a
    have heq : (fun ω => (∑ b ∈ F n, X b ω / σ n)
        - ∑ b ∈ nearSet_d d (F n) (m n) a, X b ω / σ n)
        = fun ω => (∑ b ∈ farSet_d d (F n) (m n) a, X b ω) / σ n := by
      funext ω
      have hsplit := Finset.sum_filter_add_sum_filter_not (F n)
        (fun b => m n + 1 ≤ distInf_d d a b) (fun b => X b ω / σ n)
      rw [Finset.sum_div]
      rw [farSet_d] at *
      rw [nearSet_d]
      linarith
    rw [heq]
    exact (measurable_fieldSigma_sum X (farSet_d d (F n) (m n) a)
      (le_refl _)).div_const _
  case hTm =>
    intro n a
    exact Finset.measurable_sum _ fun b _ => (hXm b).div_const _
  case hYb =>
    intro n a ω
    rw [abs_div, abs_of_pos (hσ n)]
    exact (div_le_div_iff_of_pos_right (hσ n)).mpr (hXb a ω)
  case hTb =>
    intro n a ω
    exact abs_nearSum_d_le d hXb (F n) (m n) (hσ n) a ω
  case hCY0 =>
    intro n a
    exact div_nonneg hC0 (hσ n).le
  case hcent =>
    intro n a
    rw [integral_div, hXc a, zero_div]
  case hmom =>
    intro n
    have hSb : ∀ ω, |∑ a ∈ F n, X a ω / σ n|
        ≤ (F n).card * (C / σ n) := by
      intro ω
      calc |∑ a ∈ F n, X a ω / σ n|
          ≤ ∑ a ∈ F n, |X a ω / σ n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ F n, C / σ n := by
            apply Finset.sum_le_sum
            intro a _
            rw [abs_div, abs_of_pos (hσ n)]
            exact (div_le_div_iff_of_pos_right (hσ n)).mpr (hXb a ω)
        _ = (F n).card * (C / σ n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hSm : Measurable (fun ω => ∑ a ∈ F n, X a ω / σ n) :=
      Finset.measurable_sum _ fun a _ => (hXm a).div_const _
    have hSi : Integrable (fun ω => ∑ a ∈ F n, X a ω / σ n) μ :=
      Integrable.mono' (integrable_const _) hSm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]
          exact hSb ω)
    have hSsqi : Integrable (fun ω => (∑ a ∈ F n, X a ω / σ n) ^ 2) μ :=
      Integrable.mono' (integrable_const (((F n).card * (C / σ n)) ^ 2))
        (hSm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          apply pow_le_pow_left₀ (abs_nonneg _) (hSb ω))
    have hSsq : ∫ ω, (∑ a ∈ F n, X a ω / σ n) ^ 2 ∂μ = 1 := by
      have hdiv : ∀ ω, (∑ a ∈ F n, X a ω / σ n) ^ 2
          = (∑ a ∈ F n, X a ω) ^ 2 / σ n ^ 2 := by
        intro ω
        rw [← Finset.sum_div, div_pow]
      simp_rw [hdiv]
      rw [integral_div, hvar n]
      exact div_self (pow_ne_zero 2 (hσ n).ne')
    calc ∫ ω, |∑ a ∈ F n, X a ω / σ n| ∂μ
        ≤ ∫ ω, (1 + (∑ a ∈ F n, X a ω / σ n) ^ 2) / 2 ∂μ := by
          apply integral_mono hSi.abs
            (((integrable_const (1:ℝ)).add hSsqi).div_const 2)
          intro ω
          have h := sq_nonneg (|∑ a ∈ F n, X a ω / σ n| - 1)
          have h2 : |∑ a ∈ F n, X a ω / σ n| ^ 2
              = (∑ a ∈ F n, X a ω / σ n) ^ 2 := sq_abs _
          dsimp only [Pi.add_apply]
          nlinarith [abs_nonneg (∑ a ∈ F n, X a ω / σ n)]
      _ = 1 := by
          rw [integral_div, integral_add (integrable_const _) hSsqi,
            integral_const, hSsq]
          simp
  case h2 =>
    apply squeeze_zero
      (g := fun n => ((F n).card : ℝ)
        * (C ^ 3 * (2 * m n + 1) ^ (2 * d)) / σ n ^ 3)
    · intro n
      apply Finset.sum_nonneg
      intro a _
      apply integral_nonneg
      intro ω
      exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
    · intro n
      exact sum_integral_YT_sq_le_d hC0 hXm hXb (F n) (m n) (hσ n)
    · have hfact : ∀ n, ((F n).card : ℝ)
          * (C ^ 3 * (2 * m n + 1) ^ (2 * d)) / σ n ^ 3
          = C ^ 3 * (((F n).card : ℝ) * (2 * m n + 1) ^ (2 * d) / σ n ^ 3) := by
        intro n
        ring
      simp_rw [hfact]
      simpa using hr2.const_mul (C ^ 3)
  case h3 =>
    apply squeeze_zero
      (g := fun n => 16 * C * ((F n).card : ℝ) * φ (m n + 1) / σ n)
    · intro n
      apply Finset.sum_nonneg
      intro a _
      apply mul_nonneg
        (mul_nonneg (by norm_num) (div_nonneg hC0 (hσ n).le))
      exact @alphaMixCoef_nonneg Ω m0 μ inferInstance _ _
    · intro n
      exact sum_mix_d_le hC0 hmix (F n) (m n) (hσ n)
    · have hfact : ∀ n, 16 * C * ((F n).card : ℝ) * φ (m n + 1) / σ n
          = 16 * C * (((F n).card : ℝ) * φ (m n + 1) / σ n) := by
        intro n
        ring
      simp_rw [hfact]
      simpa using hr3.const_mul (16 * C)
  case h1 =>
    set Z : ℕ → Ω → ℝ := fun n ω =>
      1 - ∑ a ∈ F n, (X a ω / σ n)
        * (∑ b ∈ nearSet_d d (F n) (m n) a, X b ω / σ n) with hZ_def
    set Dn : ℕ → ℝ := fun n => (2 * m n + 1) ^ d * C ^ 2 / σ n ^ 2
      with hDn_def
    have hWb : ∀ n a ω, |(X a ω / σ n)
        * (∑ b ∈ nearSet_d d (F n) (m n) a, X b ω / σ n)| ≤ Dn n := by
      intro n a ω
      have h1 : |X a ω / σ n| ≤ C / σ n := by
        rw [abs_div, abs_of_pos (hσ n)]
        exact (div_le_div_iff_of_pos_right (hσ n)).mpr (hXb a ω)
      have h2 := abs_nearSum_d_le d hXb (F n) (m n) (hσ n) a ω
      calc |(X a ω / σ n) * (∑ b ∈ nearSet_d d (F n) (m n) a, X b ω / σ n)|
          = |X a ω / σ n| * |∑ b ∈ nearSet_d d (F n) (m n) a, X b ω / σ n| :=
            abs_mul _ _
        _ ≤ (C / σ n) * ((2 * m n + 1) ^ d * C / σ n) := by
            apply mul_le_mul h1 h2 (abs_nonneg _)
              (div_nonneg hC0 (hσ n).le)
        _ = Dn n := by
            rw [hDn_def]
            field_simp
    have hZb : ∀ n ω, |Z n ω| ≤ 1 + (F n).card * Dn n := by
      intro n ω
      rw [hZ_def]
      calc |1 - ∑ a ∈ F n, (X a ω / σ n)
              * (∑ b ∈ nearSet_d d (F n) (m n) a, X b ω / σ n)|
          ≤ |(1:ℝ)| + |∑ a ∈ F n, (X a ω / σ n)
              * (∑ b ∈ nearSet_d d (F n) (m n) a, X b ω / σ n)| := abs_sub _ _
        _ ≤ 1 + (F n).card * Dn n := by
            rw [abs_one]
            gcongr
            calc |∑ a ∈ F n, (X a ω / σ n)
                  * (∑ b ∈ nearSet_d d (F n) (m n) a, X b ω / σ n)|
                ≤ ∑ a ∈ F n, |(X a ω / σ n)
                  * (∑ b ∈ nearSet_d d (F n) (m n) a, X b ω / σ n)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _a ∈ F n, Dn n :=
                  Finset.sum_le_sum fun a _ => hWb n a ω
              _ = (F n).card * Dn n := by
                  rw [Finset.sum_const, nsmul_eq_mul]
    have hZm : ∀ n, Measurable (Z n) := by
      intro n
      rw [hZ_def]
      apply Measurable.sub measurable_const
      apply Finset.measurable_sum
      intro a _
      exact ((hXm a).div_const _).mul
        (Finset.measurable_sum _ fun b _ => (hXm b).div_const _)
    have hZi : ∀ n, Integrable (Z n) μ := fun n =>
      Integrable.mono' (integrable_const _) (hZm n).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]
          exact hZb n ω)
    have hZsqi : ∀ n, Integrable (fun ω => Z n ω ^ 2) μ := fun n =>
      Integrable.mono' (integrable_const ((1 + (F n).card * Dn n) ^ 2))
        ((hZm n).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_pow]
          apply pow_le_pow_left₀ (abs_nonneg _) (hZb n ω))
    apply SteinGate.tendsto_integral_abs_of_sq Z hZi hZsqi
    apply squeeze_zero
      (g := fun n => (8 * (d : ℝ) * 3 ^ (d - 1) * C ^ 2 * ((F n).card : ℝ)
          * tailT_d d φ (m n) / σ n ^ 2) ^ 2
        + C ^ 4 * (((F n).card : ℝ) * ((2 * m n + 1) ^ d / σ n ^ 2) ^ 2
            * (2 * ((2 * (3 * m n + 1) + 1) ^ d : ℝ)
                + 4 * (2 * (d : ℝ) * 3 ^ (d - 1))
                  * (3 ^ (d - 1) * tailT_d d φ (m n)))))
    · intro n
      exact integral_nonneg fun ω => sq_nonneg _
    · intro n
      set V : Ω → ℝ := fun ω => ∑ a ∈ F n, (X a ω / σ n)
        * (∑ b ∈ nearSet_d d (F n) (m n) a, X b ω / σ n) with hV_def
      have hVm : Measurable V := by
        rw [hV_def]
        apply Finset.measurable_sum
        intro a _
        exact ((hXm a).div_const _).mul
          (Finset.measurable_sum _ fun b _ => (hXm b).div_const _)
      have hVb : ∀ ω, |V ω| ≤ (F n).card * Dn n := by
        intro ω
        rw [hV_def]
        calc |∑ a ∈ F n, (X a ω / σ n)
              * (∑ b ∈ nearSet_d d (F n) (m n) a, X b ω / σ n)|
            ≤ ∑ a ∈ F n, |(X a ω / σ n)
              * (∑ b ∈ nearSet_d d (F n) (m n) a, X b ω / σ n)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a ∈ F n, Dn n := Finset.sum_le_sum fun a _ => hWb n a ω
          _ = (F n).card * Dn n := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hVi : Integrable V μ :=
        Integrable.mono' (integrable_const _) hVm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs]
            exact hVb ω)
      have hVsqi : Integrable (fun ω => V ω ^ 2) μ :=
        Integrable.mono' (integrable_const (((F n).card * Dn n) ^ 2))
          (hVm.pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_pow]
            apply pow_le_pow_left₀ (abs_nonneg _) (hVb ω))
      have hexp : ∫ ω, Z n ω ^ 2 ∂μ
          = (1 - ∫ ω, V ω ∂μ) ^ 2
            + ((∫ ω, V ω ^ 2 ∂μ) - (∫ ω, V ω ∂μ) ^ 2) := by
        have hpt : ∀ ω, Z n ω ^ 2 = 1 - 2 * V ω + V ω ^ 2 := by
          intro ω
          rw [hZ_def, hV_def]
          dsimp only
          ring
        simp_rw [hpt]
        have hI1 : Integrable (fun ω => 1 - 2 * V ω) μ :=
          Integrable.mono' (integrable_const (1 + 2 * ((F n).card * Dn n)))
            (measurable_const.sub (hVm.const_mul 2)).aestronglyMeasurable
            (Filter.Eventually.of_forall fun ω => by
              rw [Real.norm_eq_abs]
              have := hVb ω
              have := abs_le.mp this
              rw [abs_le]
              constructor <;> nlinarith [this.1, this.2])
        rw [integral_add hI1 hVsqi]
        rw [integral_sub (integrable_const _) (hVi.const_mul 2),
          integral_const, integral_const_mul]
        simp only [probReal_univ, smul_eq_mul, one_mul]
        ring
      rw [hexp]
      have hbias := abs_one_sub_integral_V_le_d hC0 hXm hXb hXc hφ0 hφsum
        hmix (F n) (m n) (hσ n) (hvar n)
      have hvarV := abs_var_V_d_le hC0 hXm hXb hφ0 hφsum hmix
        (F n) (m n) (hσ n)
      apply add_le_add
      · rw [← sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        exact hbias
      · calc (∫ ω, V ω ^ 2 ∂μ) - (∫ ω, V ω ∂μ) ^ 2
            ≤ |(∫ ω, V ω ^ 2 ∂μ) - (∫ ω, V ω ∂μ) ^ 2| := le_abs_self _
          _ ≤ ((F n).card : ℝ)
              * ((2 * m n + 1) ^ d * C ^ 2 / σ n ^ 2) ^ 2
              * (2 * ((2 * (3 * m n + 1) + 1) ^ d : ℝ)
                  + 4 * (2 * (d : ℝ) * 3 ^ (d - 1))
                    * (3 ^ (d - 1) * tailT_d d φ (m n))) := hvarV
          _ = C ^ 4 * (((F n).card : ℝ)
              * ((2 * m n + 1) ^ d / σ n ^ 2) ^ 2
              * (2 * ((2 * (3 * m n + 1) + 1) ^ d : ℝ)
                  + 4 * (2 * (d : ℝ) * 3 ^ (d - 1))
                    * (3 ^ (d - 1) * tailT_d d φ (m n)))) := by
              ring
    · have hb2 : Tendsto (fun n => (8 * (d : ℝ) * 3 ^ (d - 1) * C ^ 2
          * ((F n).card : ℝ) * tailT_d d φ (m n) / σ n ^ 2) ^ 2)
          atTop (𝓝 0) := by
        have hb : Tendsto (fun n => 8 * (d : ℝ) * 3 ^ (d - 1) * C ^ 2
            * (((F n).card : ℝ) * tailT_d d φ (m n) / σ n ^ 2))
            atTop (𝓝 0) := by
          simpa using hr1a.const_mul (8 * (d : ℝ) * 3 ^ (d - 1) * C ^ 2)
        have hsq := hb.mul hb
        rw [mul_zero] at hsq
        refine hsq.congr fun n => ?_
        ring
      have hv2 : Tendsto (fun n => C ^ 4
          * (((F n).card : ℝ) * ((2 * m n + 1) ^ d / σ n ^ 2) ^ 2
            * (2 * ((2 * (3 * m n + 1) + 1) ^ d : ℝ)
                + 4 * (2 * (d : ℝ) * 3 ^ (d - 1))
                  * (3 ^ (d - 1) * tailT_d d φ (m n)))))
          atTop (𝓝 0) := by
        simpa using hr1b.const_mul (C ^ 4)
      simpa using hb2.add hv2

end LatticeDMixing

/--
**The exponential-mixing corollary on ℤ^d (the binding exponent $1/(4d+1)$).** *Under
exponential mixing with $|F_n| \to \infty$, the cleanest block-radius schedule is
$m_n \asymp |F_n|^{1/(4d+1)}$ — i.e. there exists a sequence $m$ with $m \to \infty$ and
$m_n^{4d} / |F_n| \to 0$.* The $d = 2$ special case is the $1/9$ exponent, matching the
existing `LatticeCLT.tendsto_gaussian_of_lattice_expDecay`. The exponent $1/(4d+1)$ is
the unique balance that keeps the binding rate condition (R2) $m^{4d}/|F| \to 0$
vanishing. Sketch: with $m_n = \lfloor |F_n|^{1/(4d+1)} \rfloor$, the bound
$m_n \le |F_n|^{1/(4d+1)}$ gives
$m_n^{4d}/|F_n| \le |F_n|^{4d/(4d+1) - 1} = |F_n|^{-1/(4d+1)} \to 0$.
-/
theorem zd_blocking_expDecay_radius
    (d : ℕ) (dpos : 0 < d) (F : ℕ → Finset (Site d))
    (hF : Tendsto (fun n => ((F n).card : ℝ)) atTop atTop) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop
        ∧ Tendsto (fun n => ((m n : ℝ) ^ (4 * d) / ((F n).card : ℝ)))
            atTop (𝓝 0) := by
  -- NOTE: the binding rate condition (R2) is `m^{4d}/|F| → 0` (see the
  -- docstring derivation), so the vanishing quantity is `m^{4d}`, not
  -- `m^{4d+1}`.  With the schedule `m n = ⌊|F n|^{1/(4d+1)}⌋` we have
  -- `m n ≤ |F n|^{1/(4d+1)}`, hence
  --   `m n^{4d}/|F n| ≤ |F n|^{4d/(4d+1) − 1} = |F n|^{−1/(4d+1)} → 0`.
  set q : ℝ := 1 / (4 * d + 1 : ℝ) with hq
  have hq0 : (0 : ℝ) < q := by rw [hq]; positivity
  have hc : Tendsto (fun n => ((F n).card : ℝ) ^ q) atTop atTop :=
    (tendsto_rpow_atTop hq0).comp hF
  refine ⟨fun n => ⌊((F n).card : ℝ) ^ q⌋₊, ?_, ?_⟩
  · -- `m n → ∞`: floor of a sequence tending to `∞`.
    exact tendsto_nat_floor_atTop.comp hc
  · -- `m n^{4d}/|F n| → 0` by squeezing between `0` and `|F n|^{−q}`.
    have hub : Tendsto (fun n => ((F n).card : ℝ) ^ (-q)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hq0).comp hF
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
    · filter_upwards with n
      positivity
    · filter_upwards [hF.eventually_ge_atTop 1] with n hn
      set x : ℝ := ((F n).card : ℝ) with hx
      have hxpos : (0 : ℝ) < x := lt_of_lt_of_le one_pos hn
      have hx0 : (0 : ℝ) ≤ x := hxpos.le
      have hfloor_le : (⌊x ^ q⌋₊ : ℝ) ≤ x ^ q :=
        Nat.floor_le (Real.rpow_nonneg hx0 q)
      have hfloor0 : (0 : ℝ) ≤ (⌊x ^ q⌋₊ : ℝ) := Nat.cast_nonneg _
      calc (⌊x ^ q⌋₊ : ℝ) ^ (4 * d) / x
          ≤ (x ^ q) ^ (4 * d) / x := by
            rw [div_le_div_iff_of_pos_right hxpos]; gcongr
        _ = x ^ (q * (4 * d : ℕ)) / x := by
            rw [← Real.rpow_natCast (x ^ q) (4 * d), ← Real.rpow_mul hx0]
        _ = x ^ (q * (4 * d : ℕ) - 1) := by
            rw [Real.rpow_sub hxpos, Real.rpow_one]
        _ = x ^ (-q) := by
            congr 1
            rw [hq]
            have hp0 : (4 * (d : ℝ) + 1) ≠ 0 := by positivity
            push_cast
            field_simp
            ring


/-! ## The d=2 consistency check -/

/--
**$d = 2$ threshold consistency check.** *At $d = 2$, the threshold lemma
$\texttt{theta\_d\_threshold}$ becomes $\sum_k k \cdot k^{-\theta} < \infty
\Leftrightarrow \theta > 2$ — exactly the CvM paper's $\theta > 2$ condition.* Direct
specialization.
-/
theorem zd_threshold_at_d_two (θ : ℝ) :
    (2 : ℝ) < θ ↔ Summable (fun k : ℕ => (k : ℝ) ^ ((2 : ℝ) - 1) * (k : ℝ) ^ (-θ)) := by
  exact theta_d_threshold (2 : ℝ) θ

/--
**$d = 2$ sphere-bound consistency check.** *The ℤ^d sphere bound
$\texttt{card\_sphere\_d\_le}$ at $d = 2$ gives $2 \cdot 2 \cdot (2k+1)^{1} = 4(2k+1)$,
which dominates the ℤ² optimum $8k$ (since $4(2k+1) = 8k + 4 \ge 8k$ for $k \ge 1$).* The
$d = 2$ specialization therefore *also* proves the ℤ² sphere bound, up to a
multiplicative constant.
-/
theorem card_sphere_d_le_at_d_two (k : ℕ) (_hk : 1 ≤ k) :
    (2 : ℕ) * 2 * (2 * k + 1) ^ (2 - 1) ≥ 8 * k := by
  have hrew : (2 * k + 1) ^ (2 - 1) = 2 * k + 1 := by
    rw [show (2 - 1 : ℕ) = 1 from rfl]
    rw [pow_one]
  rw [hrew]
  have hcast : ((2 : ℕ) * 2 : ℕ) = (4 : ℕ) := by rfl
  rw [hcast]
  omega

end SteinGate
