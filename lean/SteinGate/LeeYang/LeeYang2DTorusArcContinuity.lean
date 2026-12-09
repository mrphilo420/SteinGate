/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# The positive-real-part root count for the `2 × (n+1)` torus

**Why this file exists.** The `2 × (n+1)` torus arc condition reduces to a count: no Lee–Yang
zero has positive real part. `LeeYang2DTorusArcCondition.lean` proves the factorization
`Q_n(ζ) = g_n(ζ) + λ₄(ζ)^(n+1)` and the `n = 1` threshold, but it has no counting functional.
This file supplies the functional and the exact bridge from a zero count to the arc condition.
That is Step 3 of paper #16's Theorem 9.2.

**What this closes.** `posRootCount`, `posRootCount_eq_zero_iff`,
`arcCondition_of_posRootCount_eq_zero`, and the local constancy `posRootCount_eventually_const`
on `(0,1)`, with the one-sided endpoint version `posRootCount_eventually_const_of_le_one` at `1`
and the interval form up to `1`, all via Rouché, and the `ζ = i` evaluation identity
`Q_n(i,a) = i^{n+1}(p_{n+1}(a) + d(a)^{n+1})` in terms of the Newton power sums, identified with
the power sums of the roots of `cubicR a` (`cubicPowerSum_eq_rootPowerSum`). The remaining P1
analysis is the `[a_c* + ε, 1]` passage, the positivity/threshold part of the `ζ = i` evaluation,
and the `a_c*` definition, scoped in
`preprints/16_torus_arc_threshold/notes/P1_formalization_scope.md`. The `[a_c*+ε,1]` passage and
the `a_c*` definition are now closed as `posRootCount_eq_zero_of_gt_acStar` and `acStar`. At the
left endpoint `a = 0` the polynomial degenerates to `1 + X^(2(n+1))`; its positive-root count and
the right-handed local constancy are closed for odd `n`. For even `n` the zeros `±i` sit on the
imaginary axis, which is the genuine obstruction recorded at the end of this file.

**Roadmap.**
- ✔ `posRootCount`
- ✔ `posRootCount_eq_zero_iff`
- ✔ `arcCondition_of_posRootCount_eq_zero`
- ✔ `isingCoeff_torusEdges_eq_pow`, `continuous_isingCoeff_torusEdges` — coefficient continuity
- ✔ `posRootCount_eventually_const` (local constancy on `(0,1)`, scope note M1)
- ✔ `posRootCount_eventually_const_of_le_one` (one-sided at the endpoint `1`)
- ✔ `posRootCount_const_of_forall_re_ne_zero` (interval form up to `1`)
- ✔ `roots_eventually_close_of_mem_Ioo`, `roots_eventually_close_of_mem_Ioc`,
  `roots_eventually_close_both` (scope note M3, on `(0,1]`)
- ✔ `isingPolynomial_eval_I_eq`, `isingPolynomial_eval_I_eq_roots`,
  `cubicPowerSum_eq_rootPowerSum` — the `ζ = i` evaluation (M5, algebraic part)
- ✔ `isingPolynomial_eval_I_ne_zero_of_roots_real` — M5 non-vanishing from real roots
- ✔ `isingPolynomial_eval_I_ne_zero_of_ge_108_125` — unconditional M5 non-vanishing on `[108/125,1)`
- ✔ `cubicDisc_cubicR`, `cubicDisc_pos_of_ge`, `cubic_crit_product` — discriminant and critical values
- ✔ `cubicRReal_splits_of_disc_pos` — positive discriminant gives three real roots
- ✔ `isingPolynomial_eval_I_ne_zero_of_gt_acStar` — the sharp threshold `a_c* < a < 1`
- ✔ `posRootCount_one`, `posRootCount_eq_zero_of_gt_acStar` — the `[a_c*+ε,1]` passage and `a = 1`
- ✔ `isingPolynomial_torusEdges_zero`, `isingPartitionFun_torusEdges_zero` — the `a = 0` evaluation
- ✔ `posRootCount_zero_of_odd`, `posRootCount_zero_of_even`, `posRootCount_zero` — the `a = 0` count
- ✔ `roots_eventually_close_of_mem_Ioi`, `posRootCount_eventually_const_of_Ioi`,
  `posRootCount_eventually_const_zero` — local constancy from the right at `a₀ = 0`
- ✔ `posRootCount_eventually_eq_of_odd` — the `a = 0` count is `n + 1` near `0` for odd `n`
- ⏳ `a₀ = 0` for even `n`: `±i` are zeros on the imaginary axis
  (`roots_torusEdges_zero_I_mem_of_even`), so `hno` fails and no local-constancy claim is made
-/
import SteinGate.LeeYang.LeeYang2DTorusArcCondition
import SteinGate.LeeYang.LeeYangRouche

namespace SteinGate

open Polynomial Filter
open scoped Topology

variable {V : Type*} [DecidableEq V]

/-- The coefficient of a weighted edge list is the weight raised to the number of crossing
edges, when every edge carries the same weight. -/
theorem isingCoeff_map_weight (L : List (V × V)) (a : ℝ) (S : Finset V) :
    isingCoeff (L.map (fun p => (p.1, p.2, a))) S
      = a ^ L.countP (fun p => decide (crosses p.1 p.2 S)) := by
  induction L with
  | nil => simp [isingCoeff]
  | cons p L ih =>
      rw [List.map_cons, isingCoeff_cons, ih]
      by_cases h : crosses p.1 p.2 S
      · simp [h, pow_succ, mul_comm]
      · simp [h]

/-- The endpoint list of the `(m+1)×(n+1)` torus, independent of the coupling. -/
noncomputable def torusEdgeEndpoints (m n : ℕ) :
    List ((Fin (m + 1) × Fin (n + 1)) × (Fin (m + 1) × Fin (n + 1))) :=
  (Finset.univ.toList.map (fun p : Fin (m + 1) × Fin (n + 1) => (p, (p.1, p.2 + 1))))
    ++ (Finset.univ.toList.map (fun p : Fin (m + 1) × Fin (n + 1) => (p, (p.1 + 1, p.2))))

theorem torusEdges_eq_map (m n : ℕ) (a : ℝ) :
    torusEdges m n a =
      (torusEdgeEndpoints m n).map (fun p => (p.1, p.2, a)) := by
  simp [torusEdges, torusEdgeEndpoints, List.map_map]
  rfl

/-- The torus coefficient is a monomial in the coupling. -/
theorem isingCoeff_torusEdges_eq_pow (m n : ℕ) (a : ℝ) (S : Finset (Fin (m + 1) × Fin (n + 1))) :
    isingCoeff (torusEdges m n a) S
      = a ^ (torusEdgeEndpoints m n).countP (fun p => decide (crosses p.1 p.2 S)) := by
  rw [torusEdges_eq_map, isingCoeff_map_weight]

/-- The torus coefficient is continuous in the coupling. -/
theorem continuous_isingCoeff_torusEdges (m n : ℕ)
    (S : Finset (Fin (m + 1) × Fin (n + 1))) :
    Continuous (fun a : ℝ => isingCoeff (torusEdges m n a) S) := by
  simp_rw [isingCoeff_torusEdges_eq_pow]
  fun_prop

/-- **Every coefficient of the torus polynomial is continuous in the coupling.** The coefficient
is a finite sum of `isingCoeff` terms, and each of those is a monomial. -/
theorem continuous_isingPolynomial_coeff_torusEdges (m n k : ℕ) :
    Continuous (fun a : ℝ => (isingPolynomial (torusEdges m n a)).coeff k) := by
  unfold isingPolynomial
  simp only [Polynomial.finsetSum_coeff]
  exact continuous_finsetSum _ (fun S _ => by
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    exact (Complex.continuous_ofReal.comp (continuous_isingCoeff_torusEdges m n S)).mul
      continuous_const)

/-- **Product lower bound.** If `ζ` is at distance at least `ε` from every root of a monic
complex polynomial, then `|p(ζ)| ≥ ε ^ deg p`. -/
theorem pow_natDegree_le_norm_eval_of_far {p : Polynomial ℂ} (hmonic : p.Monic)
    {ζ : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hfar : ∀ r ∈ p.roots, ε ≤ ‖ζ - r‖) :
    ε ^ p.natDegree ≤ ‖p.eval ζ‖ := by
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hprod : p.eval ζ = (p.roots.map (fun r => ζ - r)).prod :=
    hsplit.eval_eq_prod_roots_of_monic hmonic ζ
  rw [hprod, Multiset.prod_eq_prod_toEnumFinset, norm_prod]
  calc ε ^ p.natDegree
      = ∏ _x ∈ (p.roots.map (fun r => ζ - r)).toEnumFinset, ε := by
        rw [Finset.prod_const, Multiset.card_toEnumFinset, Multiset.card_map, ← hsplit.natDegree_eq_card_roots]
    _ ≤ ∏ x ∈ (p.roots.map (fun r => ζ - r)).toEnumFinset, ‖(x.1 : ℂ)‖ := by
        apply Finset.prod_le_prod₀
        · intro x _
          exact hε
        · intro x hx
          obtain ⟨r, hr, hxr⟩ :=
            Multiset.mem_map.mp (Multiset.mem_of_mem_toEnumFinset hx)
          rw [← hxr]
          exact hfar r hr

/-- **Evaluation difference bound.** For two polynomials of degree at most `d`, the difference
of their values at `ζ` is bounded by the coefficient differences times `‖ζ‖ ^ k`. -/
lemma norm_eval_sub_le_sum_coeff {p q : Polynomial ℂ} {ζ : ℂ} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    ‖p.eval ζ - q.eval ζ‖
      ≤ ∑ k ∈ Finset.range (d + 1), ‖p.coeff k - q.coeff k‖ * ‖ζ‖ ^ k := by
  rw [← eval_sub]
  have hdeg : (p - q).natDegree ≤ d := (natDegree_sub_le p q).trans (max_le hp hq)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) ζ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro k _
  rw [coeff_sub, norm_mul, norm_pow]

/-- **The coefficient differences are eventually small.** Every coefficient of the torus
polynomial is continuous in the coupling, so the finite sum of coefficient differences tends to
zero. -/
lemma eventually_sum_coeff_diff_lt (n : ℕ) (a₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ a in 𝓝 a₀,
      ∑ k ∈ Finset.range ((isingPolynomial (torusEdges 1 n a₀)).natDegree + 1),
        ‖(isingPolynomial (torusEdges 1 n a)).coeff k
          - (isingPolynomial (torusEdges 1 n a₀)).coeff k‖ < η := by
  set d := (isingPolynomial (torusEdges 1 n a₀)).natDegree with hd
  have hcont : Continuous (fun a : ℝ =>
      ∑ k ∈ Finset.range (d + 1),
        ‖(isingPolynomial (torusEdges 1 n a)).coeff k
          - (isingPolynomial (torusEdges 1 n a₀)).coeff k‖) := by
    apply continuous_finsetSum
    intro k _
    exact ((continuous_isingPolynomial_coeff_torusEdges 1 n k).sub continuous_const).norm
  have h0 : (∑ k ∈ Finset.range (d + 1),
      ‖(isingPolynomial (torusEdges 1 n a₀)).coeff k
        - (isingPolynomial (torusEdges 1 n a₀)).coeff k‖) = 0 := by simp
  have htend : Tendsto (fun a : ℝ =>
      ∑ k ∈ Finset.range (d + 1),
        ‖(isingPolynomial (torusEdges 1 n a)).coeff k
          - (isingPolynomial (torusEdges 1 n a₀)).coeff k‖) (𝓝 a₀)
      (𝓝 (∑ k ∈ Finset.range (d + 1),
        ‖(isingPolynomial (torusEdges 1 n a₀)).coeff k
          - (isingPolynomial (torusEdges 1 n a₀)).coeff k‖)) := hcont.continuousAt
  have hev := (Metric.tendsto_nhds.mp htend) η hη
  filter_upwards [hev] with a ha
  have hnonneg : 0 ≤ ∑ k ∈ Finset.range (d + 1),
      ‖(isingPolynomial (torusEdges 1 n a)).coeff k
        - (isingPolynomial (torusEdges 1 n a₀)).coeff k‖ :=
    Finset.sum_nonneg fun k _ => norm_nonneg _
  rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg hnonneg] at ha
  exact ha

/-- **Pointwise root closeness.** If `p` is monic, the roots of `q` lie on the unit circle,
the degrees agree, and the coefficient difference is below `ε ^ deg p`, then every root of `q`
is within `ε` of a root of `p`. -/
lemma roots_close_of_monic_of_unit_circle {p q : Polynomial ℂ} (hp : p.Monic)
    (hunit : ∀ ζ ∈ q.roots, ‖ζ‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hdeg : q.natDegree = p.natDegree)
    (hsmall : ∑ k ∈ Finset.range (p.natDegree + 1),
      ‖p.coeff k - q.coeff k‖ < ε ^ p.natDegree) :
    ∀ ζ ∈ q.roots, ∃ ζ0 ∈ p.roots, ‖ζ - ζ0‖ < ε := by
  intro ζ hζ
  by_contra hcon
  push Not at hcon
  have hfar : ∀ r ∈ p.roots, ε ≤ ‖ζ - r‖ := fun r hr => hcon r hr
  have hlow : ε ^ p.natDegree ≤ ‖p.eval ζ‖ :=
    pow_natDegree_le_norm_eval_of_far hp hε.le hfar
  have hζeval : q.eval ζ = 0 := by
    have hroot : q.IsRoot ζ := isRoot_of_mem_roots hζ
    simpa [Polynomial.IsRoot] using hroot
  have hζnorm : ‖ζ‖ = 1 := hunit ζ hζ
  have hdiff := norm_eval_sub_le_sum_coeff (p := p) (q := q) (ζ := ζ)
    (d := p.natDegree) le_rfl (by rw [hdeg])
  have hsum : ∑ k ∈ Finset.range (p.natDegree + 1),
      ‖p.coeff k - q.coeff k‖ * ‖ζ‖ ^ k < ε ^ p.natDegree := by
    simpa [hζnorm] using hsmall
  have hlt : ‖p.eval ζ‖ < ε ^ p.natDegree := by
    calc ‖p.eval ζ‖ = ‖p.eval ζ - q.eval ζ‖ := by rw [hζeval, sub_zero]
      _ ≤ ∑ k ∈ Finset.range (p.natDegree + 1),
            ‖p.coeff k - q.coeff k‖ * ‖ζ‖ ^ k := hdiff
      _ < ε ^ p.natDegree := hsum
  exact not_lt_of_ge hlow hlt

/-- **Roots move continuously in the coupling on `(0,1)`.** Every root of `Q_n(·,a)` is within
`ε` of a root of `Q_n(·,a₀)` for `a` close to `a₀`. The proof uses the unit-circle bound
(`torusEdges_roots_norm`), the product lower bound, and coefficient continuity. -/
theorem roots_eventually_close_of_mem_Ioo (n : ℕ) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 a₀, ∀ ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots,
      ∃ ζ₀ ∈ (isingPolynomial (torusEdges 1 n a₀)).roots, ‖ζ - ζ₀‖ < ε := by
  set Q : ℝ → Polynomial ℂ := fun a => isingPolynomial (torusEdges 1 n a) with hQ
  set d := (Q a₀).natDegree with hd
  have hdeg (a : ℝ) : (Q a).natDegree = d := by
    rw [hd, hQ, isingPolynomial_natDegree, isingPolynomial_natDegree]
  have hεd : 0 < ε ^ d := pow_pos hε d
  have hsmall := eventually_sum_coeff_diff_lt n a₀ hεd
  have hI : ∀ᶠ a in 𝓝 a₀, a ∈ Set.Ioo 0 1 := Ioo_mem_nhds ha₀ ha₁
  filter_upwards [hsmall, hI] with a hsum ha
  intro ζ hζ
  by_contra hcon
  push Not at hcon
  have hfar : ∀ r ∈ (Q a₀).roots, ε ≤ ‖ζ - r‖ := fun r hr => hcon r hr
  have hmonic : (Q a₀).Monic := isingPolynomial_monic _
  have hlow : ε ^ d ≤ ‖(Q a₀).eval ζ‖ :=
    pow_natDegree_le_norm_eval_of_far hmonic hε.le hfar
  have hζnorm : ‖ζ‖ = 1 :=
    torusEdges_roots_norm 1 n a ha.1.le ha.2.le hζ
  have hζeval : (Q a).eval ζ = 0 := by
    have hroot : (Q a).IsRoot ζ := isRoot_of_mem_roots hζ
    simpa [Polynomial.IsRoot] using hroot
  have hdiff := norm_eval_sub_le_sum_coeff (p := Q a₀) (q := Q a) (ζ := ζ) (d := d)
    (by rw [hdeg]) (by rw [hdeg])
  have hsum' : ∑ k ∈ Finset.range (d + 1),
      ‖(Q a).coeff k - (Q a₀).coeff k‖ * ‖ζ‖ ^ k < ε ^ d := by
    simpa [hζnorm] using hsum
  have hsum'' : ∑ k ∈ Finset.range (d + 1),
      ‖(Q a₀).coeff k - (Q a).coeff k‖ * ‖ζ‖ ^ k < ε ^ d := by
    simpa [norm_sub_rev] using hsum'
  have hlt : ‖(Q a₀).eval ζ‖ < ε ^ d := by
    calc ‖(Q a₀).eval ζ‖ = ‖(Q a₀).eval ζ - (Q a).eval ζ‖ := by rw [hζeval, sub_zero]
      _ ≤ ∑ k ∈ Finset.range (d + 1),
            ‖(Q a₀).coeff k - (Q a).coeff k‖ * ‖ζ‖ ^ k := hdiff
      _ < ε ^ d := hsum''
  exact not_lt_of_ge hlow hlt

set_option maxHeartbeats 1000000 in
/-- **Roots move continuously from the left.** The one-sided version of
`roots_eventually_close_of_mem_Ioo`, valid up to `a₀ = 1`. -/
theorem roots_eventually_close_of_mem_Ioc (n : ℕ) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[Set.Iic a₀] a₀, ∀ ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots,
      ∃ ζ₀ ∈ (isingPolynomial (torusEdges 1 n a₀)).roots, ‖ζ - ζ₀‖ < ε := by
  set Q : ℝ → Polynomial ℂ := fun a => isingPolynomial (torusEdges 1 n a) with hQ
  set d := (Q a₀).natDegree with hd
  have hdeg (a : ℝ) : (Q a).natDegree = d := by
    rw [hd, hQ, isingPolynomial_natDegree, isingPolynomial_natDegree]
  have hεd : 0 < ε ^ d := pow_pos hε d
  have hsmall := eventually_sum_coeff_diff_lt n a₀ hεd
  have hI : ∀ᶠ a in 𝓝[Set.Iic a₀] a₀, a ∈ Set.Ioc 0 1 := by
    have hIoi : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Iic a₀] a₀ :=
      nhdsWithin_le_nhds (Ioi_mem_nhds ha₀)
    filter_upwards [self_mem_nhdsWithin, hIoi] with a ha_le ha_pos
    exact ⟨ha_pos, ha_le.trans ha₁⟩
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, hI] with a hsum ha
  intro ζ hζ
  by_contra hcon
  push Not at hcon
  have hfar : ∀ r ∈ (Q a₀).roots, ε ≤ ‖ζ - r‖ := fun r hr => hcon r hr
  have hmonic : (Q a₀).Monic := isingPolynomial_monic _
  have hlow : ε ^ d ≤ ‖(Q a₀).eval ζ‖ :=
    pow_natDegree_le_norm_eval_of_far hmonic hε.le hfar
  have hζnorm : ‖ζ‖ = 1 :=
    torusEdges_roots_norm 1 n a ha.1.le ha.2 hζ
  have hζeval : (Q a).eval ζ = 0 := by
    have hroot : (Q a).IsRoot ζ := isRoot_of_mem_roots hζ
    simpa [Polynomial.IsRoot] using hroot
  have hdiff := norm_eval_sub_le_sum_coeff (p := Q a₀) (q := Q a) (ζ := ζ) (d := d)
    (by rw [hdeg]) (by rw [hdeg])
  have hsum' : ∑ k ∈ Finset.range (d + 1),
      ‖(Q a).coeff k - (Q a₀).coeff k‖ * ‖ζ‖ ^ k < ε ^ d := by
    simpa [hζnorm] using hsum
  have hsum'' : ∑ k ∈ Finset.range (d + 1),
      ‖(Q a₀).coeff k - (Q a).coeff k‖ * ‖ζ‖ ^ k < ε ^ d := by
    simpa [norm_sub_rev] using hsum'
  have hlt : ‖(Q a₀).eval ζ‖ < ε ^ d := by
    calc ‖(Q a₀).eval ζ‖ = ‖(Q a₀).eval ζ - (Q a).eval ζ‖ := by rw [hζeval, sub_zero]
      _ ≤ ∑ k ∈ Finset.range (d + 1),
            ‖(Q a₀).coeff k - (Q a).coeff k‖ * ‖ζ‖ ^ k := hdiff
      _ < ε ^ d := hsum''
  exact not_lt_of_ge hlow hlt

/-- **Positive gap from the imaginary axis.** If no zero of `Q_n(·,a₀)` lies on `Re = 0`, then
every zero keeps a positive distance from it. The roots form a finite set, so the minimum of
`|Re ζ|` is attained and positive. -/
lemma exists_pos_re_gap (n : ℕ) {a₀ : ℝ}
    (hno : ∀ ζ ∈ (isingPolynomial (torusEdges 1 n a₀)).roots, ζ.re ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ ζ ∈ (isingPolynomial (torusEdges 1 n a₀)).roots, δ ≤ |ζ.re| := by
  set Q := isingPolynomial (torusEdges 1 n a₀) with hQ
  have hsplit : Q.Splits := IsAlgClosed.splits Q
  have hcard : Q.roots.card = Q.natDegree := hsplit.natDegree_eq_card_roots.symm
  have hdeg : 0 < Q.natDegree := by
    rw [hQ, isingPolynomial_natDegree]
    exact Fintype.card_pos
  have hne : Q.roots.toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hzero : Q.roots = 0 := Multiset.toFinset_eq_empty.mp h
    have hcard0 : Q.roots.card = 0 := by rw [hzero]; simp
    omega
  obtain ⟨ζ0, hζ0, hmin⟩ :=
    Finset.exists_min_image Q.roots.toFinset (fun ζ : ℂ => |ζ.re|) hne
  refine ⟨|ζ0.re|, ?_, ?_⟩
  · exact abs_pos.mpr (hno ζ0 (Multiset.mem_toFinset.mp hζ0))
  · intro ζ hζ
    exact hmin ζ (Multiset.mem_toFinset.mpr hζ)

/-- **Two-sided root closeness on `(0,1)`.** Every zero of each polynomial is near a zero of
the other once the couplings are close. -/
lemma roots_eventually_close_both (n : ℕ) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 a₀,
      (∀ ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots,
        ∃ ζ₀ ∈ (isingPolynomial (torusEdges 1 n a₀)).roots, ‖ζ - ζ₀‖ < ε) ∧
      (∀ ζ₀ ∈ (isingPolynomial (torusEdges 1 n a₀)).roots,
        ∃ ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots, ‖ζ₀ - ζ‖ < ε) := by
  set d := (isingPolynomial (torusEdges 1 n a₀)).natDegree with hd
  have hdeg (a : ℝ) : (isingPolynomial (torusEdges 1 n a)).natDegree = d := by
    rw [hd, isingPolynomial_natDegree, isingPolynomial_natDegree]
  have hεd : 0 < ε ^ d := pow_pos hε d
  have hsmall := eventually_sum_coeff_diff_lt n a₀ hεd
  have hI : ∀ᶠ a in 𝓝 a₀, a ∈ Set.Ioo 0 1 := Ioo_mem_nhds ha₀ ha₁
  have h1 := roots_eventually_close_of_mem_Ioo n ha₀ ha₁ hε
  filter_upwards [hsmall, hI, h1] with a hsum ha h1a
  refine ⟨h1a, ?_⟩
  refine roots_close_of_monic_of_unit_circle
    (p := isingPolynomial (torusEdges 1 n a)) (q := isingPolynomial (torusEdges 1 n a₀))
    (isingPolynomial_monic _) ?_ hε ?_ ?_
  · intro ζ hζ
    exact torusEdges_roots_norm 1 n a₀ ha₀.le ha₁.le hζ
  · rw [hdeg a₀, hdeg a]
  · simpa [hdeg a, hdeg a₀] using hsum

/-- **The real cubic of the `ζ = i` reduction**: `R_a(y) = y³ − T y² + S y − D`, over `ℂ`. -/
noncomputable def cubicR (a : ℝ) : Polynomial ℂ :=
  X ^ 3 - C ((a : ℂ) ^ 2 * (1 + (a : ℂ) ^ 2)) * X ^ 2 +
    C (1 - (a : ℂ) ^ 4) * X - C ((a : ℂ) ^ 2 * (1 - (a : ℂ) ^ 2) ^ 3)

/-- **The `ζ = i` evaluation identity**: the characteristic polynomial at `i y` is `−i R_a(y)`. -/
lemma charpoly_torusT_sym_eval_I_mul (a : ℝ) (y : ℂ) :
    (torusT_sym_charPoly a Complex.I).eval (Complex.I * y)
      = -Complex.I * (cubicR a).eval y := by
  simp [torusT_sym_charPoly_eq, torusT_symTr, torusT_symS2, torusT_symDet, cubicR,
    Complex.I_sq]
  simp only [mul_pow, Complex.I_sq, Complex.I_pow_three]
  ring

/-- **Root correspondence at `ζ = i`**: `y` is a root of `R_a` exactly when `i y` is a root of
the characteristic polynomial. -/
lemma cubicR_eval_eq_zero_iff (a : ℝ) (y : ℂ) :
    (cubicR a).eval y = 0 ↔ (torusT_sym_charPoly a Complex.I).eval (Complex.I * y) = 0 := by
  rw [charpoly_torusT_sym_eval_I_mul, mul_eq_zero, neg_eq_zero]
  simp [Complex.I_ne_zero]

/-- The `X²` coefficient `T = a²(1+a²)` of the real cubic `R_a`. -/
noncomputable def cubicT (a : ℝ) : ℝ := a ^ 2 * (1 + a ^ 2)
/-- The `X` coefficient `S = 1 - a⁴` of `R_a`. -/
noncomputable def cubicS (a : ℝ) : ℝ := 1 - a ^ 4
/-- The constant coefficient `D = a²(1-a²)³` of `R_a`. -/
noncomputable def cubicD (a : ℝ) : ℝ := a ^ 2 * (1 - a ^ 2) ^ 3

/-- **Newton power sums of the roots of `R_a`.** Defined by `p₀ = 3`, `p₁ = T`,
`p₂ = T² - 2S`, and `p_{k+3} = T p_{k+2} - S p_{k+1} + D p_k`. -/
noncomputable def cubicPowerSum (a : ℝ) : ℕ → ℂ
  | 0 => 3
  | 1 => (cubicT a : ℂ)
  | 2 => (cubicT a : ℂ) ^ 2 - 2 * (cubicS a : ℂ)
  | k + 3 => (cubicT a : ℂ) * cubicPowerSum a (k + 2)
      - (cubicS a : ℂ) * cubicPowerSum a (k + 1)
      + (cubicD a : ℂ) * cubicPowerSum a k

/-- The zeroth trace is the dimension. -/
lemma torusT_symTrace_zero_I (a : ℝ) : torusT_symTrace a Complex.I 0 = 3 := by
  simp [torusT_symTrace]

/-- The first trace is `iT`. -/
lemma torusT_symTrace_one_I (a : ℝ) :
    torusT_symTrace a Complex.I 1 = Complex.I * (cubicT a : ℂ) := by
  simp [torusT_symTrace, torusT_sym, Matrix.trace, Fin.sum_univ_three, cubicT]
  ring

/-- The second trace is `i²(T² - 2S)`. -/
lemma torusT_symTrace_two_I (a : ℝ) :
    torusT_symTrace a Complex.I 2 = -(cubicT a : ℂ) ^ 2 + 2 * (cubicS a : ℂ) := by
  simp [torusT_symTrace, pow_two, torusT_sym, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_three, cubicT, cubicS]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `tr(i) = iT`. -/
lemma torusT_symTr_I (a : ℝ) :
    torusT_symTr a Complex.I = Complex.I * (cubicT a : ℂ) := by
  simp [torusT_symTr, cubicT]
  ring

/-- `s₂(i) = -S`. -/
lemma torusT_symS2_I (a : ℝ) :
    torusT_symS2 a Complex.I = -(cubicS a : ℂ) := by
  simp [torusT_symS2, cubicS]

/-- `det(i) = -iD`. -/
lemma torusT_symDet_I (a : ℝ) :
    torusT_symDet a Complex.I = -Complex.I * (cubicD a : ℂ) := by
  simp [torusT_symDet, cubicD]
  ring

set_option maxHeartbeats 1000000 in
/-- **The trace is `i^k` times the Newton power sum.** -/
lemma torusT_symTrace_I_eq_pow_mul_powerSum (a : ℝ) (k : ℕ) :
    torusT_symTrace a Complex.I k = Complex.I ^ k * cubicPowerSum a k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | j
    · simp [cubicPowerSum, torusT_symTrace_zero_I]
    · simp [cubicPowerSum, torusT_symTrace_one_I]
    · rw [show cubicPowerSum a 2 = (cubicT a : ℂ) ^ 2 - 2 * (cubicS a : ℂ) from rfl]
      rw [torusT_symTrace_two_I a, Complex.I_sq]
      ring
    · rw [torusT_symTrace_recurrence]
      rw [ih (j + 2) (by omega), ih (j + 1) (by omega), ih j (by omega)]
      rw [torusT_symTr_I, torusT_symS2_I, torusT_symDet_I]
      simp only [cubicPowerSum]
      rw [show j + 3 = j + 2 + 1 by omega, pow_succ]
      rw [show j + 1 = j + 1 by rfl, pow_succ]
      ring_nf
      rw [Complex.I_pow_three]
      ring

/-- The antisymmetric eigenvalue factor `d = a²(1-a²)` at `ζ = i`. -/
noncomputable def cubicLittleD (a : ℝ) : ℝ := a ^ 2 * (1 - a ^ 2)

set_option maxHeartbeats 1000000 in
/-- **The `ζ = i` evaluation.** `Q_n(i,a) = i^{n+1}(p_{n+1}(a) + d(a)^{n+1})`. -/
lemma isingPolynomial_eval_I_eq (n : ℕ) (a : ℝ) :
    (isingPolynomial (torusEdges 1 n a)).eval Complex.I
      = Complex.I ^ (n + 1) *
        (cubicPowerSum a (n + 1) + (cubicLittleD a : ℂ) ^ (n + 1)) := by
  rw [isingPolynomial_eval, isingPartitionFun_torusEdges_2xn_eq]
  rw [torusT_symTrace_I_eq_pow_mul_powerSum]
  have hd : torusT_antisymEigen a Complex.I = Complex.I * (cubicLittleD a : ℂ) := by
    simp [torusT_antisymEigen, cubicLittleD]
    ring
  rw [hd, mul_pow]
  ring

/-- **The real cubic is monic.** -/
lemma cubicR_monic (a : ℝ) : (cubicR a).Monic := by
  unfold cubicR
  monicity!

/-- **The real cubic has degree three.** -/
lemma cubicR_natDegree (a : ℝ) : (cubicR a).natDegree = 3 := by
  unfold cubicR
  compute_degree!

/-- The real cubic splits over `ℂ`. -/
lemma cubicR_splits (a : ℝ) : (cubicR a).Splits := IsAlgClosed.splits _

/-- **The real cubic with its named real coefficients.** -/
lemma cubicR_eq (a : ℝ) :
    cubicR a = X ^ 3 - C (cubicT a : ℂ) * X ^ 2 + C (cubicS a : ℂ) * X -
      C (cubicD a : ℂ) := by
  unfold cubicR cubicT cubicS cubicD
  push_cast
  ring

/-- The `X²` coefficient is `-T`. -/
lemma cubicR_coeff_two (a : ℝ) : (cubicR a).coeff 2 = -(cubicT a : ℂ) := by
  rw [cubicR_eq]
  simp

/-- The `X` coefficient is `S`. -/
lemma cubicR_coeff_one (a : ℝ) : (cubicR a).coeff 1 = (cubicS a : ℂ) := by
  rw [cubicR_eq]
  simp

/-- The constant coefficient is `-D`. -/
lemma cubicR_coeff_zero (a : ℝ) : (cubicR a).coeff 0 = -(cubicD a : ℂ) := by
  rw [cubicR_eq]
  simp

/-- **Vieta: the first elementary symmetric function is `T`.** -/
lemma cubicR_esymm_one (a : ℝ) : (cubicR a).roots.esymm 1 = (cubicT a : ℂ) := by
  have h := Polynomial.coeff_eq_esymm_roots_of_splits (cubicR_splits a) (k := 2) (by
    rw [cubicR_natDegree]; norm_num)
  rw [cubicR_natDegree, cubicR_monic] at h
  rw [cubicR_coeff_two] at h
  norm_num at h
  linear_combination -h

/-- **Vieta: the second elementary symmetric function is `S`.** -/
lemma cubicR_esymm_two (a : ℝ) : (cubicR a).roots.esymm 2 = (cubicS a : ℂ) := by
  have h := Polynomial.coeff_eq_esymm_roots_of_splits (cubicR_splits a) (k := 1) (by
    rw [cubicR_natDegree]; norm_num)
  rw [cubicR_natDegree, cubicR_monic] at h
  rw [cubicR_coeff_one] at h
  norm_num at h
  exact h.symm

/-- **Vieta: the third elementary symmetric function is `D`.** -/
lemma cubicR_esymm_three (a : ℝ) : (cubicR a).roots.esymm 3 = (cubicD a : ℂ) := by
  have h := Polynomial.coeff_eq_esymm_roots_of_splits (cubicR_splits a) (k := 0) (by
    rw [cubicR_natDegree]; norm_num)
  rw [cubicR_natDegree, cubicR_monic] at h
  rw [cubicR_coeff_zero] at h
  norm_num at h
  linear_combination -h


/-- **The power sums of the roots of `R_a`.** -/
noncomputable def cubicRootPowerSum (a : ℝ) (k : ℕ) : ℂ :=
  ((cubicR a).roots.map (fun y => y ^ k)).sum

/-- **The cubic equation for a root of `R_a`.** -/
lemma cubicR_root_eq (a : ℝ) (y : ℂ) (hy : y ∈ (cubicR a).roots) :
    y ^ 3 = (cubicT a : ℂ) * y ^ 2 - (cubicS a : ℂ) * y + (cubicD a : ℂ) := by
  have hroot : (cubicR a).eval y = 0 := by
    have := Polynomial.isRoot_of_mem_roots hy
    simpa [Polynomial.IsRoot] using this
  simp [cubicR, cubicT, cubicS, cubicD] at hroot ⊢
  linear_combination hroot

/-- The zeroth root power sum is the number of roots. -/
lemma cubicRootPowerSum_zero (a : ℝ) : cubicRootPowerSum a 0 = 3 := by
  obtain ⟨y1, y2, y3, hroots⟩ := Multiset.card_eq_three.mp (by
    rw [← (cubicR_splits a).natDegree_eq_card_roots, cubicR_natDegree])
  simp [cubicRootPowerSum, hroots]
  norm_num

/-- The first root power sum is `T`. -/
lemma cubicRootPowerSum_one (a : ℝ) :
    cubicRootPowerSum a 1 = (cubicT a : ℂ) := by
  obtain ⟨y1, y2, y3, hroots⟩ := Multiset.card_eq_three.mp (by
    rw [← (cubicR_splits a).natDegree_eq_card_roots, cubicR_natDegree])
  have h := cubicR_esymm_one a
  rw [hroots] at h
  simp [Multiset.esymm, Multiset.powersetCard_one, Multiset.powersetCard_cons,
    Multiset.prod_singleton] at h
  simp [cubicRootPowerSum, hroots]
  linear_combination h

/-- The second root power sum is `T² - 2S`. -/
lemma cubicRootPowerSum_two (a : ℝ) :
    cubicRootPowerSum a 2 = (cubicT a : ℂ) ^ 2 - 2 * (cubicS a : ℂ) := by
  obtain ⟨y1, y2, y3, hroots⟩ := Multiset.card_eq_three.mp (by
    rw [← (cubicR_splits a).natDegree_eq_card_roots, cubicR_natDegree])
  have hT : y1 + y2 + y3 = (cubicT a : ℂ) := by
    have h := cubicR_esymm_one a
    rw [hroots] at h
    simp [Multiset.esymm, Multiset.powersetCard_one, Multiset.powersetCard_cons,
      Multiset.prod_singleton] at h
    linear_combination h
  have hS : y1 * y2 + y1 * y3 + y2 * y3 = (cubicS a : ℂ) := by
    have h := cubicR_esymm_two a
    rw [hroots] at h
    simp [Multiset.esymm, Multiset.powersetCard_one, Multiset.powersetCard_cons,
      Multiset.prod_singleton] at h
    linear_combination h
  simp [cubicRootPowerSum, hroots]
  linear_combination -2 * hS + (y1 + y2 + y3 + cubicT a) * hT

/-- **The root power sums satisfy Newton's recurrence.** -/
lemma cubicRootPowerSum_recurrence (a : ℝ) (k : ℕ) :
    cubicRootPowerSum a (k + 3) =
      (cubicT a : ℂ) * cubicRootPowerSum a (k + 2)
        - (cubicS a : ℂ) * cubicRootPowerSum a (k + 1)
        + (cubicD a : ℂ) * cubicRootPowerSum a k := by
  obtain ⟨y1, y2, y3, hroots⟩ := Multiset.card_eq_three.mp (by
    rw [← (cubicR_splits a).natDegree_eq_card_roots, cubicR_natDegree])
  have h1 := cubicR_root_eq a y1 (by rw [hroots]; simp)
  have h2 := cubicR_root_eq a y2 (by rw [hroots]; simp)
  have h3 := cubicR_root_eq a y3 (by rw [hroots]; simp)
  have h1' : y1 ^ (k + 3) = (cubicT a : ℂ) * y1 ^ (k + 2)
      - (cubicS a : ℂ) * y1 ^ (k + 1) + (cubicD a : ℂ) * y1 ^ k := by
    calc y1 ^ (k + 3) = y1 ^ 3 * y1 ^ k := by ring
      _ = _ := by rw [h1]; ring
  have h2' : y2 ^ (k + 3) = (cubicT a : ℂ) * y2 ^ (k + 2)
      - (cubicS a : ℂ) * y2 ^ (k + 1) + (cubicD a : ℂ) * y2 ^ k := by
    calc y2 ^ (k + 3) = y2 ^ 3 * y2 ^ k := by ring
      _ = _ := by rw [h2]; ring
  have h3' : y3 ^ (k + 3) = (cubicT a : ℂ) * y3 ^ (k + 2)
      - (cubicS a : ℂ) * y3 ^ (k + 1) + (cubicD a : ℂ) * y3 ^ k := by
    calc y3 ^ (k + 3) = y3 ^ 3 * y3 ^ k := by ring
      _ = _ := by rw [h3]; ring
  simp [cubicRootPowerSum, hroots]
  linear_combination h1' + h2' + h3'

/-- **`cubicPowerSum` is the root power sum.** -/
lemma cubicPowerSum_eq_rootPowerSum (a : ℝ) (k : ℕ) :
    cubicPowerSum a k = cubicRootPowerSum a k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | j
    · rw [cubicRootPowerSum_zero]; rfl
    · rw [cubicRootPowerSum_one]; rfl
    · rw [cubicRootPowerSum_two]; rfl
    · rw [cubicRootPowerSum_recurrence]
      change cubicPowerSum a (j + 3) =
        (cubicT a : ℂ) * cubicRootPowerSum a (j + 2)
          - (cubicS a : ℂ) * cubicRootPowerSum a (j + 1)
          + (cubicD a : ℂ) * cubicRootPowerSum a j
      rw [← ih (j + 2) (by omega), ← ih (j + 1) (by omega), ← ih j (by omega)]
      rfl

/-- **The `ζ = i` evaluation in root-power-sum form.** -/
lemma isingPolynomial_eval_I_eq_roots (n : ℕ) (a : ℝ) :
    (isingPolynomial (torusEdges 1 n a)).eval Complex.I
      = Complex.I ^ (n + 1) *
        (cubicRootPowerSum a (n + 1) + (cubicLittleD a : ℂ) ^ (n + 1)) := by
  rw [isingPolynomial_eval_I_eq, cubicPowerSum_eq_rootPowerSum]


/-- A power of a complex number with zero imaginary part has zero imaginary part. -/
lemma complex_pow_im_eq_zero {z : ℂ} (hz : z.im = 0) (k : ℕ) : (z ^ k).im = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Complex.mul_im, ih, hz]; simp

/-- For a complex number with zero imaginary part, the real part of a power is the power
of the real part. -/
lemma complex_pow_re_of_im_zero {z : ℂ} (hz : z.im = 0) (k : ℕ) :
    (z ^ k).re = z.re ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Complex.mul_re, ih, hz]; ring

/-- **The root power sum is real.** -/
lemma cubicRootPowerSum_im_zero {a : ℝ}
    (hpos : ∀ y ∈ (cubicR a).roots, y.im = 0) (k : ℕ) :
    (cubicRootPowerSum a k).im = 0 := by
  obtain ⟨y1, y2, y3, hroots⟩ := Multiset.card_eq_three.mp (by
    rw [← (cubicR_splits a).natDegree_eq_card_roots, cubicR_natDegree])
  have h1 : y1.im = 0 := hpos y1 (by rw [hroots]; simp)
  have h2 : y2.im = 0 := hpos y2 (by rw [hroots]; simp)
  have h3 : y3.im = 0 := hpos y3 (by rw [hroots]; simp)
  unfold cubicRootPowerSum
  rw [hroots]
  simp [Multiset.map_cons, Multiset.sum_cons,
    complex_pow_im_eq_zero h1 k, complex_pow_im_eq_zero h2 k, complex_pow_im_eq_zero h3 k]

/-- **The root power sum is positive when every root is a positive real.** -/
lemma cubicRootPowerSum_re_pos {a : ℝ}
    (hpos : ∀ y ∈ (cubicR a).roots, 0 < y.re ∧ y.im = 0) (k : ℕ) :
    0 < (cubicRootPowerSum a k).re := by
  obtain ⟨y1, y2, y3, hroots⟩ := Multiset.card_eq_three.mp (by
    rw [← (cubicR_splits a).natDegree_eq_card_roots, cubicR_natDegree])
  have h1 := hpos y1 (by rw [hroots]; simp)
  have h2 := hpos y2 (by rw [hroots]; simp)
  have h3 := hpos y3 (by rw [hroots]; simp)
  unfold cubicRootPowerSum
  rw [hroots]
  simp [Multiset.map_cons, Multiset.sum_cons,
    complex_pow_re_of_im_zero h1.2 k, complex_pow_re_of_im_zero h2.2 k,
    complex_pow_re_of_im_zero h3.2 k]
  nlinarith [pow_pos h1.1 k, pow_pos h2.1 k, pow_pos h3.1 k]

/-- `d(a) = a²(1-a²) > 0` on `(0,1)`. -/
lemma cubicLittleD_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < cubicLittleD a := by
  unfold cubicLittleD
  have h1 : 0 < a ^ 2 := by positivity
  have h2 : a ^ 2 < 1 := by nlinarith
  nlinarith

/-- **The M5 factor has positive real part.** -/
lemma cubicRootPowerSum_add_littleD_re_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hpos : ∀ y ∈ (cubicR a).roots, 0 < y.re ∧ y.im = 0) (n : ℕ) :
    0 < (cubicRootPowerSum a (n + 1) + (cubicLittleD a : ℂ) ^ (n + 1)).re := by
  rw [Complex.add_re]
  have h1 : 0 < (cubicRootPowerSum a (n + 1)).re :=
    cubicRootPowerSum_re_pos hpos (n + 1)
  have h2 : 0 < ((cubicLittleD a : ℂ) ^ (n + 1)).re := by
    rw [complex_pow_re_of_im_zero (by simp) (n + 1)]
    exact pow_pos (cubicLittleD_pos ha0 ha1) (n + 1)
  linarith

/-- **The M5 factor is nonzero.** -/
lemma cubicRootPowerSum_add_littleD_ne_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hpos : ∀ y ∈ (cubicR a).roots, 0 < y.re ∧ y.im = 0) (n : ℕ) :
    cubicRootPowerSum a (n + 1) + (cubicLittleD a : ℂ) ^ (n + 1) ≠ 0 := by
  intro h
  have hp := cubicRootPowerSum_add_littleD_re_pos ha0 ha1 hpos n
  rw [h, Complex.zero_re] at hp
  exact lt_irrefl (0 : ℝ) hp

/-- **M5 non-vanishing, conditional on positive real roots.** If every root of `R_a` is a
positive real, then `Q_n(i,a) ≠ 0`. -/
theorem isingPolynomial_eval_I_ne_zero_of_roots_pos (n : ℕ) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hpos : ∀ y ∈ (cubicR a).roots, 0 < y.re ∧ y.im = 0) :
    (isingPolynomial (torusEdges 1 n a)).eval Complex.I ≠ 0 := by
  rw [isingPolynomial_eval_I_eq_roots]
  exact mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
    (cubicRootPowerSum_add_littleD_ne_zero ha0 ha1 hpos n)

/-- **Three reals with positive sum, pairwise sum and product are positive.** -/
lemma three_pos_of_sum_pairwise_prod_pos {x y z : ℝ}
    (hsum : 0 < x + y + z) (hpair : 0 < x*y + x*z + y*z) (hprod : 0 < x*y*z) :
    0 < x ∧ 0 < y ∧ 0 < z := by
  have hx0 : x ≠ 0 := by intro h; rw [h] at hprod; linarith
  have hy0 : y ≠ 0 := by intro h; rw [h] at hprod; linarith
  have hz0 : z ≠ 0 := by intro h; rw [h] at hprod; linarith
  have hx : 0 < x := by
    by_contra h
    have hxneg : x < 0 := lt_of_le_of_ne (le_of_not_gt h) hx0
    have hyz : y * z < 0 := by
      have h' : y * z = (x*y*z) / x := by field_simp [hx0]
      rw [h']
      exact div_neg_of_pos_of_neg hprod hxneg
    rcases mul_neg_iff.mp hyz with ⟨hy, hz⟩ | ⟨hy, hz⟩
    · nlinarith [sq_nonneg (-x - -y), sq_nonneg (-x - -z), sq_nonneg (-y - -z)]
    · nlinarith [sq_nonneg (-x - -y), sq_nonneg (-x - -z), sq_nonneg (-y - -z)]
  have hy : 0 < y := by
    by_contra h
    have hyneg : y < 0 := lt_of_le_of_ne (le_of_not_gt h) hy0
    have hxz : x * z < 0 := by
      have h' : x * z = (x*y*z) / y := by field_simp [hy0]
      rw [h']
      exact div_neg_of_pos_of_neg hprod hyneg
    rcases mul_neg_iff.mp hxz with ⟨hx', hz⟩ | ⟨hx', hz⟩
    · nlinarith [sq_nonneg (-x - -y), sq_nonneg (-x - -z), sq_nonneg (-y - -z)]
    · nlinarith [sq_nonneg (-x - -y), sq_nonneg (-x - -z), sq_nonneg (-y - -z)]
  have hz : 0 < z := by
    by_contra h
    have hzneg : z < 0 := lt_of_le_of_ne (le_of_not_gt h) hz0
    have hxy : x * y < 0 := by
      have h' : x * y = (x*y*z) / z := by field_simp [hz0]
      rw [h']
      exact div_neg_of_pos_of_neg hprod hzneg
    rcases mul_neg_iff.mp hxy with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · nlinarith [sq_nonneg (-x - -y), sq_nonneg (-x - -z), sq_nonneg (-y - -z)]
    · nlinarith [sq_nonneg (-x - -y), sq_nonneg (-x - -z), sq_nonneg (-y - -z)]
  exact ⟨hx, hy, hz⟩

/-- `T = a²(1+a²) > 0` for `a > 0`. -/
lemma cubicT_pos {a : ℝ} (ha0 : 0 < a) : 0 < cubicT a := by
  unfold cubicT
  positivity

/-- `S = 1 - a⁴ > 0` on `(0,1)`. -/
lemma cubicS_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < cubicS a := by
  unfold cubicS
  have h2 : a ^ 2 < 1 := by
    have h : 0 < (1 - a) * (1 + a) := mul_pos (by linarith) (by linarith)
    nlinarith
  have h4 : a ^ 4 < 1 := by
    have h : 0 < (1 - a ^ 2) * (1 + a ^ 2) := mul_pos (by linarith) (by positivity)
    nlinarith
  linarith

/-- `D = a²(1-a²)³ > 0` on `(0,1)`. -/
lemma cubicD_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < cubicD a := by
  unfold cubicD
  have h1 : 0 < a^2 := by positivity
  have h2 : a^2 < 1 := by nlinarith
  have h3 : 0 < 1 - a^2 := by linarith
  positivity

set_option maxHeartbeats 1000000 in
/-- **Real roots of `R_a` are positive on `(0,1)`.** Vieta gives positive sum, pairwise sum
and product; `three_pos_of_sum_pairwise_prod_pos` upgrades this to positivity. -/
lemma cubicR_roots_pos_of_roots_real {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hreal : ∀ y ∈ (cubicR a).roots, y.im = 0) :
    ∀ y ∈ (cubicR a).roots, 0 < y.re ∧ y.im = 0 := by
  obtain ⟨y1, y2, y3, hroots⟩ := Multiset.card_eq_three.mp (by
    rw [← (cubicR_splits a).natDegree_eq_card_roots, cubicR_natDegree])
  have h1 : y1.im = 0 := hreal y1 (by rw [hroots]; simp)
  have h2 : y2.im = 0 := hreal y2 (by rw [hroots]; simp)
  have h3 : y3.im = 0 := hreal y3 (by rw [hroots]; simp)
  have hsumC : y1 + y2 + y3 = (cubicT a : ℂ) := by
    have h := cubicR_esymm_one a
    rw [hroots] at h
    simp [Multiset.esymm, Multiset.powersetCard_one, Multiset.powersetCard_cons,
      Multiset.prod_singleton] at h
    linear_combination h
  have hpairC : y1 * y2 + y1 * y3 + y2 * y3 = (cubicS a : ℂ) := by
    have h := cubicR_esymm_two a
    rw [hroots] at h
    simp [Multiset.esymm, Multiset.powersetCard_one, Multiset.powersetCard_cons,
      Multiset.prod_singleton] at h
    linear_combination h
  have hprodC : y1 * y2 * y3 = (cubicD a : ℂ) := by
    have h := cubicR_esymm_three a
    rw [hroots] at h
    simp [Multiset.esymm, Multiset.powersetCard_one, Multiset.powersetCard_cons,
      Multiset.prod_singleton] at h
    linear_combination h
  have hsum : y1.re + y2.re + y3.re = cubicT a := by
    have := congrArg Complex.re hsumC
    simpa [Complex.add_re, h1, h2, h3] using this
  have hpair : y1.re * y2.re + y1.re * y3.re + y2.re * y3.re = cubicS a := by
    have := congrArg Complex.re hpairC
    simpa [Complex.add_re, Complex.mul_re, h1, h2, h3] using this
  have hprod : y1.re * y2.re * y3.re = cubicD a := by
    have := congrArg Complex.re hprodC
    simpa [Complex.mul_re, h1, h2, h3] using this
  have hpos := three_pos_of_sum_pairwise_prod_pos
    (x := y1.re) (y := y2.re) (z := y3.re)
    (by rw [hsum]; exact cubicT_pos ha0)
    (by rw [hpair]; exact cubicS_pos ha0 ha1)
    (by rw [hprod]; exact cubicD_pos ha0 ha1)
  intro y hy
  rw [hroots] at hy
  simp at hy
  rcases hy with rfl | rfl | rfl
  · exact ⟨hpos.1, h1⟩
  · exact ⟨hpos.2.1, h2⟩
  · exact ⟨hpos.2.2, h3⟩

/-- **M5 non-vanishing from real roots.** If every root of `R_a` is real and `0 < a < 1`,
then `Q_n(i,a) ≠ 0`. -/
theorem isingPolynomial_eval_I_ne_zero_of_roots_real (n : ℕ) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hreal : ∀ y ∈ (cubicR a).roots, y.im = 0) :
    (isingPolynomial (torusEdges 1 n a)).eval Complex.I ≠ 0 :=
  isingPolynomial_eval_I_ne_zero_of_roots_pos n ha0 ha1
    (cubicR_roots_pos_of_roots_real ha0 ha1 hreal)

/-- The real cubic `y³ - T y² + S y - D` as a function of `y`. -/
noncomputable def cubicRealFun (a : ℝ) : ℝ → ℝ :=
  fun y => y^3 - cubicT a * y^2 + cubicS a * y - cubicD a

/-- Continuity of the real cubic. -/
lemma cubicRealFun_continuous (a : ℝ) : Continuous (cubicRealFun a) := by
  unfold cubicRealFun
  fun_prop

/-- **Sign certificate for `R_a(S/T)`.** -/
lemma cubic_G1 (a : ℝ) : cubicS a ^ 3 - cubicD a * cubicT a ^ 3 =
    (a - 1)^4 * (a + 1)^4 * (a^2 + 1)^4 * (a^4 + 1) := by
  unfold cubicT cubicS cubicD
  ring

/-- **Sign certificate for `R_a(T/2)`.** -/
lemma cubic_G2 (a : ℝ) : cubicT a ^ 3 + 8 * cubicD a - 4 * cubicS a * cubicT a =
    a^2 * (a^10 + 3*a^8 - a^6 + 29*a^4 - 28*a^2 + 4) := by
  unfold cubicT cubicS cubicD
  ring

/-- **Sign certificate for `R_a(T)`.** -/
lemma cubic_G3 (a : ℝ) : cubicS a * cubicT a - cubicD a = 4 * a^4 * (1 - a^2) := by
  unfold cubicT cubicS cubicD
  ring

/-- **Ordering certificate: `2S < T²`.** -/
lemma cubic_G4 (a : ℝ) : cubicT a ^ 2 - 2 * cubicS a =
    (a^2 + 1) * (a^6 + a^4 + 2*a^2 - 2) := by
  unfold cubicT cubicS
  ring

/-- The degree-10 factor is positive for `a ≥ 108/125`. -/
lemma H2_pos {a : ℝ} (ha : (108:ℝ)/125 ≤ a) :
    0 < a^10 + 3*a^8 - a^6 + 29*a^4 - 28*a^2 + 4 := by
  have hu : 0 ≤ a - 108/125 := by linarith
  have h : a^10 + 3*a^8 - a^6 + 29*a^4 - 28*a^2 + 4 =
      5560894086949732324/931322574615478515625
      + (51934983037242764256/1490116119384765625)*(a - 108/125)
      + (1698120116393481844/11920928955078125)*(a - 108/125)^2
      + (20155068617020848/95367431640625)*(a - 108/125)^3
      + (169513084954273/762939453125)*(a - 108/125)^4
      + (6851247628536/30517578125)*(a - 108/125)^5
      + (8727025507/48828125)*(a - 108/125)^6
      + (38333088/390625)*(a - 108/125)^7
      + (114351/3125)*(a - 108/125)^8
      + (216/25)*(a - 108/125)^9
      + (a - 108/125)^10 := by
    ring
  rw [h]
  positivity

/-- The ordering factor is positive for `a ≥ 108/125`. -/
lemma G4_pos {a : ℝ} (ha : (108:ℝ)/125 ≤ a) :
    0 < (a^2+1)*(a^6+a^4+2*a^2-2) := by
  have hu : 0 ≤ a - 108/125 := by linarith
  have h : (a^2+1)*(a^6+a^4+2*a^2-2) =
      48535022644037566/59604644775390625
      + (7816612059023616/476837158203125)*(a - 108/125)
      + (159463213542432/3814697265625)*(a - 108/125)^2
      + (1926549973008/30517578125)*(a - 108/125)^3
      + (3144668919/48828125)*(a - 108/125)^4
      + (90793872/1953125)*(a - 108/125)^5
      + (357842/15625)*(a - 108/125)^6
      + (864/125)*(a - 108/125)^7
      + (a - 108/125)^8 := by
    ring
  rw [h]
  positivity

/-- `R_a(0) = -D`. -/
lemma cubicRealFun_zero (a : ℝ) : cubicRealFun a 0 = -cubicD a := by
  simp [cubicRealFun]

/-- `R_a(S/T)` in terms of the sign certificate. -/
lemma cubicRealFun_ST {a : ℝ} (ha : 0 < a) :
    cubicRealFun a (cubicS a / cubicT a) =
      (cubicS a ^ 3 - cubicD a * cubicT a ^ 3) / cubicT a ^ 3 := by
  have hT : cubicT a ≠ 0 := ne_of_gt (cubicT_pos ha)
  unfold cubicRealFun
  field_simp [hT]
  ring

/-- `R_a(T/2)` in terms of the sign certificate. -/
lemma cubicRealFun_half {a : ℝ} :
    cubicRealFun a (cubicT a / 2) =
      -(cubicT a ^ 3 + 8 * cubicD a - 4 * cubicS a * cubicT a) / 8 := by
  unfold cubicRealFun
  ring

/-- `R_a(T) = ST - D`. -/
lemma cubicRealFun_T {a : ℝ} :
    cubicRealFun a (cubicT a) = cubicS a * cubicT a - cubicD a := by
  unfold cubicRealFun
  ring

/-- `R_a(0) < 0`. -/
lemma cubicRealFun_zero_neg {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    cubicRealFun a 0 < 0 := by
  rw [cubicRealFun_zero]
  linarith [cubicD_pos ha0 ha1]

/-- `R_a(S/T) > 0`. -/
lemma cubicRealFun_ST_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < cubicRealFun a (cubicS a / cubicT a) := by
  rw [cubicRealFun_ST ha0, cubic_G1]
  have hT : 0 < cubicT a := cubicT_pos ha0
  have h1 : 0 < (a - 1)^4 := by
    have hne : a - 1 ≠ 0 := by linarith
    have h2 : 0 < (a - 1)^2 := sq_pos_of_ne_zero hne
    nlinarith [sq_pos_of_ne_zero hne]
  have h2 : 0 < (a + 1)^4 := by positivity
  have h3 : 0 < (a^2 + 1)^4 := by positivity
  have h4 : 0 < a^4 + 1 := by positivity
  exact div_pos (mul_pos (mul_pos (mul_pos h1 h2) h3) h4) (pow_pos hT 3)

/-- `R_a(T/2) < 0` for `a ≥ 108/125`. -/
lemma cubicRealFun_half_neg {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ha7 : (108:ℝ)/125 ≤ a) :
    cubicRealFun a (cubicT a / 2) < 0 := by
  rw [cubicRealFun_half, cubic_G2]
  have h2 : 0 < a^2 := by positivity
  have hH : 0 < a^10 + 3*a^8 - a^6 + 29*a^4 - 28*a^2 + 4 := H2_pos ha7
  have : 0 < a^2 * (a^10 + 3*a^8 - a^6 + 29*a^4 - 28*a^2 + 4) := mul_pos h2 hH
  linarith

/-- `R_a(T) > 0`. -/
lemma cubicRealFun_T_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < cubicRealFun a (cubicT a) := by
  rw [cubicRealFun_T, cubic_G3]
  have h : 0 < 1 - a^2 := by nlinarith
  positivity
/-- **The real cubic `R_a` over `ℝ`.** -/
noncomputable def cubicRReal (a : ℝ) : Polynomial ℝ :=
  X ^ 3 - C (cubicT a) * X ^ 2 + C (cubicS a) * X - C (cubicD a)

/-- The real cubic is monic. -/
lemma cubicRReal_monic (a : ℝ) : (cubicRReal a).Monic := by
  unfold cubicRReal
  monicity!

/-- The real cubic has degree three. -/
lemma cubicRReal_natDegree (a : ℝ) : (cubicRReal a).natDegree = 3 := by
  unfold cubicRReal
  compute_degree!

/-- `cubicR a` is the complexification of `cubicRReal a`. -/
lemma cubicR_eq_map (a : ℝ) :
    cubicR a = (cubicRReal a).map (algebraMap ℝ ℂ) := by
  rw [cubicR_eq]
  unfold cubicRReal
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, Complex.coe_algebraMap]

/-- Evaluation of the real cubic. -/
lemma cubicRReal_eval (a y : ℝ) :
    (cubicRReal a).eval y = cubicRealFun a y := by
  simp [cubicRReal, cubicRealFun]

set_option maxHeartbeats 2000000 in
/-- **For `a ≥ 108/125`, every complex root of `R_a` is real.** The signs of `R_a` at
`0`, `S/T`, `T/2` and `T` give three distinct real roots by the intermediate value theorem. -/
lemma cubicR_roots_im_zero_of_ge {a : ℝ} (ha7 : (108:ℝ)/125 ≤ a) (ha1 : a < 1) :
    ∀ y ∈ (cubicR a).roots, y.im = 0 := by
  have ha_pos : 0 < a := by linarith
  have hT : 0 < cubicT a := cubicT_pos ha_pos
  have hS : 0 < cubicS a := cubicS_pos ha_pos ha1
  have hST_pos : 0 < cubicS a / cubicT a := div_pos hS hT
  have hT2 : 2 * cubicS a < cubicT a ^ 2 := by
    have h := G4_pos ha7
    rw [← cubic_G4] at h
    linarith
  have hST_lt : cubicS a / cubicT a < cubicT a / 2 := by
    rw [div_lt_iff₀ hT]
    nlinarith
  have hhalf_lt : cubicT a / 2 < cubicT a := by linarith
  obtain ⟨r1, hr1, hfr1⟩ := intermediate_value_Ioo hST_pos.le
    (cubicRealFun_continuous a).continuousOn
    (show (0:ℝ) ∈ Set.Ioo (cubicRealFun a 0) (cubicRealFun a (cubicS a / cubicT a)) from
      ⟨cubicRealFun_zero_neg ha_pos ha1, cubicRealFun_ST_pos ha_pos ha1⟩)
  obtain ⟨r2, hr2, hfr2⟩ := intermediate_value_Ioo' hST_lt.le
    (cubicRealFun_continuous a).continuousOn
    (show (0:ℝ) ∈ Set.Ioo (cubicRealFun a (cubicT a / 2))
        (cubicRealFun a (cubicS a / cubicT a)) from
      ⟨cubicRealFun_half_neg ha_pos ha1 ha7, cubicRealFun_ST_pos ha_pos ha1⟩)
  obtain ⟨r3, hr3, hfr3⟩ := intermediate_value_Ioo hhalf_lt.le
    (cubicRealFun_continuous a).continuousOn
    (show (0:ℝ) ∈ Set.Ioo (cubicRealFun a (cubicT a / 2)) (cubicRealFun a (cubicT a)) from
      ⟨cubicRealFun_half_neg ha_pos ha1 ha7, cubicRealFun_T_pos ha_pos ha1⟩)
  have hr12 : r1 < r2 := lt_trans hr1.2 hr2.1
  have hr23 : r2 < r3 := lt_trans hr2.2 hr3.1
  have hr13 : r1 < r3 := lt_trans hr12 hr23
  have hroot1 : (cubicRReal a).IsRoot r1 := by
    rw [Polynomial.IsRoot, cubicRReal_eval]
    exact hfr1
  have hroot2 : (cubicRReal a).IsRoot r2 := by
    rw [Polynomial.IsRoot, cubicRReal_eval]
    exact hfr2
  have hroot3 : (cubicRReal a).IsRoot r3 := by
    rw [Polynomial.IsRoot, cubicRReal_eval]
    exact hfr3
  let r : Fin 3 → ℝ := ![r1, r2, r3]
  have hinj : Function.Injective r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [r, hr12, hr23, hr13]
  have hdvd_fin : (∏ i : Fin 3, (X - C (r i))) ∣ cubicRReal a := by
    apply Fintype.prod_dvd_of_coprime
    · exact pairwise_coprime_X_sub_C (s := r) hinj
    · intro i
      fin_cases i
      · simpa [r] using Polynomial.dvd_iff_isRoot.mpr hroot1
      · simpa [r] using Polynomial.dvd_iff_isRoot.mpr hroot2
      · simpa [r] using Polynomial.dvd_iff_isRoot.mpr hroot3
  have hdvd : (({r1, r2, r3} : Multiset ℝ).map (fun x => X - C x)).prod ∣ cubicRReal a := by
    simpa [Fin.prod_univ_three, r, mul_assoc] using hdvd_fin
  have hle : ({r1, r2, r3} : Multiset ℝ) ≤ (cubicRReal a).roots :=
    (Multiset.prod_X_sub_C_dvd_iff_le_roots (cubicRReal_monic a).ne_zero _).mp hdvd
  have hcard_le : (cubicRReal a).roots.card ≤ 3 := by
    have h := Polynomial.card_roots' (cubicRReal a)
    rwa [cubicRReal_natDegree] at h
  have hcard_ge : 3 ≤ (cubicRReal a).roots.card := by
    have h := Multiset.card_le_card hle
    simpa using h
  have hcard : (cubicRReal a).roots.card = 3 := le_antisymm hcard_le hcard_ge
  have hsplit : (cubicRReal a).Splits := by
    rw [Polynomial.splits_iff_card_roots, cubicRReal_natDegree]
    exact hcard
  have hmap : (cubicR a).roots = (cubicRReal a).roots.map (algebraMap ℝ ℂ) := by
    rw [cubicR_eq_map]
    exact hsplit.roots_map_of_injective (algebraMap ℝ ℂ).injective
  intro y hy
  rw [hmap, Multiset.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  simp

/-- **M5 non-vanishing for `a ∈ [108/125, 1)`.** -/
theorem isingPolynomial_eval_I_ne_zero_of_ge_108_125 (n : ℕ) {a : ℝ}
    (ha7 : (108:ℝ)/125 ≤ a) (ha1 : a < 1) :
    (isingPolynomial (torusEdges 1 n a)).eval Complex.I ≠ 0 :=
  isingPolynomial_eval_I_ne_zero_of_roots_real n (by linarith) ha1
    (cubicR_roots_im_zero_of_ge ha7 ha1)

/-- The discriminant `18TSD - 4T³D + T²S² - 4S³ - 27D²` of the cubic
`y³ - T y² + S y - D`. -/
noncomputable def cubicDisc (T S D : ℝ) : ℝ :=
  18*T*S*D - 4*T^3*D + T^2*S^2 - 4*S^3 - 27*D^2

/-- The octic factor `P(x) = x⁸ + 2x⁷ - 2x⁶ + 26x⁵ - 48x⁴ + 30x³ - 2x² - 2x - 1`
of the cubic discriminant at `T = T(a)`, `S = S(a)`, `D = D(a)`. -/
noncomputable def cubicOctic (x : ℝ) : ℝ :=
  x^8 + 2*x^7 - 2*x^6 + 26*x^5 - 48*x^4 + 30*x^3 - 2*x^2 - 2*x - 1

/-- **The discriminant factorization.** `disc R_a = 4(a²-1)² P(a²)`. -/
lemma cubicDisc_cubicR (a : ℝ) :
    cubicDisc (cubicT a) (cubicS a) (cubicD a) =
      4 * (a^2 - 1)^2 * cubicOctic (a^2) := by
  unfold cubicDisc cubicOctic cubicT cubicS cubicD
  ring

/-- **The octic factor is positive for `x ≥ 3731/5000`.** -/
lemma cubicOctic_pos_of_ge {x : ℝ} (hx : (3731:ℝ)/5000 ≤ x) :
    0 < cubicOctic x := by
  have hu : 0 ≤ x - 3731/5000 := by linarith
  have h : cubicOctic x =
      186344439927037413407753041/390625000000000000000000000000
      + (61818393199488528822900761/9765625000000000000000000)*(x - 3731/5000)
      + (70599665199526528218667/3906250000000000000000)*(x - 3731/5000)^2
      + (19351687459148217307/390625000000000000)*(x - 3731/5000)^3
      + (5193073418777247/62500000000000)*(x - 3731/5000)^4
      + (995305044487/15625000000)*(x - 3731/5000)^5
      + (150235027/6250000)*(x - 3731/5000)^6
      + (4981/625)*(x - 3731/5000)^7
      + (x - 3731/5000)^8 := by
    unfold cubicOctic
    ring
  rw [h]
  positivity

/-- **The cubic discriminant is positive on `[108/125,1)`.** -/
lemma cubicDisc_pos_of_ge {a : ℝ} (ha7 : (108:ℝ)/125 ≤ a) (ha1 : a < 1) :
    0 < cubicDisc (cubicT a) (cubicS a) (cubicD a) := by
  rw [cubicDisc_cubicR]
  have ha0 : 0 < a := by linarith
  have h1 : 0 < a^2 := by positivity
  have h2 : a^2 < 1 := by nlinarith
  have h3 : (3731:ℝ)/5000 ≤ a^2 := by nlinarith
  have h4 : 0 < cubicOctic (a^2) := cubicOctic_pos_of_ge h3
  have h5 : 0 < (a^2 - 1)^2 := by
    have hne : a^2 - 1 ≠ 0 := by linarith
    positivity
  positivity

/-- The larger critical point `(T + √(T² - 3S))/3` of `y³ - T y² + S y - D`. -/
noncomputable def cubicCritPlus (T S : ℝ) : ℝ := (T + Real.sqrt (T^2 - 3*S))/3
/-- The smaller critical point `(T - √(T² - 3S))/3` of `y³ - T y² + S y - D`. -/
noncomputable def cubicCritMinus (T S : ℝ) : ℝ := (T - Real.sqrt (T^2 - 3*S))/3

/-- **The product of the critical values is `-disc/27`.** -/
lemma cubic_crit_product {T S D : ℝ} (h : 0 ≤ T^2 - 3*S) :
    (cubicCritPlus T S^3 - T*cubicCritPlus T S^2 + S*cubicCritPlus T S - D) *
    (cubicCritMinus T S^3 - T*cubicCritMinus T S^2 + S*cubicCritMinus T S - D)
    = -cubicDisc T S D / 27 := by
  unfold cubicCritPlus cubicCritMinus cubicDisc
  set s : ℝ := Real.sqrt (T^2 - 3*S) with hsdef
  have hs : s^2 = T^2 - 3*S := by rw [hsdef, Real.sq_sqrt h]
  have h3 : s^3 = s * (T^2 - 3*S) := by
    calc s^3 = s^2 * s := by ring
      _ = (T^2 - 3*S) * s := by rw [hs]
      _ = s * (T^2 - 3*S) := by ring
  have h4 : s^4 = (T^2 - 3*S)^2 := by
    calc s^4 = s^2 * s^2 := by ring
      _ = (T^2 - 3*S)^2 := by rw [hs]; ring
  have h5 : s^5 = (T^2 - 3*S)^2 * s := by
    calc s^5 = s^4 * s := by ring
      _ = (T^2 - 3*S)^2 * s := by rw [h4]
  have h6 : s^6 = (T^2 - 3*S)^3 := by
    calc s^6 = s^4 * s^2 := by ring
      _ = (T^2 - 3*S)^3 := by rw [h4, hs]; ring
  ring_nf
  simp only [hs, h3, h4, h5, h6]
  ring

/-- **The critical points are ordered.** -/
lemma cubicCritMinus_lt_plus {T S : ℝ} (h : 0 < T^2 - 3*S) :
    cubicCritMinus T S < cubicCritPlus T S := by
  unfold cubicCritMinus cubicCritPlus
  have hs : 0 < Real.sqrt (T^2 - 3*S) := Real.sqrt_pos.mpr h
  rw [div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 3)]
  linarith

/-- The smaller critical point is positive when `T,S > 0`. -/
lemma cubicCritMinus_pos {T S : ℝ} (hT : 0 < T) (hS : 0 < S) :
    0 < cubicCritMinus T S := by
  unfold cubicCritMinus
  have hs : Real.sqrt (T^2 - 3*S) < T := by
    rw [Real.sqrt_lt' hT]; nlinarith
  rw [div_pos_iff]; left; constructor <;> linarith

/-- The larger critical point is below `T+1`. -/
lemma cubicCritPlus_lt_T_add_one {T S : ℝ} (hT : 0 < T) (hS : 0 < S) :
    cubicCritPlus T S < T + 1 := by
  unfold cubicCritPlus
  have hs : Real.sqrt (T^2 - 3*S) < T := by
    rw [Real.sqrt_lt' hT]; nlinarith
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 3)]
  linarith

/-- **The critical values differ by `4√(T²-3S)(T²-3S)/27`.** -/
lemma cubicCrit_value_gap {T S D : ℝ} (h : 0 < T^2 - 3*S) :
    (cubicCritMinus T S)^3 - T*(cubicCritMinus T S)^2 + S*cubicCritMinus T S - D
      - ((cubicCritPlus T S)^3 - T*(cubicCritPlus T S)^2 + S*cubicCritPlus T S - D)
      = 4 * Real.sqrt (T^2 - 3*S) * (T^2 - 3*S) / 27 := by
  unfold cubicCritMinus cubicCritPlus
  set s : ℝ := Real.sqrt (T^2 - 3*S) with hsdef
  have hs : s^2 = T^2 - 3*S := by rw [hsdef, Real.sq_sqrt h.le]
  have h3 : s^3 = s * (T^2 - 3*S) := by
    calc s^3 = s^2 * s := by ring
      _ = (T^2 - 3*S) * s := by rw [hs]
      _ = s * (T^2 - 3*S) := by ring
  ring_nf; rw [h3]; ring

/-- The local maximum dominates the local minimum. -/
lemma cubicRealFun_crit_gap_pos {a : ℝ} (h : 0 < cubicT a^2 - 3*cubicS a) :
    cubicRealFun a (cubicCritPlus (cubicT a) (cubicS a)) <
      cubicRealFun a (cubicCritMinus (cubicT a) (cubicS a)) := by
  have hgap := cubicCrit_value_gap (T := cubicT a) (S := cubicS a) (D := cubicD a) h
  have hs : 0 < Real.sqrt (cubicT a^2 - 3*cubicS a) := Real.sqrt_pos.mpr h
  have hdiff : 0 < cubicRealFun a (cubicCritMinus (cubicT a) (cubicS a)) -
      cubicRealFun a (cubicCritPlus (cubicT a) (cubicS a)) := by
    rw [show cubicRealFun a (cubicCritMinus (cubicT a) (cubicS a)) -
        cubicRealFun a (cubicCritPlus (cubicT a) (cubicS a)) =
        4 * Real.sqrt (cubicT a^2 - 3*cubicS a) * (cubicT a^2 - 3*cubicS a) / 27 from hgap]
    positivity
  linarith

/-- `f(-1) < 0`. -/
lemma cubicRealFun_neg_one_neg {a : ℝ} (hT : 0 < cubicT a) (hS : 0 < cubicS a)
    (hD : 0 < cubicD a) : cubicRealFun a (-1) < 0 := by
  unfold cubicRealFun; nlinarith

/-- `f(T+1) > 0` when `D < S`. -/
lemma cubicRealFun_T_add_one_pos {a : ℝ} (hT : 0 < cubicT a) (hS : 0 < cubicS a)
    (hD : 0 < cubicD a) (hDS : cubicD a < cubicS a) :
    0 < cubicRealFun a (cubicT a + 1) := by
  unfold cubicRealFun
  nlinarith [mul_pos hS (show (0:ℝ) < cubicT a + 1 by linarith)]

set_option maxHeartbeats 2000000 in
/-- **Positive discriminant gives three real roots.** If `T,S,D > 0`, `D < S`,
`T² - 3S > 0` and the discriminant is positive, then the real cubic splits over `ℝ`; the critical
values have opposite signs and the intermediate value theorem gives roots in `(-1,y_-)`, `(y_-,y_+)`
and `(y_+,T+1)`. -/
lemma cubicRReal_splits_of_disc_pos {a : ℝ}
    (hT : 0 < cubicT a) (hS : 0 < cubicS a) (hD : 0 < cubicD a)
    (hDS : cubicD a < cubicS a) (h3S : 0 < cubicT a^2 - 3*cubicS a)
    (hdisc : 0 < cubicDisc (cubicT a) (cubicS a) (cubicD a)) :
    (cubicRReal a).Splits := by
  have hgap := cubicRealFun_crit_gap_pos h3S
  have hprod : cubicRealFun a (cubicCritMinus (cubicT a) (cubicS a)) *
      cubicRealFun a (cubicCritPlus (cubicT a) (cubicS a)) < 0 := by
    have hpc := cubic_crit_product (T := cubicT a) (S := cubicS a) (D := cubicD a) h3S.le
    have hpc' : cubicRealFun a (cubicCritMinus (cubicT a) (cubicS a)) *
        cubicRealFun a (cubicCritPlus (cubicT a) (cubicS a)) =
        -cubicDisc (cubicT a) (cubicS a) (cubicD a) / 27 := by
      rw [mul_comm]
      simpa [cubicRealFun] using hpc
    rw [hpc']
    linarith
  have hplus_neg : cubicRealFun a (cubicCritPlus (cubicT a) (cubicS a)) < 0 := by
    by_contra h
    have hplus_nonneg : 0 ≤ cubicRealFun a (cubicCritPlus (cubicT a) (cubicS a)) := le_of_not_gt h
    have hminus_pos : 0 < cubicRealFun a (cubicCritMinus (cubicT a) (cubicS a)) :=
      lt_of_le_of_lt hplus_nonneg hgap
    have : 0 ≤ cubicRealFun a (cubicCritMinus (cubicT a) (cubicS a)) *
        cubicRealFun a (cubicCritPlus (cubicT a) (cubicS a)) :=
      mul_nonneg hminus_pos.le hplus_nonneg
    linarith
  have hminus_pos : 0 < cubicRealFun a (cubicCritMinus (cubicT a) (cubicS a)) := by
    by_contra h
    have hminus_nonpos : cubicRealFun a (cubicCritMinus (cubicT a) (cubicS a)) ≤ 0 :=
      le_of_not_gt h
    have : 0 ≤ cubicRealFun a (cubicCritMinus (cubicT a) (cubicS a)) *
        cubicRealFun a (cubicCritPlus (cubicT a) (cubicS a)) :=
      mul_nonneg_of_nonpos_of_nonpos hminus_nonpos hplus_neg.le
    linarith
  have hy_lt : cubicCritMinus (cubicT a) (cubicS a) < cubicCritPlus (cubicT a) (cubicS a) :=
    cubicCritMinus_lt_plus h3S
  have hy_minus_pos : 0 < cubicCritMinus (cubicT a) (cubicS a) :=
    cubicCritMinus_pos hT hS
  have hy_plus_lt : cubicCritPlus (cubicT a) (cubicS a) < cubicT a + 1 :=
    cubicCritPlus_lt_T_add_one hT hS
  obtain ⟨r1, hr1, hfr1⟩ := intermediate_value_Ioo (show (-1:ℝ) ≤ cubicCritMinus (cubicT a) (cubicS a) by linarith)
    (cubicRealFun_continuous a).continuousOn
    (show (0:ℝ) ∈ Set.Ioo (cubicRealFun a (-1)) (cubicRealFun a (cubicCritMinus (cubicT a) (cubicS a))) from
      ⟨cubicRealFun_neg_one_neg hT hS hD, hminus_pos⟩)
  obtain ⟨r2, hr2, hfr2⟩ := intermediate_value_Ioo' hy_lt.le
    (cubicRealFun_continuous a).continuousOn
    (show (0:ℝ) ∈ Set.Ioo (cubicRealFun a (cubicCritPlus (cubicT a) (cubicS a)))
        (cubicRealFun a (cubicCritMinus (cubicT a) (cubicS a))) from
      ⟨hplus_neg, hminus_pos⟩)
  obtain ⟨r3, hr3, hfr3⟩ := intermediate_value_Ioo hy_plus_lt.le
    (cubicRealFun_continuous a).continuousOn
    (show (0:ℝ) ∈ Set.Ioo (cubicRealFun a (cubicCritPlus (cubicT a) (cubicS a)))
        (cubicRealFun a (cubicT a + 1)) from
      ⟨hplus_neg, cubicRealFun_T_add_one_pos hT hS hD hDS⟩)
  have hr12 : r1 < r2 := lt_trans hr1.2 hr2.1
  have hr23 : r2 < r3 := lt_trans hr2.2 hr3.1
  have hr13 : r1 < r3 := lt_trans hr12 hr23
  have hroot1 : (cubicRReal a).IsRoot r1 := by
    rw [Polynomial.IsRoot, cubicRReal_eval]; exact hfr1
  have hroot2 : (cubicRReal a).IsRoot r2 := by
    rw [Polynomial.IsRoot, cubicRReal_eval]; exact hfr2
  have hroot3 : (cubicRReal a).IsRoot r3 := by
    rw [Polynomial.IsRoot, cubicRReal_eval]; exact hfr3
  let r : Fin 3 → ℝ := ![r1, r2, r3]
  have hinj : Function.Injective r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [r, hr12, hr23, hr13]
  have hdvd_fin : (∏ i : Fin 3, (X - C (r i))) ∣ cubicRReal a := by
    apply Fintype.prod_dvd_of_coprime
    · exact pairwise_coprime_X_sub_C (s := r) hinj
    · intro i
      fin_cases i
      · simpa [r] using Polynomial.dvd_iff_isRoot.mpr hroot1
      · simpa [r] using Polynomial.dvd_iff_isRoot.mpr hroot2
      · simpa [r] using Polynomial.dvd_iff_isRoot.mpr hroot3
  have hdvd : (({r1, r2, r3} : Multiset ℝ).map (fun x => X - C x)).prod ∣ cubicRReal a := by
    simpa [Fin.prod_univ_three, r, mul_assoc] using hdvd_fin
  have hle : ({r1, r2, r3} : Multiset ℝ) ≤ (cubicRReal a).roots :=
    (Multiset.prod_X_sub_C_dvd_iff_le_roots (cubicRReal_monic a).ne_zero _).mp hdvd
  have hcard_le : (cubicRReal a).roots.card ≤ 3 := by
    have h := Polynomial.card_roots' (cubicRReal a)
    rwa [cubicRReal_natDegree] at h
  have hcard_ge : 3 ≤ (cubicRReal a).roots.card := by
    have h := Multiset.card_le_card hle
    simpa using h
  have hcard : (cubicRReal a).roots.card = 3 := le_antisymm hcard_le hcard_ge
  rw [Polynomial.splits_iff_card_roots, cubicRReal_natDegree]
  exact hcard

/-- The explicit bound `3731/5000` used to localize the octic root. -/
noncomputable def octicBound : ℝ := 3731/5000

/-- Continuity of the octic. -/
lemma cubicOctic_continuous : Continuous cubicOctic := by
  unfold cubicOctic; fun_prop

/-- The octic is positive at `3731/5000`. -/
lemma cubicOctic_bound_pos : 0 < cubicOctic octicBound := by
  unfold octicBound; exact cubicOctic_pos_of_ge le_rfl

/-- The octic is negative at `0`. -/
lemma cubicOctic_zero_neg : cubicOctic 0 < 0 := by norm_num [cubicOctic]

/-- The set of roots of `cubicOctic` below `3731/5000`. -/
noncomputable def cubicOcticRootSet : Set ℝ := {x | x < octicBound ∧ cubicOctic x = 0}

/-- The root set is nonempty (intermediate value theorem on `[0,3731/5000]`). -/
lemma cubicOcticRootSet_nonempty : cubicOcticRootSet.Nonempty := by
  have hmem : (0:ℝ) ∈ Set.Ioo (cubicOctic 0) (cubicOctic octicBound) :=
    ⟨cubicOctic_zero_neg, cubicOctic_bound_pos⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo (show (0:ℝ) ≤ octicBound by unfold octicBound; norm_num)
    cubicOctic_continuous.continuousOn hmem
  exact ⟨x, hx.2, hfx⟩

/-- The root set is bounded above by `3731/5000`. -/
lemma cubicOcticRootSet_bddAbove : BddAbove cubicOcticRootSet :=
  ⟨octicBound, fun x hx => le_of_lt hx.1⟩

/-- **The largest octic root below `3731/5000`.** -/
noncomputable def cubicOcticRoot : ℝ := sSup cubicOcticRootSet

/-- The largest octic root is positive. -/
lemma cubicOcticRoot_pos : 0 < cubicOcticRoot := by
  have hmem : (0:ℝ) ∈ Set.Ioo (cubicOctic 0) (cubicOctic octicBound) :=
    ⟨cubicOctic_zero_neg, cubicOctic_bound_pos⟩
  obtain ⟨x0, hx0, hfx0⟩ := intermediate_value_Ioo (show (0:ℝ) ≤ octicBound by unfold octicBound; norm_num)
    cubicOctic_continuous.continuousOn hmem
  have hx0S : x0 ∈ cubicOcticRootSet := ⟨hx0.2, hfx0⟩
  exact lt_of_lt_of_le hx0.1 (le_csSup cubicOcticRootSet_bddAbove hx0S)

/-- The largest octic root is below `3731/5000`. -/
lemma cubicOcticRoot_le_bound : cubicOcticRoot ≤ octicBound := by
  apply csSup_le cubicOcticRootSet_nonempty
  intro x hx; exact le_of_lt hx.1

/-- The supremum of the root set is itself a root. -/
lemma cubicOcticRoot_is_root : cubicOctic cubicOcticRoot = 0 := by
  have hcl : cubicOcticRoot ∈ closure cubicOcticRootSet :=
    csSup_mem_closure cubicOcticRootSet_nonempty cubicOcticRootSet_bddAbove
  have hclosed : IsClosed {x : ℝ | cubicOctic x = 0} :=
    isClosed_eq cubicOctic_continuous continuous_const
  have hsub : closure cubicOcticRootSet ⊆ {x : ℝ | cubicOctic x = 0} := by
    rw [hclosed.closure_subset_iff]
    intro x hx; exact hx.2
  exact hsub hcl

/-- The largest octic root is strictly below `3731/5000`. -/
lemma cubicOcticRoot_lt_bound : cubicOcticRoot < octicBound := by
  rcases lt_or_eq_of_le cubicOcticRoot_le_bound with h | h
  · exact h
  · exfalso
    have hroot := cubicOcticRoot_is_root
    rw [h] at hroot
    linarith [cubicOctic_bound_pos]

/-- **The octic is positive above its largest root.** -/
lemma cubicOctic_pos_of_root_lt {x : ℝ} (hx : cubicOcticRoot < x) (hx1 : x < 1) :
    0 < cubicOctic x := by
  by_cases hxb : x < octicBound
  · by_contra h
    push Not at h
    rcases lt_or_eq_of_le h with hneg | hzero
    · have hmem : (0:ℝ) ∈ Set.Ioo (cubicOctic x) (cubicOctic octicBound) :=
        ⟨hneg, cubicOctic_bound_pos⟩
      obtain ⟨r, hr, hfr⟩ := intermediate_value_Ioo (le_of_lt hxb)
        cubicOctic_continuous.continuousOn hmem
      have hrS : r ∈ cubicOcticRootSet := ⟨hr.2, hfr⟩
      have : r ≤ cubicOcticRoot := le_csSup cubicOcticRootSet_bddAbove hrS
      linarith [hr.1]
    · have hxS : x ∈ cubicOcticRootSet := ⟨hxb, hzero⟩
      have : x ≤ cubicOcticRoot := le_csSup cubicOcticRootSet_bddAbove hxS
      linarith
  · exact cubicOctic_pos_of_ge (le_of_not_gt hxb)

/-- The octic is negative at `(17/20)²`. -/
lemma cubicOctic_289_400_neg : cubicOctic (289/400) < 0 := by
  norm_num [cubicOctic]

/-- The largest octic root is above `(17/20)²`. -/
lemma cubicOcticRoot_gt_289_400 : (289:ℝ)/400 < cubicOcticRoot := by
  have hmem : (0:ℝ) ∈ Set.Ioo (cubicOctic (289/400)) (cubicOctic octicBound) :=
    ⟨cubicOctic_289_400_neg, cubicOctic_bound_pos⟩
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Ioo (show (289:ℝ)/400 ≤ octicBound by unfold octicBound; norm_num)
    cubicOctic_continuous.continuousOn hmem
  have hrS : r ∈ cubicOcticRootSet := ⟨hr.2, hfr⟩
  exact lt_of_lt_of_le hr.1 (le_csSup cubicOcticRootSet_bddAbove hrS)

/-- **The sharp threshold `a_c* = √x_c`.** -/
noncomputable def acStar : ℝ := Real.sqrt cubicOcticRoot

/-- The threshold is positive. -/
lemma acStar_pos : 0 < acStar := Real.sqrt_pos.mpr cubicOcticRoot_pos

/-- The threshold is above `17/20`. -/
lemma acStar_gt_17_20 : (17:ℝ)/20 < acStar := by
  rw [acStar, Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 17/20)]
  norm_num
  exact cubicOcticRoot_gt_289_400

/-- The threshold is below `1`. -/
lemma acStar_lt_one : acStar < 1 := by
  rw [acStar, Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]
  have h := cubicOcticRoot_lt_bound
  unfold octicBound at h
  norm_num at h ⊢
  linarith

/-- `T² - 3S > 0` for `a ≥ 17/20`. -/
lemma cubicT_sq_sub_three_S_pos {a : ℝ} (ha : (17:ℝ)/20 ≤ a) :
    0 < cubicT a^2 - 3*cubicS a := by
  have hu : 0 ≤ a - 17/20 := by linarith
  have hfac : cubicT a^2 - 3*cubicS a = (a^2+1)*(a^6+a^4+3*a^2-3) := by
    unfold cubicT cubicS; ring
  rw [hfac]
  have h6 : a^6+a^4+3*a^2-3 =
      4265969/64000000 + (16349971/1600000)*(a-17/20)
      + (485283/32000)*(a-17/20)^2 + (6273/400)*(a-17/20)^3
      + (947/80)*(a-17/20)^4 + (51/10)*(a-17/20)^5 + (a-17/20)^6 := by ring
  rw [h6]
  positivity

/-- `D < S` on `(0,1)`. -/
lemma cubicD_lt_cubicS {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : cubicD a < cubicS a := by
  have h1 : 0 < 1 - a^2 := by nlinarith
  have hsq : (1 - a^2)^2 ≤ 1 := by nlinarith [sq_nonneg (1 - a^2)]
  have hbracket : 0 < 1 + a^2 - a^2*(1-a^2)^2 := by
    have : a^2*(1-a^2)^2 ≤ a^2 := by nlinarith [sq_nonneg a]
    nlinarith
  have hfac : cubicS a - cubicD a = (1-a^2)*(1+a^2 - a^2*(1-a^2)^2) := by
    unfold cubicS cubicD; ring
  have hpos : 0 < cubicS a - cubicD a := by
    rw [hfac]
    positivity
  linarith

/-- **The discriminant is positive above `a_c*`.** -/
lemma cubicDisc_pos_of_gt_acStar {a : ℝ} (ha : acStar < a) (ha1 : a < 1) :
    0 < cubicDisc (cubicT a) (cubicS a) (cubicD a) := by
  have ha0 : 0 < a := lt_trans acStar_pos ha
  have hsq_gt : cubicOcticRoot < a^2 :=
    (Real.sqrt_lt (le_of_lt cubicOcticRoot_pos) (le_of_lt ha0)).mp (by simpa [acStar] using ha)
  have hsq_lt : a^2 < 1 := by nlinarith
  have hP : 0 < cubicOctic (a^2) := cubicOctic_pos_of_root_lt hsq_gt hsq_lt
  rw [cubicDisc_cubicR]
  have h1 : 0 < (a^2 - 1)^2 := by
    have hne : a^2 - 1 ≠ 0 := by nlinarith
    positivity
  positivity

set_option maxHeartbeats 2000000 in
/-- **The sharp M5 non-vanishing.** `Q_n(i,a) ≠ 0` for `a_c* < a < 1`. -/
theorem isingPolynomial_eval_I_ne_zero_of_gt_acStar (n : ℕ) {a : ℝ}
    (ha : acStar < a) (ha1 : a < 1) :
    (isingPolynomial (torusEdges 1 n a)).eval Complex.I ≠ 0 := by
  have ha0 : 0 < a := lt_trans acStar_pos ha
  have hT : 0 < cubicT a := cubicT_pos ha0
  have hS : 0 < cubicS a := cubicS_pos ha0 ha1
  have hD : 0 < cubicD a := cubicD_pos ha0 ha1
  have hDS : cubicD a < cubicS a := cubicD_lt_cubicS ha0 ha1
  have h3S : 0 < cubicT a^2 - 3*cubicS a :=
    cubicT_sq_sub_three_S_pos (le_of_lt (lt_trans acStar_gt_17_20 ha))
  have hdisc := cubicDisc_pos_of_gt_acStar ha ha1
  have hsplit := cubicRReal_splits_of_disc_pos hT hS hD hDS h3S hdisc
  have hreal : ∀ y ∈ (cubicR a).roots, y.im = 0 := by
    have hmap : (cubicR a).roots = (cubicRReal a).roots.map (algebraMap ℝ ℂ) := by
      rw [cubicR_eq_map]
      exact hsplit.roots_map_of_injective (algebraMap ℝ ℂ).injective
    intro y hy
    rw [hmap, Multiset.mem_map] at hy
    obtain ⟨r, hr, rfl⟩ := hy
    simp
  exact isingPolynomial_eval_I_ne_zero_of_roots_real n ha0 ha1 hreal

/-- **The number of zeros of `Q_n(·,a)` with positive real part.** -/
noncomputable def posRootCount (n : ℕ) (a : ℝ) : ℕ :=
  ((isingPolynomial (torusEdges 1 n a)).roots.filter (fun ζ : ℂ => 0 < ζ.re)).card

/-- **A zero count of zero is the arc condition.** No zero has positive real part exactly when
`posRootCount` vanishes. -/
theorem posRootCount_eq_zero_iff (n : ℕ) (a : ℝ) :
    posRootCount n a = 0 ↔
      ∀ ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots, ζ.re ≤ 0 := by
  unfold posRootCount
  constructor
  · intro h ζ hζ
    by_contra hneg
    push Not at hneg
    have hmem : ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots.filter
        (fun ζ : ℂ => 0 < ζ.re) := Multiset.mem_filter.mpr ⟨hζ, hneg⟩
    have hzero : (isingPolynomial (torusEdges 1 n a)).roots.filter
        (fun ζ : ℂ => 0 < ζ.re) = 0 := Multiset.card_eq_zero.mp h
    rw [hzero] at hmem
    exact Multiset.notMem_zero ζ hmem
  · intro h
    apply Multiset.card_eq_zero.mpr
    apply Multiset.eq_zero_of_forall_notMem
    intro ζ hζ
    rw [Multiset.mem_filter] at hζ
    exact not_lt.mpr (h ζ hζ.1) hζ.2

/-- **The arc condition from a vanishing positive count.** -/
theorem arcCondition_of_posRootCount_eq_zero (n : ℕ) (a : ℝ)
    (h : posRootCount n a = 0) :
    ∀ ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots, ζ.re ≤ 0 :=
  (posRootCount_eq_zero_iff n a).mp h

/-- The two monic polynomials have a difference of smaller degree. -/
lemma natDegree_sub_lt_of_monic_of_natDegree_eq {p q : Polynomial ℂ}
    (hp : p.Monic) (hq : q.Monic) (hdeg : p.natDegree = q.natDegree)
    (hpos : 0 < p.natDegree) : (p - q).natDegree < p.natDegree := by
  have hle : (p - q).natDegree ≤ p.natDegree := by
    calc (p - q).natDegree ≤ max p.natDegree q.natDegree := Polynomial.natDegree_sub_le p q
      _ = p.natDegree := max_eq_left hdeg.ge
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    have hcoeff : (p - q).coeff p.natDegree = 0 := by
      rw [Polynomial.coeff_sub, hp.coeff_natDegree, hdeg, hq.coeff_natDegree, sub_self]
    have hne : (p - q).coeff (p - q).natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr (by
        intro h0
        rw [h0, Polynomial.natDegree_zero] at h
        omega)
    rw [h] at hne
    exact hne hcoeff

set_option maxHeartbeats 1000000 in
/-- **The perturbed torus polynomial has smaller degree difference.** Both `Q_n(·,a)` and
`Q_n(·,a₀)` are monic of the same degree, so their difference has strictly smaller degree. -/
lemma isingPolynomial_sub_natDegree_lt (n : ℕ) (a a₀ : ℝ) :
    (isingPolynomial (torusEdges 1 n a) - isingPolynomial (torusEdges 1 n a₀)).natDegree
      < (isingPolynomial (torusEdges 1 n a₀)).natDegree := by
  set p : Polynomial ℂ := isingPolynomial (torusEdges 1 n a₀) with hp_def
  set q : Polynomial ℂ := isingPolynomial (torusEdges 1 n a) with hq_def
  clear_value p
  clear_value q
  have hp : p.Monic := by rw [hp_def]; exact isingPolynomial_monic _
  have hq : q.Monic := by rw [hq_def]; exact isingPolynomial_monic _
  have hd : p.natDegree = q.natDegree := by
    rw [hp_def, hq_def, isingPolynomial_natDegree, isingPolynomial_natDegree]
  have hpos : 0 < p.natDegree := by
    rw [hp_def, isingPolynomial_natDegree]
    exact Fintype.card_pos
  have h : (q - p).natDegree < p.natDegree := by
    rw [show q - p = -(p - q) by ring, Polynomial.natDegree_neg]
    exact natDegree_sub_lt_of_monic_of_natDegree_eq hp hq hd hpos
  exact h

/-- A finite set of complex numbers has a positive separation constant. -/
lemma exists_separation (S : Finset ℂ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ S, ∀ t ∈ S, s ≠ t → c ≤ ‖s - t‖ := by
  classical
  by_cases h : S.card ≤ 1
  · refine ⟨1, one_pos, ?_⟩
    intro s hs t ht hne
    exact absurd (Finset.card_le_one.mp h s hs t ht) hne
  · push Not at h
    obtain ⟨s, hs, t, ht, hne⟩ := Finset.one_lt_card.mp h
    have hne' : S.offDiag.Nonempty := ⟨(s, t), Finset.mem_offDiag.mpr ⟨hs, ht, hne⟩⟩
    let D : Finset ℝ := S.offDiag.image (fun p : ℂ × ℂ => ‖p.1 - p.2‖)
    have hDne : D.Nonempty := hne'.image _
    have hDpos : ∀ x ∈ D, 0 < x := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2)
    refine ⟨D.min' hDne, hDpos _ (D.min'_mem hDne), ?_⟩
    intro s' hs' t' ht' hne''
    exact D.min'_le _ (Finset.mem_image.mpr
      ⟨(s', t'), Finset.mem_offDiag.mpr ⟨hs', ht', hne''⟩, rfl⟩)

/-- **Counting over a disjoint cover.** If a multiset is covered by a finite family of sets, each
element lies in at most one of them, and the predicate is constant on each set, then the number of
elements satisfying the predicate is the sum of the numbers in the sets. -/
lemma card_filter_eq_sum_card_filter {R : Multiset ℂ} {S : Finset ℂ} {B : ℂ → ℂ → Prop}
    [DecidableRel B] {P : ℂ → Prop} {P' : ℂ → Prop} [DecidablePred P] [DecidablePred P']
    (hcover : ∀ x ∈ R, ∃ s ∈ S, B s x)
    (huniq : ∀ x ∈ R, ∀ s ∈ S, ∀ t ∈ S, B s x → B t x → s = t)
    (hP : ∀ s ∈ S, ∀ x, B s x → (P x ↔ P' s)) :
    (R.filter P).card = ∑ s ∈ S.filter P', (R.filter (B s)).card := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons x R ih =>
    have hcover' : ∀ y ∈ R, ∃ s ∈ S, B s y :=
      fun y hy => hcover y (Multiset.mem_cons_of_mem hy)
    have huniq' : ∀ y ∈ R, ∀ s ∈ S, ∀ t ∈ S, B s y → B t y → s = t :=
      fun y hy => huniq y (Multiset.mem_cons_of_mem hy)
    have ih' := ih hcover' huniq'
    obtain ⟨s₀, hs₀S, hs₀x⟩ := hcover x (Multiset.mem_cons_self x R)
    have hxnot : ∀ s ∈ S.filter P', s ≠ s₀ → ¬ B s x := by
      intro s hs hne hxs
      have hsS : s ∈ S := (Finset.mem_filter.mp hs).1
      have hPs : P' s := (Finset.mem_filter.mp hs).2
      rcases Classical.em (P x) with hPx | hPx
      · exact hne (huniq x (Multiset.mem_cons_self x R) s hsS s₀ hs₀S hxs hs₀x)
      · exact hPx ((hP s hsS x hxs).mpr hPs)
    by_cases hPx : P x
    · have hPs₀ : P' s₀ := (hP s₀ hs₀S x hs₀x).mp hPx
      have hmem₀ : s₀ ∈ S.filter P' := Finset.mem_filter.mpr ⟨hs₀S, hPs₀⟩
      have hterm : ∀ s ∈ S.filter P',
          ((x ::ₘ R).filter (B s)).card
            = (R.filter (B s)).card + (if B s x then 1 else 0) := by
        intro s _
        by_cases hxs : B s x
        · rw [Multiset.filter_cons_of_pos _ hxs, Multiset.card_cons]
          simp [hxs]
        · rw [Multiset.filter_cons_of_neg _ hxs]
          simp [hxs]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hind : ∑ s ∈ S.filter P', (if B s x then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single s₀]
        · simp [hs₀x]
        · intro s hs hne
          simp [hxnot s hs hne]
        · intro hnot
          exact absurd hmem₀ hnot
      rw [hind, ← ih']
      rw [Multiset.filter_cons_of_pos _ hPx, Multiset.card_cons]
    · have hterm : ∀ s ∈ S.filter P',
          ((x ::ₘ R).filter (B s)).card = (R.filter (B s)).card := by
        intro s hs
        have hxs : ¬ B s x := by
          intro h
          exact hPx ((hP s (Finset.mem_filter.mp hs).1 x h).mpr (Finset.mem_filter.mp hs).2)
        rw [Multiset.filter_cons_of_neg _ hxs]
      rw [Finset.sum_congr rfl hterm, ← ih']
      rw [Multiset.filter_cons_of_neg _ hPx]

set_option maxHeartbeats 2000000 in
/-- **Local constancy, abstract core.** The Rouché/disjoint-disk argument, with the root
closeness and coefficient-smallness inputs abstracted over a filter `l`. -/
lemma posRootCount_eventually_const_aux (n : ℕ) {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : a₀ ≤ 1)
    (hno : ∀ ζ ∈ (isingPolynomial (torusEdges 1 n a₀)).roots, ζ.re ≠ 0) {l : Filter ℝ}
    (hclose : ∀ (ε : ℝ), 0 < ε → ∀ᶠ a in l,
      ∀ ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots,
        ∃ ζ₀ ∈ (isingPolynomial (torusEdges 1 n a₀)).roots, ‖ζ - ζ₀‖ < ε)
    (hsmall : ∀ (η : ℝ), 0 < η → ∀ᶠ a in l,
      ∑ k ∈ Finset.range ((isingPolynomial (torusEdges 1 n a₀)).natDegree + 1),
        ‖(isingPolynomial (torusEdges 1 n a)).coeff k
          - (isingPolynomial (torusEdges 1 n a₀)).coeff k‖ < η) :
    ∀ᶠ a in l, posRootCount n a = posRootCount n a₀ := by
  classical
  set d := (isingPolynomial (torusEdges 1 n a₀)).natDegree with hd
  have hdeg (a : ℝ) : (isingPolynomial (torusEdges 1 n a)).natDegree = d := by
    rw [hd, isingPolynomial_natDegree, isingPolynomial_natDegree]
  have hmonic (a : ℝ) : (isingPolynomial (torusEdges 1 n a)).Monic := isingPolynomial_monic _
  have hposd : 0 < d := by
    rw [hd, isingPolynomial_natDegree]
    exact Fintype.card_pos
  obtain ⟨δ, hδpos, hδgap⟩ := exists_pos_re_gap (n := n) (a₀ := a₀) hno
  set S := (isingPolynomial (torusEdges 1 n a₀)).roots.toFinset with hS
  obtain ⟨c, hcpos, hcsep⟩ := exists_separation S
  set ρ : ℝ := min (δ / 2) (min (c / 4) (1 / 2)) with hρ
  have hρpos : 0 < ρ := by
    rw [hρ]
    exact lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hρδ : ρ < δ := by
    have : ρ ≤ δ / 2 := by rw [hρ]; exact min_le_left _ _
    linarith
  have hρc : 2 * ρ < c := by
    have h1 : ρ ≤ c / 4 := by rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hρ1 : ρ < 1 := by
    have h1 : ρ ≤ 1 / 2 := by rw [hρ]; exact (min_le_right _ _).trans (min_le_right _ _)
    linarith
  -- sign transfer
  have hsign : ∀ s ∈ S, ∀ ζ ∈ Metric.ball s ρ, (0 < ζ.re ↔ 0 < s.re) := by
    intro s hs ζ hζ
    have hsroot : s ∈ (isingPolynomial (torusEdges 1 n a₀)).roots := Multiset.mem_toFinset.mp hs
    have hsr : δ ≤ |s.re| := hδgap s hsroot
    have hdist : ‖ζ - s‖ < ρ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hζ
    have hlt : |ζ.re - s.re| < |s.re| := by
      have h1 : |ζ.re - s.re| ≤ ‖ζ - s‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (ζ - s)
      linarith
    rcases lt_or_gt_of_ne (hno s hsroot) with hneg | hpos
    · have habs : |s.re| = -s.re := abs_of_neg hneg
      have hlt' := abs_sub_lt_iff.mp hlt
      have hzneg : ζ.re < 0 := by linarith [hlt'.2]
      exact ⟨fun h => absurd h (not_lt.mpr hzneg.le), fun h => absurd h (not_lt.mpr hneg.le)⟩
    · have habs : |s.re| = s.re := abs_of_pos hpos
      have hlt' := abs_sub_lt_iff.mp hlt
      have hzpos : 0 < ζ.re := by linarith [hlt'.1]
      exact ⟨fun _ => hpos, fun _ => hzpos⟩
  -- disjointness
  have hdisj : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ ζ, ζ ∈ Metric.ball s ρ → ζ ∈ Metric.ball t ρ → False := by
    intro s hs t ht hne ζ hζs hζt
    have hsep : c ≤ ‖s - t‖ := hcsep s hs t ht hne
    have h1 : ‖s - t‖ ≤ ‖s - ζ‖ + ‖ζ - t‖ := by
      calc ‖s - t‖ = ‖(s - ζ) + (ζ - t)‖ := by ring_nf
        _ ≤ ‖s - ζ‖ + ‖ζ - t‖ := norm_add_le _ _
    have h2 : ‖s - ζ‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hζs
    have h3 : ‖ζ - t‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hζt
    linarith
  have hη : 0 < ρ ^ d / (1 + ρ) ^ d := by
    apply div_pos (pow_pos hρpos d)
    exact pow_pos (by linarith) d
  have hsmall_l := hsmall (ρ ^ d / (1 + ρ) ^ d) hη
  have hclose_l := hclose ρ hρpos
  filter_upwards [hsmall_l, hclose_l] with a hsmall_a hclose_a
  -- Rouché on each ball
  have hrouche : ∀ s ∈ S,
      ((isingPolynomial (torusEdges 1 n a₀)).roots.filter
          (fun r => r ∈ Metric.ball s ρ)).card
        = ((isingPolynomial (torusEdges 1 n a)).roots.filter
          (fun r => r ∈ Metric.ball s ρ)).card := by
    intro s hs
    have hsroot : s ∈ (isingPolynomial (torusEdges 1 n a₀)).roots :=
      Multiset.mem_toFinset.mp hs
    have hsr : δ ≤ |s.re| := hδgap s hsroot
    have hsnorm : ‖s‖ = 1 := torusEdges_roots_norm 1 n a₀ ha₀ ha₁ hsroot
    have hgdeg := isingPolynomial_sub_natDegree_lt n a a₀
    have hbound : ∀ z ∈ Metric.sphere s ρ,
        ‖(isingPolynomial (torusEdges 1 n a)
            - isingPolynomial (torusEdges 1 n a₀)).eval z‖
          < ‖(isingPolynomial (torusEdges 1 n a₀)).eval z‖ := by
      intro z hz
      have hzsphere : ‖z - s‖ = ρ := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      have hznorm : ‖z‖ ≤ 1 + ρ := by
        calc ‖z‖ = ‖s + (z - s)‖ := by ring_nf
          _ ≤ ‖s‖ + ‖z - s‖ := norm_add_le _ _
          _ = 1 + ρ := by rw [hsnorm, hzsphere]
      -- lower bound
      have hfar : ∀ r ∈ (isingPolynomial (torusEdges 1 n a₀)).roots, ρ ≤ ‖z - r‖ := by
        intro r hr
        by_cases hrs : r = s
        · subst hrs
          exact le_of_eq hzsphere.symm
        · have hrS : r ∈ S := Multiset.mem_toFinset.mpr hr
          have hsep : c ≤ ‖s - r‖ := hcsep s hs r hrS (Ne.symm hrs)
          have htri : ‖s - r‖ ≤ ‖s - z‖ + ‖z - r‖ := by
            calc ‖s - r‖ = ‖(s - z) + (z - r)‖ := by ring_nf
              _ ≤ ‖s - z‖ + ‖z - r‖ := norm_add_le _ _
          have hsz : ‖s - z‖ = ρ := by rw [norm_sub_rev, hzsphere]
          linarith
      have hlow : ρ ^ (isingPolynomial (torusEdges 1 n a₀)).natDegree
          ≤ ‖(isingPolynomial (torusEdges 1 n a₀)).eval z‖ :=
        pow_natDegree_le_norm_eval_of_far (hmonic a₀) hρpos.le hfar
      -- upper bound
      have hdiff := norm_eval_sub_le_sum_coeff
        (p := isingPolynomial (torusEdges 1 n a₀))
        (q := isingPolynomial (torusEdges 1 n a)) (ζ := z) (d := d)
        (le_of_eq (hdeg a₀)) (le_of_eq (hdeg a))
      have hpow : ∀ k ∈ Finset.range (d + 1), ‖z‖ ^ k ≤ (1 + ρ) ^ d := by
        intro k hk
        have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        calc ‖z‖ ^ k ≤ (1 + ρ) ^ k := pow_le_pow_left₀ (norm_nonneg _) hznorm k
          _ ≤ (1 + ρ) ^ d := pow_le_pow_right₀ (le_add_of_nonneg_right hρpos.le) hkd
      have hsum_le : ∑ k ∈ Finset.range (d + 1),
          ‖(isingPolynomial (torusEdges 1 n a₀)).coeff k
              - (isingPolynomial (torusEdges 1 n a)).coeff k‖ * ‖z‖ ^ k
            ≤ (∑ k ∈ Finset.range (d + 1),
              ‖(isingPolynomial (torusEdges 1 n a)).coeff k
                - (isingPolynomial (torusEdges 1 n a₀)).coeff k‖) * (1 + ρ) ^ d := by
        calc ∑ k ∈ Finset.range (d + 1),
              ‖(isingPolynomial (torusEdges 1 n a₀)).coeff k
                  - (isingPolynomial (torusEdges 1 n a)).coeff k‖ * ‖z‖ ^ k
            ≤ ∑ k ∈ Finset.range (d + 1),
                ‖(isingPolynomial (torusEdges 1 n a₀)).coeff k
                  - (isingPolynomial (torusEdges 1 n a)).coeff k‖ * (1 + ρ) ^ d := by
              apply Finset.sum_le_sum
              intro k hk
              exact mul_le_mul_of_nonneg_left (hpow k hk) (norm_nonneg _)
          _ = (∑ k ∈ Finset.range (d + 1),
                ‖(isingPolynomial (torusEdges 1 n a₀)).coeff k
                  - (isingPolynomial (torusEdges 1 n a)).coeff k‖) * (1 + ρ) ^ d := by
              rw [Finset.sum_mul]
          _ = (∑ k ∈ Finset.range (d + 1),
                ‖(isingPolynomial (torusEdges 1 n a)).coeff k
                  - (isingPolynomial (torusEdges 1 n a₀)).coeff k‖) * (1 + ρ) ^ d := by
              exact congrArg (· * (1 + ρ) ^ d) (Finset.sum_congr rfl (fun k _ => norm_sub_rev _ _))
      have hcoef : (∑ k ∈ Finset.range (d + 1),
          ‖(isingPolynomial (torusEdges 1 n a)).coeff k
            - (isingPolynomial (torusEdges 1 n a₀)).coeff k‖)
            < ρ ^ d / (1 + ρ) ^ d := hsmall_a
      have hden : 0 < (1 + ρ) ^ d := pow_pos (add_pos zero_lt_one hρpos) d
      have hprod : (∑ k ∈ Finset.range (d + 1),
          ‖(isingPolynomial (torusEdges 1 n a)).coeff k
            - (isingPolynomial (torusEdges 1 n a₀)).coeff k‖) * (1 + ρ) ^ d < ρ ^ d := by
        calc (∑ k ∈ Finset.range (d + 1),
              ‖(isingPolynomial (torusEdges 1 n a)).coeff k
                - (isingPolynomial (torusEdges 1 n a₀)).coeff k‖) * (1 + ρ) ^ d
            < (ρ ^ d / (1 + ρ) ^ d) * (1 + ρ) ^ d := by
              exact mul_lt_mul_of_pos_right hcoef hden
          _ = ρ ^ d := div_mul_cancel₀ _ hden.ne'
      have hup : ‖(isingPolynomial (torusEdges 1 n a)
          - isingPolynomial (torusEdges 1 n a₀)).eval z‖ < ρ ^ d := by
        calc ‖(isingPolynomial (torusEdges 1 n a)
              - isingPolynomial (torusEdges 1 n a₀)).eval z‖
            = ‖(isingPolynomial (torusEdges 1 n a)).eval z
                - (isingPolynomial (torusEdges 1 n a₀)).eval z‖ := by rw [Polynomial.eval_sub]
          _ = ‖(isingPolynomial (torusEdges 1 n a₀)).eval z
                - (isingPolynomial (torusEdges 1 n a)).eval z‖ := norm_sub_rev _ _
          _ ≤ ∑ k ∈ Finset.range (d + 1),
                ‖(isingPolynomial (torusEdges 1 n a₀)).coeff k
                  - (isingPolynomial (torusEdges 1 n a)).coeff k‖ * ‖z‖ ^ k := hdiff
          _ ≤ (∑ k ∈ Finset.range (d + 1),
                ‖(isingPolynomial (torusEdges 1 n a)).coeff k
                  - (isingPolynomial (torusEdges 1 n a₀)).coeff k‖) * (1 + ρ) ^ d := hsum_le
          _ < ρ ^ d := hprod
      rw [hdeg a₀] at hlow
      exact lt_of_lt_of_le hup hlow
    have h := polynomial_rouche
      (f := isingPolynomial (torusEdges 1 n a₀))
      (g := isingPolynomial (torusEdges 1 n a) - isingPolynomial (torusEdges 1 n a₀))
      (hmonic a₀) hgdeg hρpos hbound
    rwa [add_sub_cancel] at h
  -- counting decompositions
  have hcover_a : ∀ ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots,
      ∃ s ∈ S, ζ ∈ Metric.ball s ρ := by
    intro ζ hζ
    obtain ⟨ζ₀, hζ₀, hcloseζ⟩ := hclose_a ζ hζ
    exact ⟨ζ₀, Multiset.mem_toFinset.mpr hζ₀,
      by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hcloseζ⟩
  have hsum_a : posRootCount n a = ∑ s ∈ S.filter (fun s : ℂ => 0 < s.re),
      ((isingPolynomial (torusEdges 1 n a)).roots.filter
        (fun ζ => ζ ∈ Metric.ball s ρ)).card := by
    unfold posRootCount
    refine card_filter_eq_sum_card_filter (R := (isingPolynomial (torusEdges 1 n a)).roots)
      (S := S) (B := fun s ζ => ζ ∈ Metric.ball s ρ) (P := fun ζ => 0 < ζ.re)
      (P' := fun s => 0 < s.re) hcover_a ?_ ?_
    · intro ζ hζ s hs t ht hzs hzt
      by_contra hne
      exact hdisj s hs t ht hne ζ hzs hzt
    · intro s hs ζ hζ
      exact hsign s hs ζ hζ
  have hsum_0 : posRootCount n a₀ = ∑ s ∈ S.filter (fun s : ℂ => 0 < s.re),
      ((isingPolynomial (torusEdges 1 n a₀)).roots.filter
        (fun ζ => ζ ∈ Metric.ball s ρ)).card := by
    unfold posRootCount
    refine card_filter_eq_sum_card_filter (R := (isingPolynomial (torusEdges 1 n a₀)).roots)
      (S := S) (B := fun s ζ => ζ ∈ Metric.ball s ρ) (P := fun ζ => 0 < ζ.re)
      (P' := fun s => 0 < s.re) ?_ ?_ ?_
    · intro ζ hζ
      refine ⟨ζ, Multiset.mem_toFinset.mpr hζ, ?_⟩
      simp [Metric.mem_ball, hρpos]
    · intro ζ hζ s hs t ht hzs hzt
      by_contra hne
      exact hdisj s hs t ht hne ζ hzs hzt
    · intro s hs ζ hζ
      exact hsign s hs ζ hζ
  rw [hsum_a, hsum_0]
  refine Finset.sum_congr rfl ?_
  intro s hs
  exact (hrouche s (Finset.mem_filter.mp hs).1).symm

set_option maxHeartbeats 2000000 in
/-- **M1: the positive-real-part root count is locally constant on `(0,1)`.** If no zero of
`Q_n(·,a₀)` lies on the imaginary axis, then the count is constant in a neighbourhood of `a₀`. -/
theorem posRootCount_eventually_const (n : ℕ) {a₀ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ < 1)
    (hno : ∀ ζ ∈ (isingPolynomial (torusEdges 1 n a₀)).roots, ζ.re ≠ 0) :
    ∀ᶠ a in 𝓝 a₀, posRootCount n a = posRootCount n a₀ :=
  posRootCount_eventually_const_aux n ha₀.le ha₁.le hno
    (fun _ε hε => roots_eventually_close_of_mem_Ioo n ha₀ ha₁ hε)
    (fun _η hη => eventually_sum_coeff_diff_lt n a₀ hη)

set_option maxHeartbeats 2000000 in
/-- **Local constancy from the left at the endpoint.** The count is constant in the left
neighbourhood of every `a₀ ∈ (0,1]`. -/
theorem posRootCount_eventually_const_of_le_one (n : ℕ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha₁ : a₀ ≤ 1)
    (hno : ∀ ζ ∈ (isingPolynomial (torusEdges 1 n a₀)).roots, ζ.re ≠ 0) :
    ∀ᶠ a in 𝓝[Set.Iic a₀] a₀, posRootCount n a = posRootCount n a₀ :=
  posRootCount_eventually_const_aux n ha₀.le ha₁ hno
    (fun _ε hε => roots_eventually_close_of_mem_Ioc n ha₀ ha₁ hε)
    (fun _η hη => (eventually_sum_coeff_diff_lt n a₀ hη).filter_mono nhdsWithin_le_nhds)

set_option maxHeartbeats 2000000 in
/-- **Constant count on an interval ending at `1`.** The interval form of M1, allowing
`a₂ = 1`; the endpoint uses the left-filter local constancy. -/
theorem posRootCount_const_of_forall_re_ne_zero (n : ℕ) {a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : a₂ ≤ 1) (hle : a₁ ≤ a₂)
    (hno : ∀ a ∈ Set.Icc a₁ a₂,
      ∀ ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots, ζ.re ≠ 0) :
    ∀ a ∈ Set.Icc a₁ a₂, posRootCount n a = posRootCount n a₁ := by
  let s : Set ℝ := Set.Icc a₁ a₂
  have hcont : ContinuousOn (fun a : ℝ => posRootCount n a) s := by
    intro a ha
    rcases lt_or_eq_of_le ha.2 with hlt | heq
    · have ha_pos : 0 < a := lt_of_lt_of_le ha₁ ha.1
      have ha_one : a < 1 := lt_of_lt_of_le hlt ha₂
      have hev := posRootCount_eventually_const n ha_pos ha_one (hno a ha)
      have hev' : (fun b : ℝ => posRootCount n b) =ᶠ[𝓝[s] a]
          (fun _ => posRootCount n a) := by
        filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with b hb
        exact hb
      exact continuousWithinAt_const.congr_of_eventuallyEq_of_mem hev' ha
    · subst heq
      have ha_pos : 0 < a := lt_of_lt_of_le ha₁ ha.1
      have hev := posRootCount_eventually_const_of_le_one n ha_pos ha₂ (hno a ha)
      have hmono : 𝓝[s] a ≤ 𝓝[Set.Iic a] a :=
        nhdsWithin_mono a (fun x hx => hx.2)
      have hev' : (fun b : ℝ => posRootCount n b) =ᶠ[𝓝[s] a]
          (fun _ => posRootCount n a) := by
        filter_upwards [hev.filter_mono hmono] with b hb
        exact hb
      exact continuousWithinAt_const.congr_of_eventuallyEq_of_mem hev' ha
  intro a ha
  exact isPreconnected_Icc.constant hcont ha (show a₁ ∈ s from ⟨le_rfl, hle⟩)

/-- The row vector of `torusT 1 ζ 1`. -/
noncomputable def torusU (ζ : ℂ) (b : Fin 2 → Bool) : ℂ :=
  (if b 0 then ζ else 1) * (if b 1 then ζ else 1)

/-- At `a=1`, the transfer matrix has constant rows. -/
lemma torusT_one_apply (ζ : ℂ) (b c : Fin 2 → Bool) :
    torusT 1 ζ 1 b c = torusU ζ b := by
  unfold torusT torusU
  simp [Fin.prod_univ_two]

/-- At `a=1`, the transfer matrix is rank one: `T * T = (∑ u) • T`. -/
lemma torusT_one_sq (ζ : ℂ) :
    (torusT 1 ζ 1) * (torusT 1 ζ 1) = (∑ b, torusU ζ b) • torusT 1 ζ 1 := by
  ext b c
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [torusT_one_apply]
  rw [← Finset.mul_sum]
  ring

/-- At `a=1`, `T^k = (∑ u)^(k-1) • T` for `k ≥ 1`. -/
lemma torusT_one_pow (ζ : ℂ) (k : ℕ) (hk : 1 ≤ k) :
    (torusT 1 ζ 1)^k = (∑ b, torusU ζ b)^(k-1) • torusT 1 ζ 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0; simp
    · rw [pow_succ, ih (by omega), smul_mul_assoc, torusT_one_sq, smul_smul]
      congr 1
      rw [← pow_succ]
      congr 1
      omega

/-- At `a=1`, `Tr(T^k) = (∑ u)^k`. -/
lemma torusT_one_trace_pow (ζ : ℂ) (k : ℕ) (hk : 1 ≤ k) :
    Matrix.trace ((torusT 1 ζ 1)^k) = (∑ b, torusU ζ b)^k := by
  rw [torusT_one_pow ζ k hk, Matrix.trace_smul, smul_eq_mul]
  have htrace : Matrix.trace (torusT 1 ζ 1) = ∑ b, torusU ζ b := by
    simp [Matrix.trace, torusT_one_apply]
  rw [htrace, ← pow_succ, Nat.sub_add_cancel hk]

/-- The row sum is `(1+ζ)^2`. -/
lemma torusU_sum (ζ : ℂ) : (∑ b, torusU ζ b) = (1 + ζ)^2 := by
  let g : Bool × Bool → ℂ := fun p => (if p.1 then ζ else 1) * (if p.2 then ζ else 1)
  have h : ∑ b : Fin 2 → Bool, torusU ζ b = ∑ p : Bool × Bool, g p := by
    apply Fintype.sum_equiv (finTwoArrowEquiv Bool)
    intro b
    simp [torusU, g, finTwoArrowEquiv]
  rw [h, Fintype.sum_prod_type]
  simp [g, Fintype.sum_bool]
  ring

/-- **At `a=1`, the torus partition function is `(1+ζ)^(2(n+1))`.** -/
lemma isingPartitionFun_torusEdges_one (n : ℕ) (ζ : ℂ) :
    isingPartitionFun (torusEdges 1 n 1) ζ = (1 + ζ)^(2*(n+1)) := by
  rw [isingPartitionFun_torusEdges_eq_trace]
  rw [torusT_one_trace_pow ζ (n+1) (by omega), torusU_sum]
  rw [pow_mul]

/-- **At `a=1`, the torus polynomial is `(1+X)^(2(n+1))`.** -/
lemma isingPolynomial_torusEdges_one (n : ℕ) :
    isingPolynomial (torusEdges 1 n 1) = (1 + X)^(2*(n+1)) := by
  apply Polynomial.funext
  intro ζ
  rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
    isingPolynomial_eval]
  exact isingPartitionFun_torusEdges_one n ζ

/-- **At `a=1`, the positive-root count is zero.** -/
lemma posRootCount_one (n : ℕ) : posRootCount n 1 = 0 := by
  unfold posRootCount
  rw [isingPolynomial_torusEdges_one]
  rw [show (1 + X : Polynomial ℂ) = X + C 1 by simp [add_comm]]
  rw [Polynomial.roots_pow, Polynomial.roots_X_add_C]
  simp

/-- The polynomial has real coefficients, so evaluation at `-i` is the conjugate of
evaluation at `i`. -/
lemma isingPolynomial_eval_neg_I {V : Type*} [DecidableEq V] [Fintype V]
    (L : List (V × V × ℝ)) :
    (isingPolynomial L).eval (-Complex.I) = starRingEnd ℂ ((isingPolynomial L).eval Complex.I) := by
  unfold isingPolynomial
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [map_mul, Complex.conj_ofReal, map_pow, Complex.conj_I]

/-- A unit-modulus root on the imaginary axis is `±i`. -/
lemma root_eq_I_or_neg_I_of_re_zero (n : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {ζ : ℂ} (hζ : ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots) (hre : ζ.re = 0) :
    ζ = Complex.I ∨ ζ = -Complex.I := by
  have hnorm : ‖ζ‖ = 1 := torusEdges_roots_norm 1 n a ha0 ha1 hζ
  have hsq : ζ.re^2 + ζ.im^2 = 1 := by
    have h1 : Complex.normSq ζ = ‖ζ‖^2 := Complex.normSq_eq_norm_sq ζ
    rw [Complex.normSq_apply, hnorm] at h1
    norm_num at h1
    nlinarith
  have him : ζ.im = 1 ∨ ζ.im = -1 := by
    have : ζ.im^2 = 1 := by nlinarith
    exact sq_eq_one_iff.mp this
  rcases him with h | h
  · left; apply Complex.ext <;> simp [hre, h]
  · right; apply Complex.ext <;> simp [hre, h]

/-- `Q_n(-i,a) ≠ 0` above `a_c*`. -/
lemma isingPolynomial_eval_neg_I_ne_zero_of_gt_acStar (n : ℕ) {a : ℝ}
    (ha : acStar < a) (ha1 : a < 1) :
    (isingPolynomial (torusEdges 1 n a)).eval (-Complex.I) ≠ 0 := by
  rw [isingPolynomial_eval_neg_I]
  exact (map_ne_zero (starRingEnd ℂ)).mpr
    (isingPolynomial_eval_I_ne_zero_of_gt_acStar n ha ha1)

set_option maxHeartbeats 2000000 in
/-- **The `[a_c*+ε,1]` passage.** For every `a₁` with `a_c* < a₁ < 1`, the positive-root
count vanishes on `[a₁,1]`. -/
theorem posRootCount_eq_zero_of_gt_acStar (n : ℕ) {a₁ : ℝ} (ha₁ : acStar < a₁)
    (ha₁_lt : a₁ < 1) :
    ∀ a ∈ Set.Icc a₁ 1, posRootCount n a = 0 := by
  have hno : ∀ a ∈ Set.Icc a₁ 1,
      ∀ ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots, ζ.re ≠ 0 := by
    intro a ha ζ hζ hre
    by_cases ha1 : a < 1
    · have hroot := root_eq_I_or_neg_I_of_re_zero n (le_trans acStar_pos.le (le_trans ha₁.le ha.1)) ha.2 hζ hre
      rcases hroot with rfl | rfl
      · have hne := isingPolynomial_eval_I_ne_zero_of_gt_acStar n
          (lt_of_lt_of_le ha₁ ha.1) ha1
        exact hne (by simpa [Polynomial.IsRoot] using isRoot_of_mem_roots hζ)
      · have hne := isingPolynomial_eval_neg_I_ne_zero_of_gt_acStar n
          (lt_of_lt_of_le ha₁ ha.1) ha1
        exact hne (by simpa [Polynomial.IsRoot] using isRoot_of_mem_roots hζ)
    · have haeq : a = 1 := le_antisymm ha.2 (le_of_not_gt ha1)
      subst haeq
      have hroot : ζ = -1 := by
        rw [isingPolynomial_torusEdges_one] at hζ
        rw [show (1 + X : Polynomial ℂ) = X + C 1 by simp [add_comm],
          Polynomial.roots_pow, Polynomial.roots_X_add_C] at hζ
        simpa using hζ
      rw [hroot] at hre
      norm_num at hre
  have hconst := posRootCount_const_of_forall_re_ne_zero n (a₁ := a₁) (a₂ := 1)
    (lt_trans acStar_pos ha₁) le_rfl ha₁_lt.le hno
  have h1 : posRootCount n 1 = 0 := posRootCount_one n
  have hbase : posRootCount n a₁ = 0 := by
    have := hconst 1 ⟨ha₁_lt.le, le_rfl⟩
    rw [h1] at this
    exact this.symm
  intro a ha
  rw [hconst a ha, hbase]

/-! ### The `a₀ = 0` edge case: the degenerate transfer matrix

At `a = 0` the row transfer matrix `torusT 1 ζ 0` is diagonal with entries `1, 0, 0, ζ²` in the
`(c00, c10, c01, c11)` basis, so every `2×(n+1)` partition function collapses to `1 + ζ^(2(n+1))`.
This gives the missing endpoint of the M1/M3 analysis: `a₀ = 0` lies outside the hypotheses of
`roots_eventually_close_of_mem_Ioc` and `posRootCount_eventually_const_of_le_one`.
-/

/-- At `a = 0` the symmetric block is diagonal with entries `1, 0, ζ²`. -/
lemma torusT_sym_zero (ζ : ℂ) :
    torusT_sym 0 ζ = Matrix.diagonal ![1, 0, ζ ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusT_sym, Matrix.diagonal]

/-- The antisymmetric eigenvalue vanishes at `a = 0`. -/
lemma torusT_antisymEigen_zero (ζ : ℂ) : torusT_antisymEigen 0 ζ = 0 := by
  simp [torusT_antisymEigen]

/-- **At `a = 0`, the torus partition function is `1 + ζ^(2(n+1))`.** -/
theorem isingPartitionFun_torusEdges_zero (n : ℕ) (ζ : ℂ) :
    isingPartitionFun (torusEdges 1 n 0) ζ = 1 + ζ ^ (2 * (n + 1)) := by
  rw [isingPartitionFun_torusEdges_2xn_eq, torusT_antisymEigen_zero,
    zero_pow (by omega : n + 1 ≠ 0)]
  rw [torusT_symTrace, torusT_sym_zero, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rw [Fin.sum_univ_three]
  simp only [Pi.pow_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_pow, zero_pow (by omega : n + 1 ≠ 0), add_zero]
  rw [← pow_mul]

/-- **At `a = 0`, the torus polynomial is `1 + X^(2(n+1))`.** -/
theorem isingPolynomial_torusEdges_zero (n : ℕ) :
    isingPolynomial (torusEdges 1 n 0) = 1 + X ^ (2 * (n + 1)) := by
  apply Polynomial.funext
  intro ζ
  rw [isingPolynomial_eval, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X]
  exact isingPartitionFun_torusEdges_zero n ζ

/-- **The `a = 0` polynomial is `X^(2(n+1)) - C (-1)`.** -/
lemma isingPolynomial_torusEdges_zero_eq (n : ℕ) :
    isingPolynomial (torusEdges 1 n 0) = X ^ (2 * (n + 1)) - C (-1) := by
  rw [isingPolynomial_torusEdges_zero, map_neg, C_1, sub_neg_eq_add, add_comm]

/-- Membership in the root set at `a = 0`: the `2(n+1)`-th roots of `-1`. -/
lemma mem_roots_torusEdges_zero_iff (n : ℕ) {ζ : ℂ} :
    ζ ∈ (isingPolynomial (torusEdges 1 n 0)).roots ↔ ζ ^ (2 * (n + 1)) = -1 := by
  rw [isingPolynomial_torusEdges_zero_eq]
  rw [Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (by omega) (-1))]
  simp [Polynomial.IsRoot, add_eq_zero_iff_eq_neg]

/-- The root multiset at `a = 0` has the full degree. -/
lemma roots_torusEdges_zero_card (n : ℕ) :
    (isingPolynomial (torusEdges 1 n 0)).roots.card = 2 * (n + 1) := by
  rw [← (IsAlgClosed.splits (isingPolynomial (torusEdges 1 n 0))).natDegree_eq_card_roots,
    isingPolynomial_natDegree]
  simp

/-- The root multiset at `a = 0` is a set (the polynomial is separable). -/
lemma roots_torusEdges_zero_nodup (n : ℕ) :
    (isingPolynomial (torusEdges 1 n 0)).roots.Nodup := by
  rw [isingPolynomial_torusEdges_zero_eq]
  refine nodup_roots (separable_X_pow_sub_C (-1) ?_ (by norm_num))
  rw [Nat.cast_ne_zero]
  omega

/-- Negation preserves the root set at `a = 0`. -/
lemma neg_mem_roots_torusEdges_zero (n : ℕ) {ζ : ℂ}
    (hζ : ζ ∈ (isingPolynomial (torusEdges 1 n 0)).roots) :
    -ζ ∈ (isingPolynomial (torusEdges 1 n 0)).roots := by
  rw [mem_roots_torusEdges_zero_iff] at hζ ⊢
  rw [neg_pow, hζ]
  rw [Even.neg_one_pow (even_two_mul (n + 1)), one_mul]

/-- Evaluation of the `a = 0` polynomial at a square root of `-1`. -/
lemma eval_torusEdges_zero_of_sq_neg_one (n : ℕ) {ζ : ℂ} (hζ : ζ ^ 2 = -1) :
    (isingPolynomial (torusEdges 1 n 0)).eval ζ = 1 + (-1) ^ (n + 1) := by
  rw [isingPolynomial_torusEdges_zero, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [pow_mul, hζ]

/-- Evaluation at `i` of the `a = 0` polynomial. -/
lemma eval_torusEdges_zero_I (n : ℕ) :
    (isingPolynomial (torusEdges 1 n 0)).eval Complex.I = 1 + (-1) ^ (n + 1) :=
  eval_torusEdges_zero_of_sq_neg_one n Complex.I_sq

/-- Evaluation at `-i` of the `a = 0` polynomial. -/
lemma eval_torusEdges_zero_neg_I (n : ℕ) :
    (isingPolynomial (torusEdges 1 n 0)).eval (-Complex.I) = 1 + (-1) ^ (n + 1) := by
  refine eval_torusEdges_zero_of_sq_neg_one n ?_
  rw [neg_sq, Complex.I_sq]

/-- A zero of the `a = 0` polynomial on the imaginary axis is `±i`. -/
lemma eq_I_or_neg_I_of_mem_roots_zero (n : ℕ) {ζ : ℂ}
    (hζ : ζ ∈ (isingPolynomial (torusEdges 1 n 0)).roots) (hre : ζ.re = 0) :
    ζ = Complex.I ∨ ζ = -Complex.I :=
  root_eq_I_or_neg_I_of_re_zero n le_rfl zero_le_one hζ hre

/-- **`i` and `-i` are distinct.** -/
lemma complex_I_ne_neg_I : Complex.I ≠ -Complex.I := by
  intro h
  have h' := congrArg Complex.im h
  simp [Complex.neg_im] at h'
  norm_num at h'

/-! #### The root count at `a = 0`

The zeros of `1 + X^(2(n+1))` are the `2(n+1)`-th roots of `-1`. Negation is a fixed-point-free
involution of the root set that swaps `{Re > 0}` with `{Re < 0}`, so the two one-sided counts
agree and the total is `2 N₊ + #{Re = 0}`. The roots on the imaginary axis are exactly `±i` when
`n` is even, and there are none when `n` is odd. Hence

`posRootCount n 0 = n + 1` for odd `n`, and `posRootCount n 0 = n` for even `n`.

(Note: this is twice the value `(n+1)/2` for odd `n` suggested by the counting heuristic in
`preprints/16_torus_arc_threshold/notes/P1_formalization_scope.md`; the degree is `2(n+1)` and
exactly half of the roots have positive real part when none lies on the axis.)
-/

/-- **At most two roots at `a = 0` lie on the imaginary axis.** -/
lemma filter_re_zero_torusEdges_zero_card_le_two (n : ℕ) :
    ((isingPolynomial (torusEdges 1 n 0)).roots.filter (fun ζ : ℂ => ζ.re = 0)).card ≤ 2 := by
  classical
  set Z := (isingPolynomial (torusEdges 1 n 0)).roots.filter (fun ζ : ℂ => ζ.re = 0) with hZ
  have hnd : Z.Nodup := (roots_torusEdges_zero_nodup n).filter _
  have hsub : Z.toFinset ⊆ ({Complex.I, -Complex.I} : Finset ℂ) := by
    intro ζ hζ
    rw [Multiset.mem_toFinset] at hζ
    obtain ⟨hroot, hre⟩ := Multiset.mem_filter.mp hζ
    rcases eq_I_or_neg_I_of_mem_roots_zero n hroot hre with h | h
    · simp [h]
    · simp [h]
  calc Z.card = Z.toFinset.card := (Multiset.toFinset_card_of_nodup hnd).symm
    _ ≤ ({Complex.I, -Complex.I} : Finset ℂ).card := Finset.card_le_card hsub
    _ = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [complex_I_ne_neg_I]), Finset.card_singleton]

/-- **No root at `a = 0` lies on the imaginary axis when `n + 1` is even.** -/
lemma filter_re_zero_torusEdges_zero_card_eq_zero (n : ℕ) (hm : Even (n + 1)) :
    ((isingPolynomial (torusEdges 1 n 0)).roots.filter (fun ζ : ℂ => ζ.re = 0)).card = 0 := by
  classical
  have hne : ∀ ζ : ℂ, ζ ∉ (isingPolynomial (torusEdges 1 n 0)).roots.filter
      (fun ζ : ℂ => ζ.re = 0) := by
    intro ζ hζ
    obtain ⟨hroot, hre⟩ := Multiset.mem_filter.mp hζ
    have hzero : ∀ c : ℂ, c ^ 2 = -1 → (isingPolynomial (torusEdges 1 n 0)).eval c ≠ 0 := by
      intro c hc
      rw [eval_torusEdges_zero_of_sq_neg_one n hc, Even.neg_one_pow hm]
      norm_num
    rcases eq_I_or_neg_I_of_mem_roots_zero n hroot hre with h | h
    · subst h
      exact hzero Complex.I Complex.I_sq (by simpa [Polynomial.IsRoot] using Polynomial.isRoot_of_mem_roots hroot)
    · subst h
      have hsq : (-Complex.I : ℂ) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
      exact hzero (-Complex.I) hsq (by simpa [Polynomial.IsRoot] using Polynomial.isRoot_of_mem_roots hroot)
  exact Multiset.card_eq_zero.mpr (Multiset.eq_zero_of_forall_notMem hne)

/-- **Exactly two roots at `a = 0` lie on the imaginary axis when `n + 1` is odd.** -/
lemma filter_re_zero_torusEdges_zero_card_eq_two (n : ℕ) (hm : Odd (n + 1)) :
    ((isingPolynomial (torusEdges 1 n 0)).roots.filter (fun ζ : ℂ => ζ.re = 0)).card = 2 := by
  classical
  set Z := (isingPolynomial (torusEdges 1 n 0)).roots.filter (fun ζ : ℂ => ζ.re = 0) with hZ
  have hnd : Z.Nodup := (roots_torusEdges_zero_nodup n).filter _
  have hIZ : Complex.I ∈ Z := by
    rw [hZ]
    refine Multiset.mem_filter.mpr ⟨?_, by simp⟩
    rw [Polynomial.mem_roots (isingPolynomial_monic _).ne_zero, Polynomial.IsRoot,
      eval_torusEdges_zero_I, Odd.neg_one_pow hm]
    norm_num
  have hnIZ : -Complex.I ∈ Z := by
    rw [hZ]
    refine Multiset.mem_filter.mpr ⟨?_, by simp⟩
    rw [Polynomial.mem_roots (isingPolynomial_monic _).ne_zero, Polynomial.IsRoot,
      eval_torusEdges_zero_neg_I, Odd.neg_one_pow hm]
    norm_num
  have hpair : ({Complex.I, -Complex.I} : Finset ℂ) ⊆ Z.toFinset := by
    intro ζ hζ
    rw [Multiset.mem_toFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hζ
    rcases hζ with rfl | rfl
    · exact hIZ
    · exact hnIZ
  have hge : 2 ≤ Z.card := by
    have h2 : ({Complex.I, -Complex.I} : Finset ℂ).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [complex_I_ne_neg_I]), Finset.card_singleton]
    calc 2 = ({Complex.I, -Complex.I} : Finset ℂ).card := h2.symm
      _ ≤ Z.toFinset.card := Finset.card_le_card hpair
      _ = Z.card := Multiset.toFinset_card_of_nodup hnd
  exact le_antisymm (filter_re_zero_torusEdges_zero_card_le_two n) hge

/-- **The positive count at `a = 0` equals the negative count.** -/
lemma card_filter_pos_eq_card_filter_neg_torusEdges_zero (n : ℕ) :
    ((isingPolynomial (torusEdges 1 n 0)).roots.filter (fun ζ : ℂ => 0 < ζ.re)).card
      = ((isingPolynomial (torusEdges 1 n 0)).roots.filter (fun ζ : ℂ => ζ.re < 0)).card := by
  classical
  set R := (isingPolynomial (torusEdges 1 n 0)).roots with hR
  set S := R.toFinset with hS
  have hnd : R.Nodup := roots_torusEdges_zero_nodup n
  have hbridge : ∀ P : ℂ → Prop, (R.filter P).card = (S.filter P).card := by
    intro P
    rw [← Multiset.toFinset_card_of_nodup (hnd.filter P), hS, Multiset.toFinset_filter]
  rw [hbridge (fun ζ : ℂ => 0 < ζ.re), hbridge (fun ζ : ℂ => ζ.re < 0)]
  refine Finset.card_bij (fun ζ (_ : ζ ∈ S.filter (fun ζ : ℂ => 0 < ζ.re)) => -ζ) ?_ ?_ ?_
  · intro ζ hζ
    obtain ⟨hζS, hζre⟩ := Finset.mem_filter.mp hζ
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [hS, Multiset.mem_toFinset] at hζS ⊢
      exact neg_mem_roots_torusEdges_zero n hζS
    · have : (-ζ).re = -ζ.re := Complex.neg_re ζ
      rw [this]; linarith
  · intro ζ₁ _ ζ₂ _ h
    simpa using h
  · intro b hb
    obtain ⟨hbS, hbre⟩ := Finset.mem_filter.mp hb
    refine ⟨-b, ?_, by simp⟩
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [hS, Multiset.mem_toFinset] at hbS ⊢
      exact neg_mem_roots_torusEdges_zero n hbS
    · have : (-b).re = -b.re := Complex.neg_re b
      rw [this]; linarith

set_option maxHeartbeats 800000 in
/-- **The positive-root count at `a = 0` when `n` is even.** The roots `±i` lie on the imaginary
axis and are not counted, so the count is `n`. -/
theorem posRootCount_zero_of_even (n : ℕ) (hn : Even n) : posRootCount n 0 = n := by
  classical
  set R := (isingPolynomial (torusEdges 1 n 0)).roots with hR
  set S := R.toFinset with hS
  have hnd : R.Nodup := roots_torusEdges_zero_nodup n
  have hScard : S.card = 2 * (n + 1) := by
    rw [hS, Multiset.toFinset_card_of_nodup hnd, hR, roots_torusEdges_zero_card]
  have hbridge : ∀ P : ℂ → Prop, (R.filter P).card = (S.filter P).card := by
    intro P
    rw [← Multiset.toFinset_card_of_nodup (hnd.filter P), hS, Multiset.toFinset_filter]
  have hcount : posRootCount n 0 = (S.filter (fun ζ : ℂ => 0 < ζ.re)).card := by
    show (R.filter (fun ζ : ℂ => 0 < ζ.re)).card = _
    exact hbridge _
  have hZ : (S.filter (fun ζ : ℂ => ζ.re = 0)).card = 2 := by
    rw [← hbridge (fun ζ : ℂ => ζ.re = 0)]
    exact filter_re_zero_torusEdges_zero_card_eq_two n hn.add_one
  have hAB : (S.filter (fun ζ : ℂ => 0 < ζ.re)).card
      = (S.filter (fun ζ : ℂ => ζ.re < 0)).card := by
    rw [← hbridge (fun ζ : ℂ => 0 < ζ.re), ← hbridge (fun ζ : ℂ => ζ.re < 0)]
    exact card_filter_pos_eq_card_filter_neg_torusEdges_zero n
  have hpart : S.card = (S.filter (fun ζ : ℂ => 0 < ζ.re)).card
      + (S.filter (fun ζ : ℂ => ζ.re = 0)).card
      + (S.filter (fun ζ : ℂ => ζ.re < 0)).card := by
    have h1 : (S.filter (fun ζ : ℂ => ζ.re = 0)).card
        + (S.filter (fun ζ : ℂ => ¬ ζ.re = 0)).card = S.card :=
      Finset.card_filter_add_card_filter_not _
    have h2 : S.filter (fun ζ : ℂ => ¬ ζ.re = 0)
        = S.filter (fun ζ : ℂ => 0 < ζ.re) ∪ S.filter (fun ζ : ℂ => ζ.re < 0) := by
      ext ζ
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hζ, hne⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨hζ, h⟩
        · exact Or.inl ⟨hζ, h⟩
      · rintro (⟨hζ, h⟩ | ⟨hζ, h⟩)
        · exact ⟨hζ, ne_of_gt h⟩
        · exact ⟨hζ, ne_of_lt h⟩
    have hdisj : Disjoint (S.filter (fun ζ : ℂ => 0 < ζ.re))
        (S.filter (fun ζ : ℂ => ζ.re < 0)) := by
      rw [Finset.disjoint_left]
      intro ζ hζ hζ'
      simp only [Finset.mem_filter] at hζ hζ'
      linarith [hζ.2, hζ'.2]
    rw [h2, Finset.card_union_of_disjoint hdisj] at h1
    omega
  rw [hcount]
  omega

set_option maxHeartbeats 800000 in
/-- **The positive-root count at `a = 0` when `n` is odd.** No root lies on the imaginary axis, so
the count is `n + 1`. -/
theorem posRootCount_zero_of_odd (n : ℕ) (hn : Odd n) : posRootCount n 0 = n + 1 := by
  classical
  set R := (isingPolynomial (torusEdges 1 n 0)).roots with hR
  set S := R.toFinset with hS
  have hnd : R.Nodup := roots_torusEdges_zero_nodup n
  have hScard : S.card = 2 * (n + 1) := by
    rw [hS, Multiset.toFinset_card_of_nodup hnd, hR, roots_torusEdges_zero_card]
  have hbridge : ∀ P : ℂ → Prop, (R.filter P).card = (S.filter P).card := by
    intro P
    rw [← Multiset.toFinset_card_of_nodup (hnd.filter P), hS, Multiset.toFinset_filter]
  have hcount : posRootCount n 0 = (S.filter (fun ζ : ℂ => 0 < ζ.re)).card := by
    show (R.filter (fun ζ : ℂ => 0 < ζ.re)).card = _
    exact hbridge _
  have hZ : (S.filter (fun ζ : ℂ => ζ.re = 0)).card = 0 := by
    rw [← hbridge (fun ζ : ℂ => ζ.re = 0)]
    exact filter_re_zero_torusEdges_zero_card_eq_zero n hn.add_one
  have hAB : (S.filter (fun ζ : ℂ => 0 < ζ.re)).card
      = (S.filter (fun ζ : ℂ => ζ.re < 0)).card := by
    rw [← hbridge (fun ζ : ℂ => 0 < ζ.re), ← hbridge (fun ζ : ℂ => ζ.re < 0)]
    exact card_filter_pos_eq_card_filter_neg_torusEdges_zero n
  have hpart : S.card = (S.filter (fun ζ : ℂ => 0 < ζ.re)).card
      + (S.filter (fun ζ : ℂ => ζ.re = 0)).card
      + (S.filter (fun ζ : ℂ => ζ.re < 0)).card := by
    have h1 : (S.filter (fun ζ : ℂ => ζ.re = 0)).card
        + (S.filter (fun ζ : ℂ => ¬ ζ.re = 0)).card = S.card :=
      Finset.card_filter_add_card_filter_not _
    have h2 : S.filter (fun ζ : ℂ => ¬ ζ.re = 0)
        = S.filter (fun ζ : ℂ => 0 < ζ.re) ∪ S.filter (fun ζ : ℂ => ζ.re < 0) := by
      ext ζ
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hζ, hne⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨hζ, h⟩
        · exact Or.inl ⟨hζ, h⟩
      · rintro (⟨hζ, h⟩ | ⟨hζ, h⟩)
        · exact ⟨hζ, ne_of_gt h⟩
        · exact ⟨hζ, ne_of_lt h⟩
    have hdisj : Disjoint (S.filter (fun ζ : ℂ => 0 < ζ.re))
        (S.filter (fun ζ : ℂ => ζ.re < 0)) := by
      rw [Finset.disjoint_left]
      intro ζ hζ hζ'
      simp only [Finset.mem_filter] at hζ hζ'
      linarith [hζ.2, hζ'.2]
    rw [h2, Finset.card_union_of_disjoint hdisj] at h1
    omega
  rw [hcount]
  omega

/-- **The positive-root count at `a = 0`**: `n + 1` for odd `n`, `n` for even `n`. -/
theorem posRootCount_zero (n : ℕ) : posRootCount n 0 = 2 * ((n + 1) / 2) := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [posRootCount_zero_of_even n hn]
    obtain ⟨k, hk⟩ := hn
    rw [hk]
    omega
  · rw [posRootCount_zero_of_odd n hn]
    obtain ⟨k, hk⟩ := hn
    rw [hk]
    omega

/-! #### Local constancy from the right at `a₀ = 0`

The Rouché core `posRootCount_eventually_const_aux` only needs `0 ≤ a₀`, and root closeness holds
on the right filter `𝓝[Set.Ioi a₀] a₀`. For odd `n` there is no zero on the imaginary axis at
`a = 0`, so the hypothesis `hno` is available and the count is locally constant from the right,
with the explicit value `n + 1`. For even `n` the zeros `±i` sit on the axis and `hno` fails;
that is the genuine degenerate obstruction and no local-constancy claim is made there.
-/

set_option maxHeartbeats 1000000 in
/-- **Roots move continuously from the right.** The right-filter version of
`roots_eventually_close_of_mem_Ioc`, valid down to `a₀ = 0`. -/
theorem roots_eventually_close_of_mem_Ioi (n : ℕ) {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : a₀ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[Set.Ioi a₀] a₀, ∀ ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots,
      ∃ ζ₀ ∈ (isingPolynomial (torusEdges 1 n a₀)).roots, ‖ζ - ζ₀‖ < ε := by
  set Q : ℝ → Polynomial ℂ := fun a => isingPolynomial (torusEdges 1 n a) with hQ
  set d := (Q a₀).natDegree with hd
  have hdeg (a : ℝ) : (Q a).natDegree = d := by
    rw [hd, hQ, isingPolynomial_natDegree, isingPolynomial_natDegree]
  have hεd : 0 < ε ^ d := pow_pos hε d
  have hsmall := eventually_sum_coeff_diff_lt n a₀ hεd
  have hI : ∀ᶠ a in 𝓝[Set.Ioi a₀] a₀, a ∈ Set.Ioc a₀ 1 := by
    have h1 : Set.Ioi a₀ ∈ 𝓝[Set.Ioi a₀] a₀ := self_mem_nhdsWithin
    have h2 : Set.Iio (1 : ℝ) ∈ 𝓝[Set.Ioi a₀] a₀ :=
      nhdsWithin_le_nhds (Iio_mem_nhds ha₁)
    filter_upwards [h1, h2] with a h1a h2a
    exact ⟨h1a, le_of_lt h2a⟩
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, hI] with a hsum ha
  intro ζ hζ
  by_contra hcon
  push Not at hcon
  have hfar : ∀ r ∈ (Q a₀).roots, ε ≤ ‖ζ - r‖ := fun r hr => hcon r hr
  have hmonic : (Q a₀).Monic := isingPolynomial_monic _
  have hlow : ε ^ d ≤ ‖(Q a₀).eval ζ‖ :=
    pow_natDegree_le_norm_eval_of_far hmonic hε.le hfar
  have hζnorm : ‖ζ‖ = 1 :=
    torusEdges_roots_norm 1 n a (le_trans ha₀ ha.1.le) ha.2 hζ
  have hζeval : (Q a).eval ζ = 0 := by
    have hroot : (Q a).IsRoot ζ := isRoot_of_mem_roots hζ
    simpa [Polynomial.IsRoot] using hroot
  have hdiff := norm_eval_sub_le_sum_coeff (p := Q a₀) (q := Q a) (ζ := ζ) (d := d)
    (by rw [hdeg]) (by rw [hdeg])
  have hsum' : ∑ k ∈ Finset.range (d + 1),
      ‖(Q a).coeff k - (Q a₀).coeff k‖ * ‖ζ‖ ^ k < ε ^ d := by
    simpa [hζnorm] using hsum
  have hsum'' : ∑ k ∈ Finset.range (d + 1),
      ‖(Q a₀).coeff k - (Q a).coeff k‖ * ‖ζ‖ ^ k < ε ^ d := by
    simpa [norm_sub_rev] using hsum'
  have hlt : ‖(Q a₀).eval ζ‖ < ε ^ d := by
    calc ‖(Q a₀).eval ζ‖ = ‖(Q a₀).eval ζ - (Q a).eval ζ‖ := by rw [hζeval, sub_zero]
      _ ≤ ∑ k ∈ Finset.range (d + 1),
            ‖(Q a₀).coeff k - (Q a).coeff k‖ * ‖ζ‖ ^ k := hdiff
      _ < ε ^ d := hsum''
  exact not_lt_of_ge hlow hlt

set_option maxHeartbeats 2000000 in
/-- **M1 with a right-hand filter.** If no zero of `Q_n(·,a₀)` lies on the imaginary axis, then
the positive-real-part count is constant on a right-neighbourhood of `a₀ ∈ [0,1)`. -/
theorem posRootCount_eventually_const_of_Ioi (n : ℕ) {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : a₀ < 1)
    (hno : ∀ ζ ∈ (isingPolynomial (torusEdges 1 n a₀)).roots, ζ.re ≠ 0) :
    ∀ᶠ a in 𝓝[Set.Ioi a₀] a₀, posRootCount n a = posRootCount n a₀ :=
  posRootCount_eventually_const_aux n ha₀ ha₁.le hno
    (fun _ε hε => roots_eventually_close_of_mem_Ioi n ha₀ ha₁ hε)
    (fun _η hη => (eventually_sum_coeff_diff_lt n a₀ hη).filter_mono nhdsWithin_le_nhds)

/-- **M1 at the left endpoint `a₀ = 0`.** -/
theorem posRootCount_eventually_const_zero (n : ℕ)
    (hno : ∀ ζ ∈ (isingPolynomial (torusEdges 1 n 0)).roots, ζ.re ≠ 0) :
    ∀ᶠ a in 𝓝[Set.Ioi 0] 0, posRootCount n a = posRootCount n 0 :=
  posRootCount_eventually_const_of_Ioi n le_rfl zero_lt_one hno

/-- **No zero at `a = 0` lies on the imaginary axis when `n` is odd.** -/
theorem no_roots_re_zero_torusEdges_zero_of_odd (n : ℕ) (hn : Odd n) :
    ∀ ζ ∈ (isingPolynomial (torusEdges 1 n 0)).roots, ζ.re ≠ 0 := by
  intro ζ hroot hre
  have hne : ∀ c : ℂ, c ^ 2 = -1 → (isingPolynomial (torusEdges 1 n 0)).eval c ≠ 0 := by
    intro c hc
    rw [eval_torusEdges_zero_of_sq_neg_one n hc, Even.neg_one_pow hn.add_one]
    norm_num
  rcases eq_I_or_neg_I_of_mem_roots_zero n hroot hre with h | h
  · subst h
    exact hne Complex.I Complex.I_sq (by simpa [Polynomial.IsRoot] using Polynomial.isRoot_of_mem_roots hroot)
  · subst h
    have hsq : (-Complex.I : ℂ) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
    exact hne (-Complex.I) hsq (by simpa [Polynomial.IsRoot] using Polynomial.isRoot_of_mem_roots hroot)

set_option maxHeartbeats 2000000 in
/-- **M1 for odd `n` at `a = 0`.** The positive-root count is constant on a right-neighbourhood
of `0` and equals `n + 1` there. -/
theorem posRootCount_eventually_eq_of_odd (n : ℕ) (hn : Odd n) :
    ∀ᶠ a in 𝓝[Set.Ioi 0] 0, posRootCount n a = n + 1 := by
  filter_upwards [posRootCount_eventually_const_zero n (no_roots_re_zero_torusEdges_zero_of_odd n hn)]
    with a ha
  rw [ha, posRootCount_zero_of_odd n hn]

/-- **The degenerate obstruction at `a = 0` for even `n`: `i` is a zero.** -/
theorem eval_torusEdges_zero_I_eq_zero_of_even (n : ℕ) (hn : Even n) :
    (isingPolynomial (torusEdges 1 n 0)).eval Complex.I = 0 := by
  rw [eval_torusEdges_zero_I, Odd.neg_one_pow hn.add_one]
  norm_num

/-- **The degenerate obstruction at `a = 0` for even `n`: `-i` is a zero.** -/
theorem eval_torusEdges_zero_neg_I_eq_zero_of_even (n : ℕ) (hn : Even n) :
    (isingPolynomial (torusEdges 1 n 0)).eval (-Complex.I) = 0 := by
  rw [eval_torusEdges_zero_neg_I, Odd.neg_one_pow hn.add_one]
  norm_num

/-- **For even `n` the zeros `±i` lie on the imaginary axis at `a = 0`.** This is the genuine
obstruction to the Rouché argument at the left endpoint: the hypothesis `hno` of
`posRootCount_eventually_const_zero` fails. -/
theorem roots_torusEdges_zero_I_mem_of_even (n : ℕ) (hn : Even n) :
    Complex.I ∈ (isingPolynomial (torusEdges 1 n 0)).roots ∧
      -Complex.I ∈ (isingPolynomial (torusEdges 1 n 0)).roots := by
  constructor
  · rw [Polynomial.mem_roots (isingPolynomial_monic _).ne_zero, Polynomial.IsRoot]
    exact eval_torusEdges_zero_I_eq_zero_of_even n hn
  · rw [Polynomial.mem_roots (isingPolynomial_monic _).ne_zero, Polynomial.IsRoot]
    exact eval_torusEdges_zero_neg_I_eq_zero_of_even n hn

/-- **The hypothesis `hno` genuinely fails at `a = 0` for even `n`.** -/
theorem exists_root_re_zero_torusEdges_zero_of_even (n : ℕ) (hn : Even n) :
    ∃ ζ ∈ (isingPolynomial (torusEdges 1 n 0)).roots, ζ.re = 0 :=
  ⟨Complex.I, (roots_torusEdges_zero_I_mem_of_even n hn).1, by simp⟩

/-- **The hypothesis `hno` genuinely fails at `a = 0` for even `n`** (negated form). -/
theorem not_forall_re_ne_zero_torusEdges_zero_of_even (n : ℕ) (hn : Even n) :
    ¬ ∀ ζ ∈ (isingPolynomial (torusEdges 1 n 0)).roots, ζ.re ≠ 0 := by
  intro h
  obtain ⟨ζ, hζ, hre⟩ := exists_root_re_zero_torusEdges_zero_of_even n hn
  exact h ζ hζ hre

end SteinGate
