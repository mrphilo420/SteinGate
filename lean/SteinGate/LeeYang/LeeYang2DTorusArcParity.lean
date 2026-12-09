/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# P16: parity of the Lee–Yang positive-root count

For `a ∈ [0,1]` the torus partition polynomial `Q_n(·,a) = isingPolynomial (torusEdges 1 n a)`
has real coefficients, so its root multiset is invariant under complex conjugation. A conjugate
pair has equal real parts and contributes `0` or `2` to `posRootCount`; the only real root with
positive real part would be `ζ = 1`, and `Q_n(1,a) = isingZ (torusEdges 1 n a) > 0` excludes it.
Hence `posRootCount n a` is **even** for every `a ∈ [0,1]`.

In particular, for even `n` the EGM-portfolio target `posRootCount n a = n + 1` is impossible at
*every* `a ∈ [0,1]`, not merely near `0` — see `hypothesis-pipeline/a3_falsification.md` for the
independent symbolic/numerical evidence that the true value near `0` is `n`.

## Roadmap

- ✔ `isingPolynomial_map_conj` — real coefficients.
- ✔ `roots_isingPolynomial_map_conj` — conjugation-invariant root multiset.
- ✔ `root_eq_one_or_neg_one_of_im_zero` — a real unit root is `±1`.
- ✔ `even_posRootCount_of_eval_one_ne_zero` — the parity lemma.
- ✔ `isingPolynomial_eval_one_torusEdges_ne_zero` — `Q_n(1,a) ≠ 0`.
- ✔ `even_posRootCount` — parity on all of `[0,1]`.
- ✔ `posRootCount_ne_odd`, `posRootCount_even_ne_succ` — the refutation.
-/
import SteinGate.LeeYang.LeeYang2DTorusArcContinuity

namespace SteinGate
open Polynomial Complex
open scoped BigOperators

/-- The torus partition polynomial has real coefficients. -/
theorem isingPolynomial_map_conj {V : Type*} [DecidableEq V] [Fintype V]
    (L : List (V × V × ℝ)) :
    (isingPolynomial L).map (starRingEnd ℂ) = isingPolynomial L := by
  unfold isingPolynomial
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Complex.conj_ofReal]

/-- The root multiset of the torus polynomial is invariant under complex conjugation. -/
theorem roots_isingPolynomial_map_conj (n : ℕ) (a : ℝ) :
    (isingPolynomial (torusEdges 1 n a)).roots.map (starRingEnd ℂ)
      = (isingPolynomial (torusEdges 1 n a)).roots := by
  have h := (IsAlgClosed.splits (isingPolynomial (torusEdges 1 n a))).roots_map
    (starRingEnd ℂ)
  rw [isingPolynomial_map_conj] at h
  exact h.symm

/-- A unit-modulus root on the real axis is `1` or `-1`. -/
theorem root_eq_one_or_neg_one_of_im_zero (n : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {ζ : ℂ} (hζ : ζ ∈ (isingPolynomial (torusEdges 1 n a)).roots) (him : ζ.im = 0) :
    ζ = 1 ∨ ζ = -1 := by
  have hnorm : ‖ζ‖ = 1 := torusEdges_roots_norm 1 n a ha0 ha1 hζ
  have hz : ζ = (ζ.re : ℂ) := Complex.ext rfl (by simp [him])
  have hnorm' : ‖ζ.re‖ = 1 := by
    rw [hz] at hnorm
    simpa using hnorm
  have habs : |ζ.re| = 1 := by
    rwa [Real.norm_eq_abs] at hnorm'
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp habs with h | h
  · left
    rw [hz, h]
    norm_num
  · right
    rw [hz, h]
    norm_num

/-- **Parity of the positive-root count.** For `a ∈ [0,1]`, if `Q_n(1,a) ≠ 0` then the number
of roots with positive real part is even: the torus polynomial has real coefficients, so its root
multiset is conjugation-invariant; a conjugate pair has equal real parts, and the only real root
of positive real part would be `ζ = 1`, excluded by the hypothesis. -/
theorem even_posRootCount_of_eval_one_ne_zero (n : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (h1 : (isingPolynomial (torusEdges 1 n a)).eval 1 ≠ 0) :
    Even (posRootCount n a) := by
  classical
  set p := isingPolynomial (torusEdges 1 n a) with hp
  have hroots : p.roots.map (starRingEnd ℂ) = p.roots := by
    rw [hp]
    exact roots_isingPolynomial_map_conj n a
  set S := p.roots.filter (fun z : ℂ => 0 < z.re) with hS
  have hpos : posRootCount n a = S.card := rfl
  rw [hpos]
  have hSmap : S.map (starRingEnd ℂ) = S := by
    rw [hS, Multiset.map_filter (f := starRingEnd ℂ)]
    · rw [hroots]
      apply Multiset.filter_congr
      intro z _
      constructor
      · rintro ⟨w, hw, rfl⟩
        rwa [Complex.conj_re]
      · intro hz
        exact ⟨(starRingEnd ℂ) z, by rwa [Complex.conj_re], conj_conj z⟩
    · intro x y hxy
      have := congrArg (starRingEnd ℂ) hxy
      simpa using this
  have hcount : ∀ z : ℂ, S.count ((starRingEnd ℂ) z) = S.count z := by
    intro z
    by_cases hz : z ∈ S
    · have h := Multiset.count_map_eq_count (starRingEnd ℂ) S
          (by intro x _ y _ hxy; have := congrArg (starRingEnd ℂ) hxy; simpa using this) z hz
      rwa [hSmap] at h
    · have hz' : (starRingEnd ℂ) z ∉ S := by
        intro hmem
        apply hz
        have hthis : (starRingEnd ℂ) ((starRingEnd ℂ) z) ∈ S.map (starRingEnd ℂ) :=
          Multiset.mem_map.mpr ⟨_, hmem, rfl⟩
        rw [hSmap] at hthis
        simpa using hthis
      rw [Multiset.count_eq_zero.mpr hz', Multiset.count_eq_zero.mpr hz]
  have hfix : ∀ z ∈ S, (starRingEnd ℂ) z ≠ z := by
    intro z hz hconj
    have hzroot : z ∈ p.roots := (Multiset.mem_filter.mp hz).1
    have hzre : 0 < z.re := (Multiset.mem_filter.mp hz).2
    have him : z.im = 0 := Complex.conj_eq_iff_im.mp hconj
    have hz1 : z = 1 ∨ z = -1 := by
      rw [hp] at hzroot
      exact root_eq_one_or_neg_one_of_im_zero n ha0 ha1 hzroot him
    rcases hz1 with h | h
    · have hev : p.eval 1 = 0 := by
        rw [← h]
        exact Polynomial.IsRoot.def.mp (Polynomial.isRoot_of_mem_roots hzroot)
      rw [hp] at h1
      exact h1 hev
    · rw [h] at hzre
      norm_num at hzre
  set T := S.toFinset with hT
  have hmemT : ∀ z, z ∈ T ↔ z ∈ S := by
    intro z
    rw [hT]
    exact Multiset.mem_toFinset
  have hcard : S.card = ∑ z ∈ T, S.count z := by
    rw [hT]
    exact (Multiset.toFinset_sum_count_eq S).symm
  rw [hcard]
  set Tp := T.filter (fun z : ℂ => 0 < z.im) with hTp
  set Tn := T.filter (fun z : ℂ => z.im < 0) with hTn
  have hconj_mem : ∀ z ∈ T, (starRingEnd ℂ) z ∈ T := by
    intro z hz
    rw [hmemT] at hz ⊢
    have : (starRingEnd ℂ) z ∈ S.map (starRingEnd ℂ) := Multiset.mem_map.mpr ⟨z, hz, rfl⟩
    rwa [hSmap] at this
  have hTsplit : T = Tp ∪ Tn := by
    ext z
    simp only [hTp, hTn, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hz
      have hzne : (starRingEnd ℂ) z ≠ z := hfix z ((hmemT z).mp hz)
      have him : z.im ≠ 0 := fun h => hzne (Complex.conj_eq_iff_im.mpr h)
      rcases lt_or_gt_of_ne him with h | h
      · exact Or.inr ⟨hz, h⟩
      · exact Or.inl ⟨hz, h⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hdisj : Disjoint Tp Tn := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [hTp, Finset.mem_filter] at hz
    simp only [hTn, Finset.mem_filter] at hz'
    linarith [hz.2, hz'.2]
  have hbij : ∑ z ∈ Tn, S.count z = ∑ z ∈ Tp, S.count z := by
    refine Finset.sum_bij (fun z _ => (starRingEnd ℂ) z) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [hTn, Finset.mem_filter] at hz
      obtain ⟨hzT, hzim⟩ := hz
      simp only [hTp, Finset.mem_filter]
      exact ⟨hconj_mem z hzT, by rw [Complex.conj_im]; linarith⟩
    · intro z₁ _ z₂ _ h
      exact (starRingEnd ℂ).injective h
    · intro w hw
      simp only [hTp, Finset.mem_filter] at hw
      obtain ⟨hwT, hwim⟩ := hw
      refine ⟨(starRingEnd ℂ) w, ?_, ?_⟩
      · simp only [hTn, Finset.mem_filter]
        exact ⟨hconj_mem w hwT, by rw [Complex.conj_im]; linarith⟩
      · exact conj_conj w
    · intro z _
      exact (hcount z).symm
  rw [hTsplit, Finset.sum_union hdisj, hbij]
  exact ⟨∑ z ∈ Tp, S.count z, rfl⟩

/-- At `ζ = 1` the torus polynomial evaluates to the partition sum `Z`, which is positive for
nonnegative couplings. -/
theorem isingPolynomial_eval_one_torusEdges_ne_zero (n : ℕ) {a : ℝ} (ha0 : 0 ≤ a) :
    (isingPolynomial (torusEdges 1 n a)).eval 1 ≠ 0 := by
  rw [isingPolynomial_eval]
  have hcast : isingPartitionFun (torusEdges 1 n a) 1
      = ((isingZ (torusEdges 1 n a) : ℝ) : ℂ) := by
    unfold isingPartitionFun isingZ
    push_cast
    simp
  rw [hcast]
  have hpos : 0 < isingZ (torusEdges 1 n a) := by
    apply isingZ_pos
    intro p hp
    rw [torusEdges_weight_eq 1 n a p hp]
    exact ha0
  exact_mod_cast hpos.ne'

/-- **The positive-root count is even throughout `a ∈ [0,1]`.** -/
theorem even_posRootCount (n : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Even (posRootCount n a) :=
  even_posRootCount_of_eval_one_ne_zero n ha0 ha1
    (isingPolynomial_eval_one_torusEdges_ne_zero n ha0)

/-- **No odd value is attained.** In particular, for even `n` the EGM target
`posRootCount n a = n + 1` is impossible for every `a ∈ [0,1]`. -/
theorem posRootCount_ne_odd (n : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {m : ℕ}
    (hm : Odd m) : posRootCount n a ≠ m := by
  intro h
  have hev := even_posRootCount n ha0 ha1
  rw [h] at hev
  exact (Nat.not_even_iff_odd.mpr hm) hev

/-- The EGM even-`n` target is refuted: `posRootCount n a` is never `n + 1` for even `n`. -/
theorem posRootCount_even_ne_succ (n : ℕ) (hn : Even n) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    posRootCount n a ≠ n + 1 :=
  posRootCount_ne_odd n ha0 ha1 hn.add_one

end SteinGate
