/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Obligation #7 — the Lee–Yang property for the concrete ferromagnetic lattice-gas measure

`lean/SteinGate/LeeYangCircle.lean` kernel-proved the Lee–Yang circle theorem for the
partition polynomial. This file completes the residual: it constructs the
**concrete finite-volume ferromagnetic lattice-gas occupancy measure** and
kernel-proves its **Lee–Yang factorization** into the exact
`bernoulliFactor × leeYangPairFactor` product form consumed by the sharp-rate capstone
`mixedLeeYang_sharp_lclt` (`lean/SteinGate/LeeYangMixedCubic.lean`).

## The measure

For a finite site set `V`, an edge list `L` with ferromagnetic couplings
`a_e ∈ [0,1]` (`a_e = e^{−2βJ_e}`, `J_e ≥ 0`), the occupancy law is the
finitely-supported probability measure on `ℝ`
  `ν{|S|} ∝ ∏_{e crossing S} a_e`  (fugacity `1`; the Boltzmann weights of the
lattice gas / zero-field Ising model). Its characteristic function is
`Q(e^{it})/Q(1)` where `Q` is the partition polynomial of
`LeeYangCircle.lean`.

## Main results

* `isingOccupancyLaw`, `isProbabilityMeasure_isingOccupancyLaw`,
  `isLatticeMeasure_isingOccupancyLaw` — the measure, well-formed.
* `isingOccupancyLaw_charFun` — `charFun ν t = Q(e^{it})/Q(1)`.
* `isingPolynomial_*` — the partition polynomial is monic of degree `|V|`,
  splits over `ℂ`, has all roots on the unit circle (`leeYang_circle`), root
  multiset closed under conjugation, and `1` is not a root.
* `exists_conj_pairing` — a conjugation-invariant root multiset splits into
  real roots plus conjugate pairs.
* **`isingOccupancyLaw_leeYangFactorization`** — the closure of the ledger's
  #7 residual: under ferromagnetic couplings and the arc condition
  `Re ζ ≤ 0` on the roots, the characteristic function of the concrete
  lattice-gas measure factors as
  `charFun ν t = (∏ i bernoulliFactor (Pr i) t) · ∏ j leeYangPairFactor (A j) (B j) t`
  with `Pr i ∈ [0,1]`, `A j ≥ 0` — exactly the `hfact` hypothesis of
  `mixedLeeYang_sharp_lclt`, plus `IsLatticeMeasure`. (Real circle roots are
  necessarily `−1`, giving Bernoulli(1/2) factors.)

## What honestly remains

The arc condition `∀ ζ ∈ roots, Re ζ ≤ 0` is a genuine hypothesis: the circle
theorem alone puts the Lee–Yang zeros on `|ζ| = 1`, and at strong coupling
they spread onto the right half-circle. It holds at weak coupling (zeros
cluster near `−1`) and is a finite, checkable inequality for any concrete
`(V, L)` — no longer an unformalizable theory gap.

**References.** Lee & Yang (1952), *Phys. Rev.* **87** 410–419; Asano (1970);
Ruelle (1971), PRL **26** 303; Lebowitz–Pittel–Ruelle–Speer (2016), *JCTA*
**141** 147–183, §2, §4.
-/
import Mathlib
import SteinGate.LeeYang.LeeYangCircle
import SteinGate.LeeYang.LeeYangMixedCubic

namespace SteinGate

open Complex MeasureTheory
open scoped ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Coefficient positivity and the normalization constant -/

omit [Fintype V] in
/-- Ferromagnetic couplings give nonnegative Boltzmann weights. -/
lemma isingCoeff_nonneg (L : List (V × V × ℝ)) (hL : ∀ p ∈ L, 0 ≤ p.2.2)
    (S : Finset V) : 0 ≤ isingCoeff L S := by
  unfold isingCoeff
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.prod_cons]
    have hp : (0 : ℝ) ≤ if crosses p.1 p.2.1 S then p.2.2 else 1 := by
      split
      · exact hL p List.mem_cons_self
      · norm_num
    exact mul_nonneg hp (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))

omit [Fintype V] in
/-- The full-occupation coefficient is `1` (no edge crosses `univ`). -/
lemma isingCoeff_univ (L : List (V × V × ℝ)) [Fintype V] :
    isingCoeff L (Finset.univ : Finset V) = 1 := by
  unfold isingCoeff
  rw [List.prod_eq_one]
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  rw [ite_eq_right (not_crosses_of_mem (Finset.mem_univ _) (Finset.mem_univ _))]

/-- The partition sum (fugacity 1): `Z = ∑_S ∏_{e crossing S} a_e`. -/
noncomputable def isingZ (L : List (V × V × ℝ)) : ℝ :=
  ∑ S : Finset V, isingCoeff L S

lemma isingZ_pos (L : List (V × V × ℝ)) (hL : ∀ p ∈ L, 0 ≤ p.2.2) :
    0 < isingZ L := by
  have h1 : isingCoeff L (∅ : Finset V) ≤ isingZ L :=
    Finset.single_le_sum (fun S _ => isingCoeff_nonneg L hL S) (Finset.mem_univ ∅)
  rw [isingCoeff_empty] at h1
  linarith

lemma isingPartitionFun_one (L : List (V × V × ℝ)) :
    isingPartitionFun L (1 : ℂ) = ((isingZ L : ℝ) : ℂ) := by
  unfold isingPartitionFun isingZ
  push_cast
  exact Finset.sum_congr rfl fun S _ => by rw [one_pow, mul_one]

/-! ## The concrete occupancy measure -/

/-- **The ferromagnetic lattice-gas occupancy law** (finite volume, fugacity 1):
the law of the occupation count `N(S) = |S|` under the Boltzmann weights
`P(S) ∝ ∏_{e crossing S} a_e`. -/
noncomputable def isingOccupancyLaw (L : List (V × V × ℝ)) : Measure ℝ :=
  ∑ S : Finset V,
    ENNReal.ofReal (isingCoeff L S / isingZ L) • Measure.dirac ((S.card : ℝ))

lemma isProbabilityMeasure_isingOccupancyLaw (L : List (V × V × ℝ))
    (hL : ∀ p ∈ L, 0 ≤ p.2.2) :
    IsProbabilityMeasure (isingOccupancyLaw L) := by
  constructor
  unfold isingOccupancyLaw
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  have hterm : ∀ S : Finset V,
      (ENNReal.ofReal (isingCoeff L S / isingZ L)
        • Measure.dirac ((S.card : ℝ))) Set.univ
      = ENNReal.ofReal (isingCoeff L S / isingZ L) := by
    intro S
    rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [Finset.sum_congr rfl fun S _ => hterm S,
    ← ENNReal.ofReal_sum_of_nonneg
      (fun S _ => div_nonneg (isingCoeff_nonneg L hL S) (isingZ_pos L hL).le),
    ← Finset.sum_div]
  rw [show (∑ S : Finset V, isingCoeff L S) = isingZ L from rfl,
    div_self (isingZ_pos L hL).ne', ENNReal.ofReal_one]

/-- The occupancy law is integer-supported. -/
lemma isLatticeMeasure_isingOccupancyLaw (L : List (V × V × ℝ)) :
    IsLatticeMeasure (isingOccupancyLaw L) := by
  unfold IsLatticeMeasure
  rw [ae_iff]
  have hmeas : MeasurableSet {x : ℝ | ¬∃ n : ℤ, x = (n : ℝ)} := by
    have : {x : ℝ | ¬∃ n : ℤ, x = (n : ℝ)} = (Set.range fun n : ℤ => (n : ℝ))ᶜ := by
      ext x
      simp [Set.mem_range, eq_comm]
    rw [this]
    exact (Set.countable_range _).measurableSet.compl
  unfold isingOccupancyLaw
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hmeas]
  have hnotin : ((S.card : ℝ)) ∉ {x : ℝ | ¬∃ n : ℤ, x = (n : ℝ)} := by
    simp only [Set.mem_ofPred_eq, not_not]
    exact ⟨(S.card : ℤ), by push_cast; ring⟩
  rw [Set.indicator_of_notMem hnotin, smul_eq_mul, mul_zero]

/-- **The characteristic function of the occupancy law**:
`charFun ν t = Q(e^{it})/Q(1) = Q(e^{it})/Z`. -/
lemma isingOccupancyLaw_charFun (L : List (V × V × ℝ)) (hL : ∀ p ∈ L, 0 ≤ p.2.2)
    (t : ℝ) :
    charFun (isingOccupancyLaw L) t
      = isingPartitionFun L (Complex.exp ((t : ℂ) * Complex.I)) / ((isingZ L : ℝ) : ℂ) := by
  rw [charFun_apply_real]
  unfold isingOccupancyLaw
  rw [integral_finsetSum_measure
    (fun S _ => (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
  have hterm : ∀ S : Finset V,
      ∫ x, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
        ∂(ENNReal.ofReal (isingCoeff L S / isingZ L) • Measure.dirac ((S.card : ℝ)))
      = ((isingCoeff L S / isingZ L : ℝ) : ℂ)
          * Complex.exp ((t : ℂ) * Complex.I) ^ S.card := by
    intro S
    rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal
        (div_nonneg (isingCoeff_nonneg L hL S) (isingZ_pos L hL).le)]
    rw [show ((t : ℂ) * ((S.card : ℝ) : ℂ) * Complex.I)
        = (S.card : ℕ) * ((t : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_nat_mul, Complex.real_smul]
  rw [Finset.sum_congr rfl fun S _ => hterm S]
  unfold isingPartitionFun
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  push_cast
  ring

/-! ## The partition polynomial: monicity, splitting, roots on the circle -/

/-- The partition polynomial as a `Polynomial ℂ`. -/
noncomputable def isingPolynomial (L : List (V × V × ℝ)) : Polynomial ℂ :=
  ∑ S : Finset V, Polynomial.C ((isingCoeff L S : ℝ) : ℂ) * Polynomial.X ^ S.card

lemma isingPolynomial_eval (L : List (V × V × ℝ)) (ξ : ℂ) :
    (isingPolynomial L).eval ξ = isingPartitionFun L ξ := by
  unfold isingPolynomial isingPartitionFun
  rw [Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun S _ => by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

lemma isingPolynomial_coeff_top (L : List (V × V × ℝ)) :
    (isingPolynomial L).coeff (Fintype.card V) = 1 := by
  unfold isingPolynomial
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (Finset.univ : Finset V)]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_left (Finset.card_univ (α := V)).symm, mul_one, isingCoeff_univ, ofReal_one]
  · intro S _ hS
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right (fun h => hS (Finset.eq_univ_of_card S (by omega))), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma isingPolynomial_natDegree (L : List (V × V × ℝ)) :
    (isingPolynomial L).natDegree = Fintype.card V := by
  refine le_antisymm ?_ ?_
  · unfold isingPolynomial
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S _ => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    exact Finset.card_le_univ S
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [isingPolynomial_coeff_top]
    exact one_ne_zero

lemma isingPolynomial_monic (L : List (V × V × ℝ)) : (isingPolynomial L).Monic := by
  unfold Polynomial.Monic Polynomial.leadingCoeff
  rw [isingPolynomial_natDegree, isingPolynomial_coeff_top]

/-- All roots lie on the unit circle (`leeYang_circle`, restated for the
`Polynomial` root multiset). -/
lemma isingPolynomial_roots_norm (L : List (V × V × ℝ)) (hL : ∀ p ∈ L, |p.2.2| ≤ 1)
    {ζ : ℂ} (hζ : ζ ∈ (isingPolynomial L).roots) : ‖ζ‖ = 1 := by
  have hroot : (isingPolynomial L).eval ζ = 0 :=
    (Polynomial.isRoot_of_mem_roots hζ)
  rw [isingPolynomial_eval] at hroot
  exact leeYang_circle L hL hroot

/-- `1` is not a root (the partition sum is positive). -/
lemma one_notMem_isingPolynomial_roots (L : List (V × V × ℝ))
    (hL : ∀ p ∈ L, 0 ≤ p.2.2) : (1 : ℂ) ∉ (isingPolynomial L).roots := by
  intro hmem
  have hroot : (isingPolynomial L).eval 1 = 0 := Polynomial.isRoot_of_mem_roots hmem
  rw [isingPolynomial_eval, isingPartitionFun_one] at hroot
  exact (isingZ_pos L hL).ne' (by exact_mod_cast hroot)

/-- The root multiset is closed under complex conjugation (the polynomial has
real coefficients). -/
lemma isingPolynomial_roots_conj (L : List (V × V × ℝ)) :
    (isingPolynomial L).roots.map (starRingEnd ℂ) = (isingPolynomial L).roots := by
  have hmap : (isingPolynomial L).map (starRingEnd ℂ) = isingPolynomial L := by
    unfold isingPolynomial
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Complex.conj_ofReal]
  have hsplit : (isingPolynomial L).Splits := IsAlgClosed.splits _
  have hroots := hsplit.roots_map (starRingEnd ℂ)
  rw [hmap] at hroots
  exact hroots.symm

/-- **Root-product form of the partition function.** *`Q(ξ) = ∏_{ζ ∈ roots} (ξ − ζ)`.* -/
lemma isingPartitionFun_eq_roots_prod (L : List (V × V × ℝ)) (ξ : ℂ) :
    isingPartitionFun L ξ
      = ((isingPolynomial L).roots.map (fun ζ => ξ - ζ)).prod := by
  rw [← isingPolynomial_eval]
  exact (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (isingPolynomial_monic L) ξ

/-! ## Conjugate pairing of a conjugation-invariant multiset -/

/-- **Conjugate pairing.** *A multiset of complex numbers closed under
conjugation splits into real members plus conjugate pairs.* -/
lemma exists_conj_pairing (M : Multiset ℂ) (hM : M.map (starRingEnd ℂ) = M) :
    ∃ (R : Multiset ℝ) (P : Multiset ℂ),
      M = R.map Complex.ofReal + P + P.map (starRingEnd ℂ) := by
  induction M using Multiset.strongInductionOn with
  | _ M ih =>
    rcases Multiset.empty_or_exists_mem M with rfl | ⟨z, hz⟩
    · exact ⟨0, 0, by simp⟩
    by_cases him : z.im = 0
    · -- z is real: peel it into R
      obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hz
      have hconjz : (starRingEnd ℂ) z = z := Complex.conj_eq_iff_im.mpr him
      have hM' : M'.map (starRingEnd ℂ) = M' := by
        rw [Multiset.map_cons, hconjz] at hM
        exact (Multiset.cons_inj_right z).mp hM
      obtain ⟨R, P, hRP⟩ := ih M' (Multiset.lt_cons_self M' z) hM'
      refine ⟨z.re ::ₘ R, P, ?_⟩
      have hzre : Complex.ofReal z.re = z := Complex.ext (by simp) (by simp [him])
      rw [hRP]
      rw [Multiset.map_cons, hzre]
      rw [Multiset.cons_add, Multiset.cons_add]
    · -- z is non-real: its conjugate is a distinct member; peel the pair into P
      have hcz : (starRingEnd ℂ) z ∈ M := by
        rw [← hM]; exact Multiset.mem_map_of_mem _ hz
      have hne : (starRingEnd ℂ) z ≠ z := fun h => him (Complex.conj_eq_iff_im.mp h)
      obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem hz
      have hcz' : (starRingEnd ℂ) z ∈ M' := by
        rcases Multiset.mem_cons.mp hcz with h | h
        · exact absurd h hne
        · exact h
      obtain ⟨M'', rfl⟩ := Multiset.exists_cons_of_mem hcz'
      have hM'' : M''.map (starRingEnd ℂ) = M'' := by
        rw [Multiset.map_cons, Multiset.map_cons, Complex.conj_conj,
          Multiset.cons_swap] at hM
        exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp hM)
      obtain ⟨R, P, hRP⟩ := ih M''
        (lt_trans (Multiset.lt_cons_self M'' _) (Multiset.lt_cons_self _ z)) hM''
      refine ⟨R, z ::ₘ P, ?_⟩
      rw [hRP]
      rw [Multiset.map_cons]
      rw [Multiset.add_cons]
      rw [Multiset.add_cons]
      rw [Multiset.cons_add]
      rw [Multiset.cons_swap]

/-- *An Ising field of odd cardinality always has a real Lee–Yang root.* The root
multiset is closed under conjugation (`isingPolynomial_roots_conj`) and the polynomial
is monic of degree `Fintype.card V` splitting over `ℂ`, so `exists_conj_pairing`
decomposes the roots as `R` reals plus `P` conjugate pairs with
`card V = R.card + 2 * P.card`. Odd `card V` forces `R.card` odd, hence nonzero. This
discharges the real-root hypothesis of `ising_sharp_lclt` for odd-cardinality fields;
note that it says nothing when `card V` is even. -/
lemma exists_real_root_of_card_odd (L : List (V × V × ℝ))
    (hodd : Odd (Fintype.card V)) :
    ∃ ζ₀ ∈ (isingPolynomial L).roots, ζ₀.im = 0 := by
  obtain ⟨R, P, hRP⟩ :=
    exists_conj_pairing (isingPolynomial L).roots (isingPolynomial_roots_conj L)
  have hsplit : (isingPolynomial L).Splits := IsAlgClosed.splits _
  have hcard : Multiset.card (isingPolynomial L).roots = Fintype.card V := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit, isingPolynomial_natDegree]
  have hsum : Multiset.card (isingPolynomial L).roots
      = Multiset.card R + 2 * Multiset.card P := by
    rw [hRP, Multiset.card_add, Multiset.card_add, Multiset.card_map, Multiset.card_map]
    ring
  have hRpos : 0 < Multiset.card R := by
    rw [Nat.odd_iff] at hodd
    omega
  obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp hRpos
  refine ⟨(r : ℂ), ?_, by simp⟩
  rw [hRP]
  exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl
    (Multiset.mem_map_of_mem _ hr))))

/-- **A strengthened conjugate-pairing decomposition, given one known real root.**
*If `ζ₀ ∈ M` is a witness with `ζ₀.im = 0`, the decomposition can be arranged so that
`R` is nonempty (`1 ≤ R.card`).* Proved by peeling `ζ₀` out of `M` first (it is real, so
it can only ever land in `R`, never inside a conjugate pair `P`) and then applying
`exists_conj_pairing` to the remainder. This is the fact `exists_conj_pairing` alone does
not expose: its raw existential conclusion is compatible with *some* decomposition sending
even-multiplicity real roots into `P` as self-conjugate pairs, so `hreal`-style hypotheses
cannot be turned into `1 ≤ R.card` for an arbitrary witness of the plain lemma. -/
lemma exists_conj_pairing_of_real_root (M : Multiset ℂ) (hM : M.map (starRingEnd ℂ) = M)
    (ζ₀ : ℂ) (hζ₀ : ζ₀ ∈ M) (hre : ζ₀.im = 0) :
    ∃ (R : Multiset ℝ) (P : Multiset ℂ),
      M = R.map Complex.ofReal + P + P.map (starRingEnd ℂ) ∧ 1 ≤ R.card := by
  have hconjζ₀ : (starRingEnd ℂ) ζ₀ = ζ₀ := Complex.conj_eq_iff_im.mpr hre
  have hM' : (M.erase ζ₀).map (starRingEnd ℂ) = M.erase ζ₀ := by
    rw [Multiset.map_erase _ (starRingEnd ℂ).injective, hM, hconjζ₀]
  obtain ⟨R', P, hRP⟩ := exists_conj_pairing (M.erase ζ₀) hM'
  refine ⟨ζ₀.re ::ₘ R', P, ?_, ?_⟩
  · have hcons : M = ζ₀ ::ₘ M.erase ζ₀ := (Multiset.cons_erase hζ₀).symm
    have hzre : Complex.ofReal ζ₀.re = ζ₀ := Complex.ext (by simp) (by simp [hre])
    rw [hcons, hRP, Multiset.map_cons, hzre, Multiset.cons_add, Multiset.cons_add]
  · simp [Multiset.card_cons]

/-! ## The factorization into the SteinGate mixed interface form -/

omit [Fintype V] [DecidableEq V] in
/-- Fin-indexed product over a list via `getD`. -/
lemma fin_prod_getD {α M : Type*} [CommMonoid M] (l : List α) (d : α) (f : α → M) :
    ∏ i : Fin l.length, f (l.getD i d) = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ← ih, List.length_cons, Fin.prod_univ_succ]
    congr 1

/-- A real root of the circle-theorem polynomial that is not `1` must be `−1`,
and its normalized factor is `Bernoulli(1/2)`. -/
lemma real_circle_root_factor (r : ℝ) (hnorm : ‖((r : ℝ) : ℂ)‖ = 1)
    (hne1 : ((r : ℝ) : ℂ) ≠ 1) (t : ℝ) :
    (Complex.exp ((t : ℂ) * Complex.I) - ((r : ℝ) : ℂ)) / (1 - ((r : ℝ) : ℂ))
      = bernoulliFactor (1 / 2) t := by
  have habs : |r| = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact hnorm
  have hr : r = -1 := by
    rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp habs with h | h
    · exact absurd (by rw [h]; norm_num) hne1
    · exact h
  rw [hr, bernoulliFactor]
  push_cast
  field_simp
  ring

/-- The paired factor of a conjugate pair `{ζ, ζ̄}` with `Re ζ ≤ 0` is a
`leeYangPairFactor` with nonnegative first parameter. -/
lemma pair_circle_root_factor (ζ : ℂ) (hre : ζ.re ≤ 0) (t : ℝ) :
    ((Complex.exp ((t : ℂ) * Complex.I) - ζ) / (1 - ζ))
      * ((Complex.exp ((t : ℂ) * Complex.I) - (starRingEnd ℂ) ζ)
          / (1 - (starRingEnd ℂ) ζ))
      = leeYangPairFactor (-ζ.re) (-ζ.im) t := by
  have ha : (0 : ℝ) ≤ -ζ.re := by linarith
  rw [pairFactor_eq_ratio (-ζ.re) (-ζ.im) t ha]
  have hlam : ((-ζ.re : ℝ) : ℂ) + ((-ζ.im : ℝ) : ℂ) * Complex.I = -ζ := by
    apply Complex.ext <;> simp
  have hlamc : ((-ζ.re : ℝ) : ℂ) - ((-ζ.im : ℝ) : ℂ) * Complex.I
      = -((starRingEnd ℂ) ζ) := by
    apply Complex.ext <;> simp
  rw [hlam, hlamc, div_mul_div_comm]
  congr 1 <;> ring

-- the factorization assembly elaborates several nested multiset rewrites
set_option maxHeartbeats 800000 in
/-- **Core assembly (parameterized by an explicit conjugate-pairing decomposition).**
Everything `isingOccupancyLaw_leeYangFactorization` needs beyond `hL0`, `hL1`, `harc` is a
decomposition `M = R.map ofReal + P + P.map conj` of the root multiset — it never depends
on *how* `(R, P)` were obtained. Factored out so a caller who already has extra information
about `(R, P)` (e.g. `1 ≤ R.card` from a known real root, via
`exists_conj_pairing_of_real_root`) can reuse the whole assembly instead of duplicating
this proof. -/
theorem isingOccupancyLaw_leeYangFactorization_of_decomp (L : List (V × V × ℝ))
    (hL0 : ∀ p ∈ L, 0 ≤ p.2.2) (hL1 : ∀ p ∈ L, p.2.2 ≤ 1)
    (harc : ∀ ζ ∈ (isingPolynomial L).roots, ζ.re ≤ 0)
    (R : Multiset ℝ) (P : Multiset ℂ)
    (hRP : (isingPolynomial L).roots
      = R.map Complex.ofReal + P + P.map (starRingEnd ℂ)) :
    (∀ k : ℕ, (0:ℝ) ≤ 1 / 2) ∧ (∀ k : ℕ, (1:ℝ) / 2 ≤ 1) ∧
      (∀ k : ℕ, 0 ≤ -((P.toList.getD k 0).re)) ∧
      (∀ t : ℝ, charFun (isingOccupancyLaw L) t
        = (∏ _i : Fin R.card, bernoulliFactor (1 / 2 : ℝ) t)
          * ∏ j : Fin P.card,
              leeYangPairFactor (-((P.toList.getD j.val 0).re)) (-((P.toList.getD j.val 0).im)) t) ∧
      ∀ k ∈ Finset.range P.card,
        (-((P.toList.getD k 0).re)) ^ 2 + (-((P.toList.getD k 0).im)) ^ 2 = 1 := by
  have habs : ∀ p ∈ L, |p.2.2| ≤ 1 := fun p hp => abs_le.mpr ⟨by linarith [hL0 p hp], hL1 p hp⟩
  set M := (isingPolynomial L).roots with hM
  -- memberships
  have hRmem : ∀ r ∈ R, ((r : ℝ) : ℂ) ∈ M := by
    intro r hr
    rw [hRP]
    have hmem : Complex.ofReal r ∈ R.map Complex.ofReal :=
      Multiset.mem_map_of_mem _ hr
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hmem)))
  have hPmem : ∀ ζ ∈ P, ζ ∈ M := by
    intro ζ hζ
    rw [hRP]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hζ)))
  -- the index data
  refine ⟨fun _ => by norm_num, fun _ => by norm_num, ?_, ?_, ?_⟩
  · -- A k ≥ 0 : arc condition (out-of-range getD default `0` has `re = 0`, also fine)
    intro k
    change (0 : ℝ) ≤ -((P.toList.getD k 0).re)
    by_cases hk : k < P.toList.length
    · have hmemL : P.toList.getD k 0 ∈ P.toList := by
        rw [List.getD_eq_getElem _ _ hk]
        exact P.toList.getElem_mem hk
      have hmemP : P.toList.getD k 0 ∈ P := by
        rwa [← Multiset.mem_coe, Multiset.coe_toList] at hmemL
      have := harc _ (hPmem _ hmemP)
      linarith
    · rw [List.getD_eq_default _ _ (le_of_not_gt hk)]
      simp
  · -- the factorization identity
    intro t
    -- 1 is not a root, so the per-root denominators are nonzero
    have hne1 : ∀ ζ ∈ M, (1 : ℂ) - ζ ≠ 0 := by
      intro ζ hζ h0
      have hζ1 : ζ = 1 := by linear_combination -h0
      exact one_notMem_isingPolynomial_roots L hL0 (hζ1 ▸ hζ)
    have hZprod : ((isingZ L : ℝ) : ℂ) = (M.map (fun ζ => 1 - ζ)).prod := by
      rw [← isingPartitionFun_one L, isingPartitionFun_eq_roots_prod]
    have hZne : ((isingZ L : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (isingZ_pos L hL0).ne'
    -- charFun as the product of normalized root factors
    have hsplit_prod :
        (M.map (fun ζ => Complex.exp ((t : ℂ) * Complex.I) - ζ)).prod
          = (M.map (fun ζ =>
              (Complex.exp ((t : ℂ) * Complex.I) - ζ) / (1 - ζ))).prod
            * (M.map (fun ζ => 1 - ζ)).prod := by
      rw [← Multiset.prod_map_mul]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun ζ hζ => ?_)
      rw [div_mul_cancel₀ _ (hne1 ζ hζ)]
    have hchar : charFun (isingOccupancyLaw L) t
        = (M.map (fun ζ =>
            (Complex.exp ((t : ℂ) * Complex.I) - ζ) / (1 - ζ))).prod := by
      rw [isingOccupancyLaw_charFun L hL0 t, isingPartitionFun_eq_roots_prod, ← hM,
        hZprod, hsplit_prod, mul_div_assoc, div_self (hZprod ▸ hZne), mul_one]
    -- split the root multiset by the conjugate pairing
    have hsplit2 : (M.map (fun ζ =>
          (Complex.exp ((t : ℂ) * Complex.I) - ζ) / (1 - ζ))).prod
        = ((R.map Complex.ofReal).map (fun ζ =>
              (Complex.exp ((t : ℂ) * Complex.I) - ζ) / (1 - ζ))).prod
          * ((P.map (fun ζ =>
              (Complex.exp ((t : ℂ) * Complex.I) - ζ) / (1 - ζ))).prod
            * ((P.map (starRingEnd ℂ)).map (fun ζ =>
              (Complex.exp ((t : ℂ) * Complex.I) - ζ) / (1 - ζ))).prod) := by
      rw [hRP, Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add,
        mul_assoc]
    -- the real block: every real circle root is −1, a Bernoulli(1/2) factor
    have hrealblock : ((R.map Complex.ofReal).map (fun ζ =>
          (Complex.exp ((t : ℂ) * Complex.I) - ζ) / (1 - ζ))).prod
        = (bernoulliFactor (1 / 2) t) ^ R.card := by
      rw [Multiset.map_map]
      have hconst : R.map ((fun ζ =>
            (Complex.exp ((t : ℂ) * Complex.I) - ζ) / (1 - ζ))
              ∘ Complex.ofReal)
          = R.map (fun _ => bernoulliFactor (1 / 2) t) := by
        refine Multiset.map_congr rfl fun r hr => ?_
        have hmem := hRmem r hr
        have hnorm := isingPolynomial_roots_norm L habs hmem
        have hne : ((r : ℝ) : ℂ) ≠ 1 := fun h1 =>
          one_notMem_isingPolynomial_roots L hL0 (h1 ▸ hmem)
        exact real_circle_root_factor r hnorm hne t
      rw [hconst, Multiset.map_const', Multiset.prod_replicate]
    -- the pair block: conjugate pairs give pairFactors
    have hpairblock : (P.map (fun ζ =>
          (Complex.exp ((t : ℂ) * Complex.I) - ζ) / (1 - ζ))).prod
        * ((P.map (starRingEnd ℂ)).map (fun ζ =>
          (Complex.exp ((t : ℂ) * Complex.I) - ζ) / (1 - ζ))).prod
        = (P.map (fun ζ => leeYangPairFactor (-ζ.re) (-ζ.im) t)).prod := by
      rw [Multiset.map_map, ← Multiset.prod_map_mul]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun ζ hζ => ?_)
      exact pair_circle_root_factor ζ (harc ζ (hPmem ζ hζ)) t
    -- convert both blocks to `Fin`-indexed products
    have hfinreal : (∏ _i : Fin R.card, bernoulliFactor ((1 : ℝ) / 2) t)
        = (bernoulliFactor (1 / 2) t) ^ R.card := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hfinpair : (∏ j : Fin P.card,
          leeYangPairFactor (-((P.toList.getD j.val 0).re)) (-((P.toList.getD j.val 0).im)) t)
        = (P.map (fun ζ => leeYangPairFactor (-ζ.re) (-ζ.im) t)).prod := by
      have hlen : P.toList.length = P.card := Multiset.length_toList P
      rw [Fin.prod_univ_eq_prod_range
          (fun k => leeYangPairFactor (-((P.toList.getD k 0).re)) (-((P.toList.getD k 0).im)) t)
          P.card,
        ← hlen, ← Fin.prod_univ_eq_prod_range, fin_prod_getD P.toList 0
          (fun ζ => leeYangPairFactor (-ζ.re) (-ζ.im) t)]
      conv_rhs => rw [← Multiset.coe_toList P]
      rw [Multiset.map_coe, Multiset.prod_coe]
    rw [hchar, hsplit2, hrealblock, hpairblock, hfinreal, hfinpair]
  · -- circle-norm: every pair root lies on |ζ| = 1 (Lee–Yang circle theorem)
    intro k hk
    rw [Finset.mem_range] at hk
    have hmemL : P.toList.getD k 0 ∈ P.toList := by
      rw [List.getD_eq_getElem _ _ (Multiset.length_toList P ▸ hk)]
      exact P.toList.getElem_mem (Multiset.length_toList P ▸ hk)
    have hmemP : P.toList.getD k 0 ∈ P := by
      rwa [← Multiset.mem_coe, Multiset.coe_toList] at hmemL
    have hnorm := isingPolynomial_roots_norm L habs (hPmem _ hmemP)
    have hsq : Complex.normSq (P.toList.getD k 0) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm]; norm_num
    rw [Complex.normSq_apply] at hsq
    nlinarith [hsq]

/-- **The Lee–Yang property for the concrete ferromagnetic lattice-gas measure**
(the ledger's #7 residual, closed). *For ferromagnetic couplings
`a_e ∈ [0,1]` and under the arc condition `Re ζ ≤ 0` on the partition-polynomial
roots, the characteristic function of the occupancy law factors as*
`charFun ν t = (∏_{i<nr} bernoulliFactor (Pr i) t) · ∏_{j<nc} leeYangPairFactor (A j) (B j) t`
*with `Pr i ∈ [0,1]` and `A j ≥ 0` — exactly the `hfact` input of the
sharp-rate capstone `mixedLeeYang_sharp_lclt`.* Combined with
`isLatticeMeasure_isingOccupancyLaw` this discharges every structural
hypothesis of the capstone for this concrete measure; only the quantitative
`W_total > 0` and `V_total ≤ M·W_total` inputs remain instance-specific.
A thin wrapper around `isingOccupancyLaw_leeYangFactorization_of_decomp`,
supplying the plain `exists_conj_pairing` decomposition. -/
theorem isingOccupancyLaw_leeYangFactorization (L : List (V × V × ℝ))
    (hL0 : ∀ p ∈ L, 0 ≤ p.2.2) (hL1 : ∀ p ∈ L, p.2.2 ≤ 1)
    (harc : ∀ ζ ∈ (isingPolynomial L).roots, ζ.re ≤ 0) :
    ∃ (nr nc : ℕ) (Pr A B : ℕ → ℝ),
      (∀ k, 0 ≤ Pr k) ∧ (∀ k, Pr k ≤ 1) ∧ (∀ k, 0 ≤ A k) ∧
      ∀ t : ℝ, charFun (isingOccupancyLaw L) t
        = (∏ i : Fin nr, bernoulliFactor (Pr i.val) t)
          * ∏ j : Fin nc, leeYangPairFactor (A j.val) (B j.val) t := by
  obtain ⟨R, P, hRP⟩ := exists_conj_pairing (isingPolynomial L).roots (isingPolynomial_roots_conj L)
  obtain ⟨hc1, hc2, hc3, hc4, -⟩ :=
    isingOccupancyLaw_leeYangFactorization_of_decomp L hL0 hL1 harc R P hRP
  exact ⟨R.card, P.card, fun _ => 1 / 2,
    fun k => -((P.toList.getD k 0).re), fun k => -((P.toList.getD k 0).im), hc1, hc2, hc3, hc4⟩

/-- **The Lee–Yang factorization, with a witnessed real root** — the same conclusion as
`isingOccupancyLaw_leeYangFactorization`, plus `1 ≤ nr` and the circle-norm fact
`∀ k ∈ range nc, A k ^ 2 + B k ^ 2 = 1` (every pair root lies on `|ζ| = 1`, Lee–Yang circle
theorem): given one known real root of the partition polynomial, the real-root count in the
factorization is positive. Uses `exists_conj_pairing_of_real_root` instead of the plain
decomposition, so that the specific `nr` produced is guaranteed nonempty — the fact
`isingOccupancyLaw_leeYangFactorization` alone cannot supply, since its `nr` comes from an
arbitrary (not necessarily real-root-maximal) decomposition witness. This, together with the
circle-norm fact, is exactly the missing link `ising_sharp_lclt`
(`lean/SteinGate/LeeYangArcCondition.lean`) needs to turn `hreal` into
`ising_W_total_pos_of_real_root`'s `hnr : 1 ≤ nr` and `ising_V_total_le_M`'s `hcircle`. -/
theorem isingOccupancyLaw_leeYangFactorization_of_real_root (L : List (V × V × ℝ))
    (hL0 : ∀ p ∈ L, 0 ≤ p.2.2) (hL1 : ∀ p ∈ L, p.2.2 ≤ 1)
    (harc : ∀ ζ ∈ (isingPolynomial L).roots, ζ.re ≤ 0)
    (ζ₀ : ℂ) (hζ₀ : ζ₀ ∈ (isingPolynomial L).roots) (hre : ζ₀.im = 0) :
    ∃ (nr nc : ℕ) (Pr A B : ℕ → ℝ),
      (∀ k, 0 ≤ Pr k) ∧ (∀ k, Pr k ≤ 1) ∧ (∀ k, 0 ≤ A k) ∧
      (∀ t : ℝ, charFun (isingOccupancyLaw L) t
        = (∏ i : Fin nr, bernoulliFactor (Pr i.val) t)
          * ∏ j : Fin nc, leeYangPairFactor (A j.val) (B j.val) t) ∧ 1 ≤ nr ∧
      (∀ k ∈ Finset.range nc, A k ^ 2 + B k ^ 2 = 1) ∧ ∀ k, Pr k = 1 / 2 := by
  obtain ⟨R, P, hRP, hRcard⟩ :=
    exists_conj_pairing_of_real_root (isingPolynomial L).roots (isingPolynomial_roots_conj L)
      ζ₀ hζ₀ hre
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ :=
    isingOccupancyLaw_leeYangFactorization_of_decomp L hL0 hL1 harc R P hRP
  exact ⟨R.card, P.card, fun _ => 1 / 2,
    fun k => -((P.toList.getD k 0).re), fun k => -((P.toList.getD k 0).im),
    hc1, hc2, hc3, hc4, hRcard, hc5, fun _ => rfl⟩

/-- **The Lee–Yang factorization, pair-only form.** The same factorization as
`isingOccupancyLaw_leeYangFactorization`, with the two facts needed by the
pair-only variance/weight estimate: every real-root factor has `Pr = 1/2`, and
every pair root lies on the unit circle (`A² + B² = 1`). Unlike
`isingOccupancyLaw_leeYangFactorization_of_real_root`, this version does **not**
assume a real root, so it applies when `nr = 0`. -/
theorem isingOccupancyLaw_leeYangFactorization_circle (L : List (V × V × ℝ))
    (hL0 : ∀ p ∈ L, 0 ≤ p.2.2) (hL1 : ∀ p ∈ L, p.2.2 ≤ 1)
    (harc : ∀ ζ ∈ (isingPolynomial L).roots, ζ.re ≤ 0) :
    ∃ (nr nc : ℕ) (Pr A B : ℕ → ℝ),
      (∀ k, 0 ≤ Pr k) ∧ (∀ k, Pr k ≤ 1) ∧ (∀ k, 0 ≤ A k) ∧
      (∀ t : ℝ, charFun (isingOccupancyLaw L) t
        = (∏ i : Fin nr, bernoulliFactor (Pr i.val) t)
          * ∏ j : Fin nc, leeYangPairFactor (A j.val) (B j.val) t) ∧
      (∀ k ∈ Finset.range nc, A k ^ 2 + B k ^ 2 = 1) ∧
      ∀ k, Pr k = 1 / 2 := by
  obtain ⟨R, P, hRP⟩ :=
    exists_conj_pairing (isingPolynomial L).roots (isingPolynomial_roots_conj L)
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ :=
    isingOccupancyLaw_leeYangFactorization_of_decomp L hL0 hL1 harc R P hRP
  exact ⟨R.card, P.card, fun _ => 1 / 2,
    fun k => -((P.toList.getD k 0).re), fun k => -((P.toList.getD k 0).im),
    hc1, hc2, hc3, hc4, hc5, fun _ => rfl⟩

end SteinGate
