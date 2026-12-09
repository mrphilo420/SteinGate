/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# D2-BRACKETS: the twelve positive-eigenvalue brackets

Ledger item 12.21c, stage 3.  Continues `SteinGate.Numerics.D2CharpolyLift`.

The extracted head covariance has characteristic polynomial `X^20 · Q1 · Q2`
with `Q1`, `Q2` the two irreducible sextics.  This module certifies that the
twelve nonzero eigenvalues are exactly the twelve roots of `P = Q1 · Q2`, one in
each of the rational brackets of `numerics_data/d2_eigenvalue_brackets.lean`:

* `d2_bracketLo` / `d2_bracketHi` — the brackets, as data.
* `d2_bracket_pos`, `d2_bracket_width`, `d2_bracket_gap` — positive, nonempty,
  disjoint, sorted.
* `d2_bracket_sign` — `Q1 · Q2` has opposite signs at the two endpoints of every
  bracket (a `norm_num` certificate over the twelve rational evaluations).
* `d2_exists_root_bracket` — every bracket contains a root of `P` (intermediate
  value theorem for `x ↦ P.eval x`).
* `d2_nonzero_eigenvalues_card_le` — at most twelve distinct values among the
  nonzero eigenvalues (finite-root bound for a degree-twelve polynomial).

## Roadmap

- ✔ `d2_Pq_ne_zero`, `d2_P_ne_zero` — the sextic product is nonzero.
- ✔ `d2_nonzero_eigenvalues_card_le` — at most 12 distinct nonzero eigenvalues.
- ✔ `d2_bracket_pos` / `_width` / `_gap` — the brackets are sorted and disjoint.
- ✔ `d2_bracket_sign`, `d2_bracket_signR` — opposite signs at the endpoints.
- ✔ `d2_exists_root_bracket` — a root in every bracket.
- ⏳ `d2_root_mem_bracket` — every root of `P` lies in one of the brackets (needs
  the 12 roots to be distinct, which follows from disjointness).
- ⏳ `d2_eigenvalues₀_bracket` — the indexed enclosure, which additionally needs
  the ordering of `IsHermitian.eigenvalues₀` (see the route note).
-/
import SteinGate.Numerics.D2CharpolyLift

open Matrix Polynomial
open SteinGate

set_option maxRecDepth 100000

namespace SteinGate

/-! ## §1 The brackets as data

`Nat`-indexed lookups (`d2_bracketLoN`, `d2_bracketHiN`) are used so that
`fin_cases` followed by `norm_num` reduces each entry by computation; the
`Fin 12`-indexed versions are their restrictions. -/

/-- Left endpoints, ascending. -/
def d2_bracketLoN : ℕ → ℚ
  | 0 => (16:ℚ)/1419
  | 1 => (97:ℚ)/5595
  | 2 => (53:ℚ)/2251
  | 3 => (152:ℚ)/4207
  | 4 => (245:ℚ)/3728
  | 5 => (223:ℚ)/1625
  | 6 => (61:ℚ)/330
  | 7 => (227:ℚ)/1122
  | 8 => (977:ℚ)/3594
  | 9 => (575:ℚ)/1606
  | 10 => (1824:ℚ)/1693
  | 11 => (1016:ℚ)/841
  | _ => 0

/-- Right endpoints, ascending. -/
def d2_bracketHiN : ℕ → ℚ
  | 0 => (115:ℚ)/10199
  | 1 => (25:ℚ)/1442
  | 2 => (70:ℚ)/2973
  | 3 => (31:ℚ)/858
  | 4 => (37:ℚ)/563
  | 5 => (115:ℚ)/838
  | 6 => (571:ℚ)/3089
  | 7 => (192:ℚ)/949
  | 8 => (28:ℚ)/103
  | 9 => (546:ℚ)/1525
  | 10 => (181:ℚ)/168
  | 11 => (209:ℚ)/173
  | _ => 0

/-- Left endpoints of the twelve positive-eigenvalue brackets. -/
def d2_bracketLo (j : Fin 12) : ℚ := d2_bracketLoN j.val

/-- Right endpoints of the twelve positive-eigenvalue brackets. -/
def d2_bracketHi (j : Fin 12) : ℚ := d2_bracketHiN j.val

/-- The sextic product `Q1 · Q2`, over ℚ. -/
noncomputable def d2_Pq : Polynomial ℚ := d2_Q1 * d2_Q2

/-! ## §2 Nonvanishing of the sextic product -/

theorem d2_Pq_ne_zero : d2_Pq ≠ 0 := by
  intro h
  have h2 : Polynomial.eval (0 : ℚ) d2_Pq = 0 := by rw [h]; simp
  simp [d2_Pq, d2_Q1, d2_Q2] at h2

/-- The real sextic product is nonzero. -/
theorem d2_P_ne_zero : (d2_Pq.map (algebraMap ℚ ℝ)) ≠ 0 := by
  intro h
  exact d2_Pq_ne_zero ((Polynomial.map_eq_zero (algebraMap ℚ ℝ)).mp h)

/-! ## §3 At most twelve distinct nonzero eigenvalues -/

/-- **At most twelve distinct values among the nonzero eigenvalues.** Every
nonzero eigenvalue is a root of the degree-twelve polynomial `Q1 · Q2`
(`d2_eigenvalues_eq_zero_or_root`), and a nonzero polynomial of degree `n` has at
most `n` roots. -/
theorem d2_nonzero_eigenvalues_card_le :
    ((Finset.univ.filter fun i => d2_eigenvalues i ≠ 0).image d2_eigenvalues).card ≤ 12 := by
  classical
  have hPne : (d2_Pq.map (algebraMap ℚ ℝ)) ≠ 0 := d2_P_ne_zero
  have hsub : (Finset.univ.filter fun i => d2_eigenvalues i ≠ 0).image d2_eigenvalues
      ⊆ (d2_Pq.map (algebraMap ℚ ℝ)).roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [Finset.mem_filter] at hi
    rw [Multiset.mem_toFinset, Polynomial.mem_roots']
    refine ⟨hPne, ?_⟩
    have h := d2_eigenvalues_eq_zero_or_root i
    simpa [d2_Pq] using h.resolve_left hi.2
  calc ((Finset.univ.filter fun i => d2_eigenvalues i ≠ 0).image d2_eigenvalues).card
      ≤ (d2_Pq.map (algebraMap ℚ ℝ)).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (d2_Pq.map (algebraMap ℚ ℝ)).roots.card := Multiset.toFinset_card_le _
    _ ≤ (d2_Pq.map (algebraMap ℚ ℝ)).natDegree := Polynomial.card_roots' _
    _ ≤ d2_Pq.natDegree := Polynomial.natDegree_map_le
    _ ≤ d2_Q1.natDegree + d2_Q2.natDegree := Polynomial.natDegree_mul_le
    _ ≤ 12 := by
        have h1 := d2_Q1_natDegree
        have h2 := d2_Q2_natDegree
        omega

/-! ## §4 The brackets are positive, nonempty, disjoint and sorted -/

theorem d2_bracket_pos (j : Fin 12) : 0 < d2_bracketLo j := by
  fin_cases j <;> norm_num [d2_bracketLo, d2_bracketLoN]

theorem d2_bracket_width (j : Fin 12) : d2_bracketLo j < d2_bracketHi j := by
  fin_cases j <;> norm_num [d2_bracketLo, d2_bracketHi, d2_bracketLoN, d2_bracketHiN]

theorem d2_bracket_gap (j : Fin 11) :
    d2_bracketHi j.castSucc < d2_bracketLo j.succ := by
  fin_cases j <;>
    norm_num [d2_bracketLo, d2_bracketHi, d2_bracketLoN, d2_bracketHiN,
      Fin.val_castSucc, Fin.val_succ]

/-! ## §5 Opposite signs at the endpoints -/

/-- **Sign-change certificate.** `Q1 · Q2` takes opposite signs at the two
endpoints of every bracket. -/
theorem d2_bracket_sign (j : Fin 12) :
    (d2_Q1.eval (d2_bracketLo j) * d2_Q2.eval (d2_bracketLo j))
      * (d2_Q1.eval (d2_bracketHi j) * d2_Q2.eval (d2_bracketHi j)) < 0 := by
  fin_cases j <;>
    norm_num [d2_bracketLo, d2_bracketHi, d2_bracketLoN, d2_bracketHiN, d2_Q1, d2_Q2]

/-- `Q1 · Q2` evaluated at a rational point. -/
theorem d2_Pq_eval_factored (q : ℚ) :
    d2_Pq.eval q = d2_Q1.eval q * d2_Q2.eval q := by
  simp [d2_Pq, Polynomial.eval_mul]

/-- The real sextic product evaluated at a rational point. -/
theorem d2_P_eval_coe (q : ℚ) :
    (d2_Pq.map (algebraMap ℚ ℝ)).eval (q : ℝ) = ((d2_Pq.eval q : ℚ) : ℝ) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply (algebraMap ℚ ℝ) q

/-- The sign-change certificate, transported to `ℝ`. -/
theorem d2_bracket_signR (j : Fin 12) :
    (d2_Pq.map (algebraMap ℚ ℝ)).eval (d2_bracketLo j : ℝ)
      * (d2_Pq.map (algebraMap ℚ ℝ)).eval (d2_bracketHi j : ℝ) < 0 := by
  rw [d2_P_eval_coe, d2_P_eval_coe, d2_Pq_eval_factored, d2_Pq_eval_factored]
  exact_mod_cast d2_bracket_sign j

/-! ## §6 A root in every bracket -/

/-- **Each bracket contains a root of `Q1 · Q2`.** Intermediate value theorem for
`x ↦ P.eval x`, whose endpoint values have opposite signs. -/
theorem d2_exists_root_bracket (j : Fin 12) :
    ∃ x : ℝ, (d2_bracketLo j : ℝ) ≤ x ∧ x ≤ (d2_bracketHi j : ℝ) ∧
      (d2_Pq.map (algebraMap ℚ ℝ)).IsRoot x := by
  have hle : (d2_bracketLo j : ℝ) ≤ (d2_bracketHi j : ℝ) := by
    exact_mod_cast (d2_bracket_width j).le
  have hsign := d2_bracket_signR j
  have hne : (d2_Pq.map (algebraMap ℚ ℝ)).eval (d2_bracketLo j : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hsign
    exact absurd hsign (lt_irrefl (0 : ℝ))
  have hmem : (0 : ℝ) ∈ Set.uIcc ((d2_Pq.map (algebraMap ℚ ℝ)).eval (d2_bracketLo j : ℝ))
      ((d2_Pq.map (algebraMap ℚ ℝ)).eval (d2_bracketHi j : ℝ)) := by
    rw [Set.mem_uIcc]
    rcases le_or_gt ((d2_Pq.map (algebraMap ℚ ℝ)).eval (d2_bracketLo j : ℝ)) 0 with h | h
    · have hlt : (d2_Pq.map (algebraMap ℚ ℝ)).eval (d2_bracketLo j : ℝ) < 0 :=
        lt_of_le_of_ne h hne
      have hpos : 0 < (d2_Pq.map (algebraMap ℚ ℝ)).eval (d2_bracketHi j : ℝ) := by
        by_contra hc
        simp only [not_lt] at hc
        nlinarith
      exact Or.inl ⟨h, hpos.le⟩
    · have hneg : (d2_Pq.map (algebraMap ℚ ℝ)).eval (d2_bracketHi j : ℝ) < 0 := by
        by_contra hc
        simp only [not_lt] at hc
        nlinarith
      exact Or.inr ⟨hneg.le, h.le⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_uIcc
    (Polynomial.continuous (d2_Pq.map (algebraMap ℚ ℝ))).continuousOn hmem
  have hx' : x ∈ Set.Icc ((d2_bracketLo j : ℝ)) ((d2_bracketHi j : ℝ)) := by
    rwa [Set.uIcc_of_le hle] at hx
  exact ⟨x, hx'.1, hx'.2, hfx⟩

/-! ## §7 Every root lies in a bracket, hence so does every nonzero eigenvalue -/

/-- Brackets with `i < j` are strictly ordered. -/
theorem d2_bracket_disjoint (i j : Fin 12) (hij : i < j) :
    d2_bracketHi i < d2_bracketLo j := by
  have hlt : i.val < j.val := hij
  have hi : i.val < 12 := i.isLt
  have hj : j.val < 12 := j.isLt
  show d2_bracketHiN i.val < d2_bracketLoN j.val
  interval_cases i.val <;> interval_cases j.val <;>
    (norm_num at hlt) <;> norm_num [d2_bracketHiN, d2_bracketLoN]

/-- **Every root of `Q1 · Q2` lies in one of the twelve brackets.** Each bracket
contains a root (§6) and they are disjoint, so there are twelve distinct roots;
a degree-twelve polynomial cannot have a thirteenth. -/
theorem d2_root_mem_bracket (x : ℝ)
    (hx : (d2_Pq.map (algebraMap ℚ ℝ)).IsRoot x) :
    ∃ j : Fin 12, (d2_bracketLo j : ℝ) ≤ x ∧ x ≤ (d2_bracketHi j : ℝ) := by
  classical
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  choose r hr using d2_exists_root_bracket
  have hrroot : ∀ j, (d2_Pq.map (algebraMap ℚ ℝ)).IsRoot (r j) := fun j => (hr j).2.2
  have hinj : Function.Injective r := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : r i ≤ (d2_bracketHi i : ℝ) := (hr i).2.1
      have h2 : (d2_bracketLo j : ℝ) ≤ r j := (hr j).1
      have h3 : (d2_bracketHi i : ℝ) < (d2_bracketLo j : ℝ) := by
        exact_mod_cast d2_bracket_disjoint i j hlt
      rw [hij] at h1
      linarith
    · have h1 : r j ≤ (d2_bracketHi j : ℝ) := (hr j).2.1
      have h2 : (d2_bracketLo i : ℝ) ≤ r i := (hr i).1
      have h3 : (d2_bracketHi j : ℝ) < (d2_bracketLo i : ℝ) := by
        exact_mod_cast d2_bracket_disjoint j i hlt
      rw [← hij] at h1
      linarith
  have hxnot : x ∉ Finset.univ.image r := by
    intro hxmem
    rw [Finset.mem_image] at hxmem
    obtain ⟨j, -, hjr⟩ := hxmem
    exact hcon j (by rw [← hjr]; exact (hr j).1) (by rw [← hjr]; exact (hr j).2.1)
  have hPne : (d2_Pq.map (algebraMap ℚ ℝ)) ≠ 0 := d2_P_ne_zero
  have hsub : insert x (Finset.univ.image r) ⊆ (d2_Pq.map (algebraMap ℚ ℝ)).roots.toFinset := by
    intro y hy
    rw [Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots']
      exact ⟨hPne, hx⟩
    · rw [Finset.mem_image] at hy
      obtain ⟨j, -, rfl⟩ := hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots']
      exact ⟨hPne, hrroot j⟩
  have hcard : (insert x (Finset.univ.image r)).card = 13 := by
    rw [Finset.card_insert_of_notMem hxnot,
      Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have h13 : 13 ≤ (d2_Pq.map (algebraMap ℚ ℝ)).roots.toFinset.card := by
    rw [← hcard]
    exact Finset.card_le_card hsub
  have hle : (d2_Pq.map (algebraMap ℚ ℝ)).roots.toFinset.card ≤ 12 := by
    calc (d2_Pq.map (algebraMap ℚ ℝ)).roots.toFinset.card
        ≤ (d2_Pq.map (algebraMap ℚ ℝ)).roots.card := Multiset.toFinset_card_le _
      _ ≤ (d2_Pq.map (algebraMap ℚ ℝ)).natDegree := Polynomial.card_roots' _
      _ ≤ d2_Pq.natDegree := Polynomial.natDegree_map_le
      _ ≤ d2_Q1.natDegree + d2_Q2.natDegree := Polynomial.natDegree_mul_le
      _ ≤ 12 := by
          have h1 := d2_Q1_natDegree
          have h2 := d2_Q2_natDegree
          omega
  omega

/-- **Every nonzero eigenvalue of the head covariance lies in one of the twelve
brackets.** -/
theorem d2_nonzero_eigenvalue_mem_bracket (i : Fin d2_r) (h : d2_eigenvalues i ≠ 0) :
    ∃ j : Fin 12, (d2_bracketLo j : ℝ) ≤ d2_eigenvalues i
      ∧ d2_eigenvalues i ≤ (d2_bracketHi j : ℝ) := by
  have hroot := d2_eigenvalues_eq_zero_or_root i
  exact d2_root_mem_bracket _ (by simpa [d2_Pq] using hroot.resolve_left h)

/-! ## §8 Multiplicity of the zero eigenvalue

`charpoly = X^20 · P`, so `charpoly.roots = 0^20 + P.roots` as multisets, and
`P` has exactly twelve roots, all simple. -/

/-- The characteristic polynomial in product form. -/
theorem d2_headCovRaw_charpoly_eq_prod :
    d2_headCovRaw.charpoly
      = (X : Polynomial ℝ) ^ 20 * (d2_Pq.map (algebraMap ℚ ℝ)) := by
  rw [d2_headCovRaw_charpoly]
  simp [d2_Pq, Polynomial.map_mul, Polynomial.map_pow]

/-- **Multiplicity of the zero eigenvalue.** The root multiset of the head
covariance is twenty zeros plus the twelve roots of `Q1 · Q2`. -/
theorem d2_headCovRaw_charpoly_roots :
    d2_headCovRaw.charpoly.roots
      = (20 : ℕ) • ({(0 : ℝ)} : Multiset ℝ) + (d2_Pq.map (algebraMap ℚ ℝ)).roots := by
  rw [d2_headCovRaw_charpoly_eq_prod]
  rw [Polynomial.roots_mul
    (mul_ne_zero (pow_ne_zero 20 Polynomial.X_ne_zero) d2_P_ne_zero)]
  rw [Polynomial.roots_pow, Polynomial.roots_X]

/-- Root set: `{0} ∪ roots(Q1 · Q2)`. -/
theorem d2_headCovRaw_charpoly_roots_toFinset :
    d2_headCovRaw.charpoly.roots.toFinset
      = insert (0 : ℝ) (d2_Pq.map (algebraMap ℚ ℝ)).roots.toFinset := by
  rw [d2_headCovRaw_charpoly_roots]
  ext x
  simp [Multiset.mem_toFinset]

/-- The chosen bracket roots are injective (the brackets are disjoint). -/
theorem d2_bracket_roots_inj :
    ∃ r : Fin 12 → ℝ, Function.Injective r ∧
      (∀ j, (d2_bracketLo j : ℝ) ≤ r j ∧ r j ≤ (d2_bracketHi j : ℝ)) ∧
      (∀ j, (d2_Pq.map (algebraMap ℚ ℝ)).IsRoot (r j)) := by
  choose r hr using d2_exists_root_bracket
  refine ⟨r, ?_, fun j => ⟨(hr j).1, (hr j).2.1⟩, fun j => (hr j).2.2⟩
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : r i ≤ (d2_bracketHi i : ℝ) := (hr i).2.1
    have h2 : (d2_bracketLo j : ℝ) ≤ r j := (hr j).1
    have h3 : (d2_bracketHi i : ℝ) < (d2_bracketLo j : ℝ) := by
      exact_mod_cast d2_bracket_disjoint i j hlt
    rw [hij] at h1
    linarith
  · have h1 : r j ≤ (d2_bracketHi j : ℝ) := (hr j).2.1
    have h2 : (d2_bracketLo i : ℝ) ≤ r i := (hr i).1
    have h3 : (d2_bracketHi j : ℝ) < (d2_bracketLo i : ℝ) := by
      exact_mod_cast d2_bracket_disjoint j i hlt
    rw [← hij] at h1
    linarith

/-- **`Q1 · Q2` has exactly twelve roots**, one in each bracket. -/
theorem d2_P_roots_card :
    (d2_Pq.map (algebraMap ℚ ℝ)).roots.card = 12 := by
  obtain ⟨r, hinj, -, hrroot⟩ := d2_bracket_roots_inj
  have hsub : (Finset.univ.image r) ⊆ (d2_Pq.map (algebraMap ℚ ℝ)).roots.toFinset := by
    intro a ha
    obtain ⟨j, -, hja⟩ := Finset.mem_image.mp ha
    rw [← hja, Multiset.mem_toFinset, Polynomial.mem_roots d2_P_ne_zero]
    exact hrroot j
  have h12 : 12 ≤ (d2_Pq.map (algebraMap ℚ ℝ)).roots.card := by
    calc 12 = (Finset.univ.image r).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      _ ≤ (d2_Pq.map (algebraMap ℚ ℝ)).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (d2_Pq.map (algebraMap ℚ ℝ)).roots.card := Multiset.toFinset_card_le _
  have hle : (d2_Pq.map (algebraMap ℚ ℝ)).roots.card ≤ 12 := by
    calc (d2_Pq.map (algebraMap ℚ ℝ)).roots.card
        ≤ (d2_Pq.map (algebraMap ℚ ℝ)).natDegree := Polynomial.card_roots' _
      _ ≤ d2_Pq.natDegree := Polynomial.natDegree_map_le
      _ ≤ d2_Q1.natDegree + d2_Q2.natDegree := Polynomial.natDegree_mul_le
      _ ≤ 12 := by
          have h1 := d2_Q1_natDegree
          have h2 := d2_Q2_natDegree
          omega
  omega

/-! ## §9 The eigenvalue ordering and the indexed enclosure -/

theorem d2_bracketHi_mono_aux : ∀ a b : ℕ, a < 12 → b < 12 → a ≤ b →
    d2_bracketHiN a ≤ d2_bracketHiN b := by
  intro a b ha hb hab
  interval_cases a <;> interval_cases b <;>
    (norm_num at hab) <;> norm_num [d2_bracketHiN]

theorem d2_bracketLo_mono_aux : ∀ a b : ℕ, a < 12 → b < 12 → a ≤ b →
    d2_bracketLoN a ≤ d2_bracketLoN b := by
  intro a b ha hb hab
  interval_cases a <;> interval_cases b <;>
    (norm_num at hab) <;> norm_num [d2_bracketLoN]

theorem d2_bracketHi_mono {i j : Fin 12} (hij : i ≤ j) : d2_bracketHi i ≤ d2_bracketHi j :=
  d2_bracketHi_mono_aux i.val j.val i.isLt j.isLt hij

theorem d2_bracketLo_mono {i j : Fin 12} (hij : i ≤ j) : d2_bracketLo i ≤ d2_bracketLo j :=
  d2_bracketLo_mono_aux i.val j.val i.isLt j.isLt hij

/-! ### Step 1: `Q1 · Q2` has exactly the twelve bracket roots -/

/-- **The root multiset of `Q1 · Q2` is exactly the twelve bracket roots.** -/
theorem d2_P_roots_eq_bracket :
    ∃ r : Fin 12 → ℝ, Function.Injective r ∧
      (∀ j, (d2_bracketLo j : ℝ) ≤ r j ∧ r j ≤ (d2_bracketHi j : ℝ)) ∧
      (∀ j, (d2_Pq.map (algebraMap ℚ ℝ)).IsRoot (r j)) ∧
      (d2_Pq.map (algebraMap ℚ ℝ)).roots = Finset.univ.val.map r := by
  obtain ⟨r, hinj, hbr, hrroot⟩ := d2_bracket_roots_inj
  refine ⟨r, hinj, hbr, hrroot, ?_⟩
  have hnodup : (Finset.univ.val.map r).Nodup :=
    Multiset.Nodup.map hinj Finset.univ.nodup
  have hcount1 : ∀ a, (Finset.univ.val.map r).count a ≤ 1 :=
    fun a => Multiset.nodup_iff_count_le_one.mp hnodup a
  have hle : (Finset.univ.val.map r) ≤ (d2_Pq.map (algebraMap ℚ ℝ)).roots := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ Finset.univ.val.map r
    · have h1 : 0 < (Finset.univ.val.map r).count a := Multiset.count_pos.mpr ha
      have hroot : (d2_Pq.map (algebraMap ℚ ℝ)).IsRoot a := by
        obtain ⟨j, -, hja⟩ := Multiset.mem_map.mp ha
        rw [← hja]; exact hrroot j
      have h2 : 0 < (d2_Pq.map (algebraMap ℚ ℝ)).roots.count a := by
        rw [Multiset.count_pos, Polynomial.mem_roots d2_P_ne_zero]; exact hroot
      have := hcount1 a
      omega
    · have h0 : (Finset.univ.val.map r).count a = 0 := by
        rw [Multiset.count_eq_zero]; exact ha
      omega
  have hcard : (d2_Pq.map (algebraMap ℚ ℝ)).roots.card ≤ (Finset.univ.val.map r).card := by
    rw [d2_P_roots_card, Multiset.card_map]
    simp
  exact (Multiset.eq_of_le_of_card_le hle hcard).symm

/-! ### Step 2: threshold counts -/

theorem d2_P_roots_filter_gt (j : Fin 12) :
    ((d2_Pq.map (algebraMap ℚ ℝ)).roots.filter
      (fun x => (d2_bracketHi j : ℝ) < x)).card = 11 - j.val := by
  obtain ⟨r, hinj, hbr, hrroot, hroots⟩ := d2_P_roots_eq_bracket
  have hiff : ∀ k : Fin 12, ((d2_bracketHi j : ℝ) < r k) ↔ (j < k) := by
    intro k
    constructor
    · intro h
      by_contra hk
      rw [not_lt] at hk
      have h1 : r k ≤ (d2_bracketHi k : ℝ) := (hbr k).2
      have h2 : (d2_bracketHi k : ℝ) ≤ (d2_bracketHi j : ℝ) := by
        exact_mod_cast d2_bracketHi_mono hk
      linarith
    · intro hjk
      have h1 : (d2_bracketHi j : ℝ) < (d2_bracketLo k : ℝ) := by
        exact_mod_cast d2_bracket_disjoint j k hjk
      have h2 : (d2_bracketLo k : ℝ) ≤ r k := (hbr k).1
      linarith
  have hstep : (Multiset.filter (fun x => (d2_bracketHi j : ℝ) < x)
        ((d2_Pq.map (algebraMap ℚ ℝ)).roots))
      = Multiset.map r (Multiset.filter (fun k : Fin 12 => j < k) Finset.univ.val) := by
    rw [hroots, Multiset.filter_map]
    exact congrArg _ (Multiset.filter_congr (fun k _ => hiff k))
  rw [hstep, Multiset.card_map]
  have hfin : (Finset.univ.filter (fun k : Fin 12 => j < k)).card = 11 - j.val := by
    fin_cases j <;> decide
  rw [← hfin]
  rfl

theorem d2_P_roots_filter_ge (j : Fin 12) :
    ((d2_Pq.map (algebraMap ℚ ℝ)).roots.filter
      (fun x => (d2_bracketLo j : ℝ) ≤ x)).card = 12 - j.val := by
  obtain ⟨r, hinj, hbr, hrroot, hroots⟩ := d2_P_roots_eq_bracket
  have hiff : ∀ k : Fin 12, ((d2_bracketLo j : ℝ) ≤ r k) ↔ (j ≤ k) := by
    intro k
    constructor
    · intro h
      by_contra hk
      rw [not_le] at hk
      have h1 : (d2_bracketHi k : ℝ) < (d2_bracketLo j : ℝ) := by
        exact_mod_cast d2_bracket_disjoint k j hk
      have h2 : r k ≤ (d2_bracketHi k : ℝ) := (hbr k).2
      linarith
    · intro hjk
      have h1 : (d2_bracketLo j : ℝ) ≤ (d2_bracketLo k : ℝ) := by
        exact_mod_cast d2_bracketLo_mono hjk
      have h2 : (d2_bracketLo k : ℝ) ≤ r k := (hbr k).1
      linarith
  have hstep : (Multiset.filter (fun x => (d2_bracketLo j : ℝ) ≤ x)
        ((d2_Pq.map (algebraMap ℚ ℝ)).roots))
      = Multiset.map r (Multiset.filter (fun k : Fin 12 => j ≤ k) Finset.univ.val) := by
    rw [hroots, Multiset.filter_map]
    exact congrArg _ (Multiset.filter_congr (fun k _ => hiff k))
  rw [hstep, Multiset.card_map]
  have hfin : (Finset.univ.filter (fun k : Fin 12 => j ≤ k)).card = 12 - j.val := by
    fin_cases j <;> decide
  rw [← hfin]
  rfl

/-! ### Step 3: antitone initial segment -/

/-- For an antitone `f : Fin n → ℝ`, if exactly `k` entries exceed `c` then the
entry at position `k` is `≤ c`. -/
theorem antitone_apply_le_of_card_filter {n : ℕ} (f : Fin n → ℝ) (hmono : Antitone f)
    (c : ℝ) (k : Fin n) (hm : (Finset.univ.filter fun i => c < f i).card = k.val) :
    f k ≤ c := by
  by_contra hc
  rw [not_le] at hc
  have hsub : Finset.Iic k ⊆ Finset.univ.filter (fun i => c < f i) := by
    intro i hi
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, lt_of_lt_of_le hc (hmono (Finset.mem_Iic.mp hi))⟩
  have h1 := Finset.card_le_card hsub
  rw [hm] at h1
  have h2 : (Finset.Iic k).card = k.val + 1 := by simp
  omega

/-- Dual: if exactly `k + 1` entries are `≥ c` then the entry at position `k` is
`≥ c`. -/
theorem antitone_apply_ge_of_card_filter_ge {n : ℕ} (f : Fin n → ℝ) (hmono : Antitone f)
    (c : ℝ) (k : Fin n) (hm : (Finset.univ.filter fun i => c ≤ f i).card = k.val + 1) :
    c ≤ f k := by
  have hsub : Finset.univ.filter (fun i => c ≤ f i) ⊆ Finset.Iic k := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_Iic]
    by_contra hcon
    rw [not_le] at hcon
    have hIic : Finset.Iic i ⊆ Finset.univ.filter (fun i => c ≤ f i) := by
      intro l hl
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, le_trans hi.2 (hmono (Finset.mem_Iic.mp hl))⟩
    have h2 := Finset.card_le_card hIic
    rw [hm] at h2
    have h3 : (Finset.Iic i).card = i.val + 1 := by simp
    omega
  have heq : Finset.univ.filter (fun i => c ≤ f i) = Finset.Iic k :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hm]; simp)
  have hmem : k ∈ Finset.univ.filter (fun i => c ≤ f i) := by
    rw [heq]; exact Finset.mem_Iic.mpr le_rfl
  simpa using (Finset.mem_filter.mp hmem).2


/-! ### Step 4: transport to `eigenvalues₀` and the indexed enclosure -/

attribute [local instance] Classical.propDecidable

/-- The eigenvalue multiset is the root multiset of the characteristic polynomial. -/
theorem d2_eigenvalues₀_roots :
    Multiset.map d2_headCovRaw_herm.eigenvalues₀ Finset.univ.val
      = d2_headCovRaw.charpoly.roots := by
  rw [Matrix.IsHermitian.roots_charpoly_eq_eigenvalues₀ d2_headCovRaw_herm]
  simp

theorem d2_eigenvalues₀_card_filter_gt (j : Fin 12) :
    (Finset.univ.filter fun i : Fin 32 =>
      (d2_bracketHi j : ℝ) < d2_headCovRaw_herm.eigenvalues₀ i).card = 11 - j.val := by
  classical
  have h1 : (Finset.univ.filter fun i : Fin 32 =>
        (d2_bracketHi j : ℝ) < d2_headCovRaw_herm.eigenvalues₀ i).card
      = ((d2_headCovRaw.charpoly.roots).filter
          (fun x => (d2_bracketHi j : ℝ) < x)).card := by
    rw [← d2_eigenvalues₀_roots, Multiset.filter_map, Multiset.card_map]
    rfl
  rw [h1, d2_headCovRaw_charpoly_roots, Multiset.filter_add]
  have hpos : (0 : ℝ) < d2_bracketHi j := by
    have h1 := d2_bracket_pos j
    have h2 := d2_bracket_width j
    exact_mod_cast (lt_trans h1 h2)
  have hzero : (Multiset.filter (fun x => (d2_bracketHi j : ℝ) < x)
      ((20 : ℕ) • ({(0 : ℝ)} : Multiset ℝ))) = 0 := by
    simp [hpos.le]
  rw [hzero, Multiset.zero_add]
  exact d2_P_roots_filter_gt j

theorem d2_eigenvalues₀_card_filter_ge (j : Fin 12) :
    (Finset.univ.filter fun i : Fin 32 =>
      (d2_bracketLo j : ℝ) ≤ d2_headCovRaw_herm.eigenvalues₀ i).card = 12 - j.val := by
  classical
  have h1 : (Finset.univ.filter fun i : Fin 32 =>
        (d2_bracketLo j : ℝ) ≤ d2_headCovRaw_herm.eigenvalues₀ i).card
      = ((d2_headCovRaw.charpoly.roots).filter
          (fun x => (d2_bracketLo j : ℝ) ≤ x)).card := by
    rw [← d2_eigenvalues₀_roots, Multiset.filter_map, Multiset.card_map]
    rfl
  rw [h1, d2_headCovRaw_charpoly_roots, Multiset.filter_add]
  have hpos : (0 : ℝ) < d2_bracketLo j := by exact_mod_cast d2_bracket_pos j
  have hzero : (Multiset.filter (fun x => (d2_bracketLo j : ℝ) ≤ x)
      ((20 : ℕ) • ({(0 : ℝ)} : Multiset ℝ))) = 0 := by
    simp [d2_bracket_pos j]
  rw [hzero, Multiset.zero_add]
  exact d2_P_roots_filter_ge j

/-- **The indexed enclosure.** The `j`-th smallest positive eigenvalue (position
`11 - j` of the antitone `eigenvalues₀`) lies in the `j`-th rational bracket. -/
theorem d2_eigenvalues₀_bracket (j : Fin 12) :
    (d2_bracketLo j : ℝ) ≤
        d2_headCovRaw_herm.eigenvalues₀ (⟨11 - j.val, by omega⟩ : Fin 32)
      ∧ d2_headCovRaw_herm.eigenvalues₀ (⟨11 - j.val, by omega⟩ : Fin 32) ≤
        (d2_bracketHi j : ℝ) := by
  have hanti : Antitone d2_headCovRaw_herm.eigenvalues₀ := d2_headCovRaw_herm.eigenvalues₀_antitone
  constructor
  · refine antitone_apply_ge_of_card_filter_ge _ hanti _ (⟨11 - j.val, by omega⟩ : Fin 32) ?_
    rw [show 11 - j.val + 1 = 12 - j.val from by omega]
    exact d2_eigenvalues₀_card_filter_ge j
  · exact antitone_apply_le_of_card_filter _ hanti _ (⟨11 - j.val, by omega⟩ : Fin 32)
      (d2_eigenvalues₀_card_filter_gt j)

end SteinGate
