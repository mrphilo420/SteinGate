/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marco Mandap

# Obligation #7, the named residual — the Lee–Yang circle theorem, kernel-proved

The `OPEN_OBLIGATIONS.md` ledger listed one residual for obligation #7 that was
believed unformalizable: *"proving the Lee–Yang property itself for a concrete
ferromagnetic-Gibbs measure (Asano contraction / the Lee–Yang circle theorem) —
Mathlib has no Gibbs measures."* That belief conflated infinite-volume Gibbs
states (which Mathlib indeed cannot state) with the finite-volume statement the
SteinGate chain actually consumes: a **finite** ferromagnetic lattice gas is
just a finitely-supported probability measure, and the Lee–Yang circle theorem
for it is a statement of pure finite algebra about the partition polynomial.
This file kernel-proves it.

## Statement

For a finite site set `V` and real pair couplings `|a_{uv}| ≤ 1` (ferromagnetic
lattice gas / Ising model: `a_{uv} = e^{−2βJ_{uv}} ∈ (0,1]` for `J_{uv} ≥ 0`),
the partition polynomial
  `Q(ξ) = ∑_{S ⊆ V} (∏_{{u,v} crossing S} a_{uv}) · ξ^{|S|}`
has **all its zeros on the unit circle** `|ξ| = 1` (`leeYang_circle`).

## Proof route (Asano 1970 / Ruelle PRL 1971, with a formalization-friendly twist)

1. **Asano contraction** (`asano_contraction`): if the multiaffine
   `α + βs + γt + δst` never vanishes on the open unit bidisk, neither does the
   contraction `α + δu` on the open unit disk. Ruelle proves this with Dyson's
   Riemann-sphere involution argument; we instead use a **diagonal/Vieta
   trick** that avoids all topology: the diagonal quadratic
   `q(X) = δX² + (β+γ)X + α = Φ(X,X)` has no roots in the open disk, so the
   product of its two roots — which is `α/δ` by Vieta — has modulus `≥ 1`,
   which is exactly the nonvanishing of `α + δu` for `|u| < 1`.
2. **Edge factor stability** (`edge_factor_ne_zero`): the single-edge Ising
   polynomial `1 + as + at + st` (`|a| ≤ 1` real) has no zeros in the open
   bidisk — via the identity `‖1+as‖² − ‖a+s‖² = (1−a²)(1−‖s‖²) ≥ 0`.
3. **Edge transfer** (`edge_transfer`): if `A + Bs + Ct + Dst` never vanishes
   on the bidisk, neither does `A + aBs + aCt + Dst` for real `|a| ≤ 1`. This
   is the two-contraction Asano step compressed to a pure scalar lemma:
   multiply by the edge factor in fresh variables `(s', t')`, contract
   `(s,s')`, then contract `(t,t')` — both contractions via step 1.
4. **Multivariate Lee–Yang** (`multiSum_isingCoeff_ne_zero`): by induction over
   the edge list, switching on one edge at a time via step 3, the multivariate
   partition function has no zeros in the open unit polydisk. Base case: no
   edges, `∏_v (z_v + 1) ≠ 0`.
5. **Circle theorem** (`leeYang_circle`): the diagonal `Q(ξ) = Z(ξ,…,ξ)` has no
   zeros in `|ξ| < 1` by step 4; the crossing weight is invariant under
   `S ↦ Sᶜ`, giving the self-inversive symmetry `Q(ξ) = ξ^{|V|}·Q(1/ξ)`, which
   reflects "no zeros inside" to "no zeros outside". Hence all zeros lie on
   `|ξ| = 1`.

## What this closes and what honestly remains

Closed here, in kernel: the Lee–Yang circle theorem itself, for an arbitrary
finite site set and arbitrary real couplings `|a| ≤ 1` — the exact theorem the
ledger said "Mathlib cannot state."

Still open (and now stated *precisely* rather than as a folklore gap): the
zeros lie on the unit circle, but the SteinGate sharp-rate interface
(`LeeYangPairProperty`, `mixedLeeYang_sharp_lclt`) needs them on the closed
**left half** of that circle (`Re ζ ≤ 0`, the arc condition). That holds at
weak coupling / high temperature (the Lee–Yang zeros then cluster near
`ξ = −1`) but genuinely fails at strong coupling, so it must remain a
hypothesis; it is now a *finite, checkable* inequality about a concrete
polynomial's roots rather than an unformalizable theory gap.

**References.** T. Asano, *J. Phys. Soc. Japan* **29** (1970) 350;
D. Ruelle, *Extension of the Lee–Yang circle theorem*, Phys. Rev. Lett. **26**
(1971) 303–304 (Dyson's involution argument replaced here by the diagonal
Vieta trick); T. D. Lee & C. N. Yang, *Phys. Rev.* **87** (1952) 410–419,
Theorem 3.
-/
import Mathlib
import SteinGate.Lattice.LeeYangPairs

namespace SteinGate

open Complex

/-! ## Step 1 — the Asano contraction lemma -/

/-- **Asano contraction** (Asano 1970; Ruelle PRL 1971, Lemma). *If the
multiaffine polynomial `α + βs + γt + δst` has no zeros in the open unit
bidisk, then the Asano contraction `α + δu` has no zeros in the open unit
disk.* Proof by the diagonal/Vieta trick: `α ≠ 0` from `(s,t) = (0,0)`; if
`δ ≠ 0`, the diagonal quadratic `δX² + (β+γ)X + α` has no roots in the open
disk (its values are `Φ(X,X)`), so the product of its two roots — `α/δ` by
Vieta — has modulus `≥ 1`; the sole root `−α/δ` of the contraction is
therefore outside the open disk. -/
theorem asano_contraction {α β γ δ : ℂ}
    (h : ∀ s t : ℂ, ‖s‖ < 1 → ‖t‖ < 1 → α + β * s + γ * t + δ * (s * t) ≠ 0) :
    ∀ u : ℂ, ‖u‖ < 1 → α + δ * u ≠ 0 := by
  intro u hu hcontra
  have hα : α ≠ 0 := by
    have h00 := h 0 0 (by norm_num) (by norm_num)
    simpa using h00
  have hδ : δ ≠ 0 := by
    intro hδ0
    rw [hδ0, zero_mul, add_zero] at hcontra
    exact hα hcontra
  -- u = −α/δ, so ‖α/δ‖ < 1
  have huval : u = -α / δ := by
    rw [eq_div_iff hδ]
    linear_combination hcontra
  have hlt : ‖α / δ‖ < 1 := by
    have h1 : ‖-α / δ‖ < 1 := huval ▸ hu
    rwa [neg_div, norm_neg] at h1
  -- factor the diagonal quadratic δX² + (β+γ)X + α = δ(X−r₁)(X−r₂)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((β + γ) ^ 2 - 4 * δ * α) (n := 2)
    (by norm_num)
  set r₁ : ℂ := (-(β + γ) + w) / (2 * δ) with hr₁
  set r₂ : ℂ := (-(β + γ) - w) / (2 * δ) with hr₂
  have h2δ : (2 : ℂ) * δ ≠ 0 := mul_ne_zero two_ne_zero hδ
  have h4δ2 : (4 : ℂ) * δ ^ 2 ≠ 0 := by
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hδ)
  have hA : (2 * δ) * r₁ = -(β + γ) + w := by
    rw [hr₁, mul_div_cancel₀ _ h2δ]
  have hB : (2 * δ) * r₂ = -(β + γ) - w := by
    rw [hr₂, mul_div_cancel₀ _ h2δ]
  have hfact : ∀ X : ℂ, δ * X ^ 2 + (β + γ) * X + α = δ * (X - r₁) * (X - r₂) := by
    intro X
    have key : (4 * δ ^ 2) * (δ * (X - r₁) * (X - r₂))
        = (4 * δ ^ 2) * (δ * X ^ 2 + (β + γ) * X + α) := by
      calc (4 * δ ^ 2) * (δ * (X - r₁) * (X - r₂))
          = δ * ((2 * δ) * X - (2 * δ) * r₁) * ((2 * δ) * X - (2 * δ) * r₂) := by ring
        _ = δ * (2 * δ * X - (-(β + γ) + w)) * (2 * δ * X - (-(β + γ) - w)) := by
            rw [hA, hB]
        _ = (4 * δ ^ 2) * (δ * X ^ 2 + (β + γ) * X + α) := by
            linear_combination (-δ : ℂ) * hw
    exact (mul_left_cancel₀ h4δ2 key).symm
  -- each root of the diagonal quadratic is outside the open disk
  have hroot : ∀ r : ℂ, δ * r ^ 2 + (β + γ) * r + α = 0 → 1 ≤ ‖r‖ := by
    intro r hr
    by_contra hlt1
    rw [not_le] at hlt1
    exact h r r hlt1 hlt1 (by linear_combination hr)
  have hr₁root : δ * r₁ ^ 2 + (β + γ) * r₁ + α = 0 := by
    rw [hfact r₁]; ring
  have hr₂root : δ * r₂ ^ 2 + (β + γ) * r₂ + α = 0 := by
    rw [hfact r₂]; ring
  have h1 : 1 ≤ ‖r₁‖ := hroot r₁ hr₁root
  have h2 : 1 ≤ ‖r₂‖ := hroot r₂ hr₂root
  -- Vieta: r₁·r₂ = α/δ
  have hvieta : r₁ * r₂ = α / δ := by
    rw [eq_div_iff hδ]
    linear_combination -(hfact 0)
  have hge : (1 : ℝ) ≤ ‖α / δ‖ := by
    rw [← hvieta, norm_mul]
    nlinarith [norm_nonneg r₁, norm_nonneg r₂]
  linarith

/-! ## Step 2 — the single-edge Ising factor is bidisk-stable -/

/-- **Edge factor stability.** *For real `|a| ≤ 1` the single-edge Ising
polynomial `1 + as + at + st` has no zeros in the open unit bidisk.* The
Möbius computation: solving for `t` gives `t = −(1+as)/(a+s)`, and
`‖1+as‖² − ‖a+s‖² = (1−a²)(1−‖s‖²) ≥ 0` forces `‖t‖ ≥ 1`. -/
theorem edge_factor_ne_zero {a : ℝ} (ha : |a| ≤ 1) {s t : ℂ}
    (hs : ‖s‖ < 1) (ht : ‖t‖ < 1) :
    (1 : ℂ) + (a : ℂ) * s + (a : ℂ) * t + s * t ≠ 0 := by
  intro hzero
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [abs_nonneg a, sq_abs a]
  -- key normSq identity: ‖1+as‖² − ‖a+s‖² = (1−a²)(1−‖s‖²)
  have hkey : normSq (1 + (a : ℂ) * s) - normSq ((a : ℂ) + s)
      = (1 - a ^ 2) * (1 - normSq s) := by
    simp only [normSq_apply, add_re, add_im, one_re, one_im, ofReal_re, ofReal_im,
      mul_re, mul_im]
    ring
  have hs2 : normSq s < 1 := by
    have hsq := Complex.sq_norm s
    nlinarith [norm_nonneg s]
  by_cases hden : (a : ℂ) + s = 0
  · -- then s = −a real, and the equation forces 1 − a² = 0 while ‖s‖ = |a| < 1
    have hsval : s = -(a : ℂ) := by linear_combination hden
    rw [hsval] at hzero hs
    have hnorm : ‖(-(a : ℂ))‖ = |a| := by
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm] at hs
    have hone : (1 : ℂ) - (a : ℂ) ^ 2 = 0 := by linear_combination hzero
    have hre : (1 : ℝ) - a ^ 2 = 0 := by
      have hcast : ((1 - a ^ 2 : ℝ) : ℂ) = 0 := by push_cast; linear_combination hone
      exact_mod_cast hcast
    have hpos : (0 : ℝ) < (1 - |a|) * (1 + |a|) :=
      mul_pos (by linarith) (by linarith [abs_nonneg a])
    nlinarith [sq_abs a]
  · -- t = −(1+as)/(a+s); compare normSq
    have htval : t = -(1 + (a : ℂ) * s) / ((a : ℂ) + s) := by
      rw [eq_div_iff hden]
      linear_combination hzero
    have hnum_ge : normSq ((a : ℂ) + s) ≤ normSq (1 + (a : ℂ) * s) := by
      nlinarith [normSq_nonneg s]
    have htn : normSq t = normSq (1 + (a : ℂ) * s) / normSq ((a : ℂ) + s) := by
      rw [htval, ← normSq_neg (1 + (a : ℂ) * s)]
      exact normSq_div _ _
    have hdenpos : 0 < normSq ((a : ℂ) + s) := normSq_pos.mpr hden
    have ht1 : (1 : ℝ) ≤ normSq t := by
      rw [htn, le_div_iff₀ hdenpos, one_mul]
      exact hnum_ge
    have ht2 : normSq t < 1 := by
      have htq := Complex.sq_norm t
      nlinarith [norm_nonneg t]
    linarith

/-! ## Step 3 — the edge-transfer lemma (double Asano contraction, scalarized) -/

/-- **Edge transfer.** *If `A + Bs + Ct + Dst` has no zeros in the open unit
bidisk, then neither does `A + aBs + aCt + Dst` for real `|a| ≤ 1`.* This is
one full Asano edge-attachment: multiply by the fresh-variable edge factor
`1 + as' + at' + s't'` (stable by `edge_factor_ne_zero`), contract `(s,s')`,
then contract `(t,t')` — each contraction via `asano_contraction`. -/
theorem edge_transfer {A B C D : ℂ} {a : ℝ} (ha : |a| ≤ 1)
    (h : ∀ s t : ℂ, ‖s‖ < 1 → ‖t‖ < 1 → A + B * s + C * t + D * (s * t) ≠ 0) :
    ∀ s t : ℂ, ‖s‖ < 1 → ‖t‖ < 1 →
      A + (a : ℂ) * B * s + (a : ℂ) * C * t + D * (s * t) ≠ 0 := by
  -- first contraction: (s, s') ↦ σ, for every fixed t, t' in the disk
  have step1 : ∀ t t' σ : ℂ, ‖t‖ < 1 → ‖t'‖ < 1 → ‖σ‖ < 1 →
      (A + C * t) * (1 + (a : ℂ) * t') + (B + D * t) * ((a : ℂ) + t') * σ ≠ 0 := by
    intro t t' σ htn ht'n hσn
    have hbase : ∀ s s' : ℂ, ‖s‖ < 1 → ‖s'‖ < 1 →
        (A + C * t) * (1 + (a : ℂ) * t')
          + (B + D * t) * (1 + (a : ℂ) * t') * s
          + (A + C * t) * ((a : ℂ) + t') * s'
          + (B + D * t) * ((a : ℂ) + t') * (s * s') ≠ 0 := by
      intro s s' hsn hs'n
      have hΦc : A + B * s + C * t + D * (s * t) ≠ 0 := h s t hsn htn
      have hΦe : (1 : ℂ) + (a : ℂ) * s' + (a : ℂ) * t' + s' * t' ≠ 0 :=
        edge_factor_ne_zero ha hs'n ht'n
      have hprod := mul_ne_zero hΦc hΦe
      intro hcontra
      exact hprod (by linear_combination hcontra)
    exact asano_contraction hbase σ hσn
  -- second contraction: (t, t') ↦ τ, for every fixed s in the disk
  intro s t hsn htn
  have step2 : ∀ τ : ℂ, ‖τ‖ < 1 →
      (A + (a : ℂ) * B * s) + ((a : ℂ) * C + D * s) * τ ≠ 0 := by
    have hbase : ∀ u u' : ℂ, ‖u‖ < 1 → ‖u'‖ < 1 →
        (A + (a : ℂ) * B * s) + (C + (a : ℂ) * D * s) * u
          + ((a : ℂ) * A + B * s) * u'
          + ((a : ℂ) * C + D * s) * (u * u') ≠ 0 := by
      intro u u' hun hu'n
      have h1 := step1 u u' s hun hu'n hsn
      intro hcontra
      exact h1 (by linear_combination hcontra)
    exact asano_contraction hbase
  have hfin := step2 t htn
  intro hcontra
  exact hfin (by linear_combination hcontra)

/-! ## Step 4 — the multivariate Lee–Yang theorem by edge induction -/

section CrossingWeight

variable {V : Type*}

/-- Whether the (unordered) pair `{u,v}` crosses the boundary of `S` — exactly
one endpoint occupied. -/
def crosses (u v : V) (S : Finset V) : Prop := ¬((u ∈ S) ↔ (v ∈ S))

instance [DecidableEq V] (u v : V) (S : Finset V) : Decidable (crosses u v S) := by
  unfold crosses; infer_instance

lemma not_crosses_of_notMem {u v : V} {S : Finset V} (hu : u ∉ S) (hv : v ∉ S) :
    ¬ crosses u v S := fun hc => hc (iff_of_false hu hv)

lemma not_crosses_of_mem {u v : V} {S : Finset V} (hu : u ∈ S) (hv : v ∈ S) :
    ¬ crosses u v S := fun hc => hc (iff_of_true hu hv)

lemma crosses_of_mem_notMem {u v : V} {S : Finset V} (hu : u ∈ S) (hv : v ∉ S) :
    crosses u v S := fun hiff => hv (hiff.mp hu)

lemma crosses_of_notMem_mem {u v : V} {S : Finset V} (hu : u ∉ S) (hv : v ∈ S) :
    crosses u v S := fun hiff => hu (hiff.mpr hv)

variable [DecidableEq V]

/-- The Ising/lattice-gas coefficient of the occupation set `S` for an edge
list `L`: the product of the couplings of all crossing edges. -/
def isingCoeff (L : List (V × V × ℝ)) (S : Finset V) : ℝ :=
  (L.map fun p => if crosses p.1 p.2.1 S then p.2.2 else 1).prod

@[simp] lemma isingCoeff_nil (S : Finset V) :
    isingCoeff ([] : List (V × V × ℝ)) S = 1 := rfl

lemma isingCoeff_cons (p : V × V × ℝ) (L : List (V × V × ℝ)) (S : Finset V) :
    isingCoeff (p :: L) S
      = (if crosses p.1 p.2.1 S then p.2.2 else 1) * isingCoeff L S := by
  unfold isingCoeff
  rw [List.map_cons, List.prod_cons]

end CrossingWeight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The multivariate partition function
`Z(z) = ∑_{S ⊆ V} c(S) ∏_{v ∈ S} z_v` of a coefficient family `c`. -/
noncomputable def multiSum (c : Finset V → ℝ) (z : V → ℂ) : ℂ :=
  ∑ S : Finset V, (c S : ℂ) * ∏ v ∈ S, z v

/-- One of the four `u,v`-blocks of `multiSum`: coefficients transported by
`g ∈ {id, insert u, insert v, insert u ∘ insert v}`, sites ranging over the
subsets avoiding both `u` and `v`. -/
noncomputable def blockSum (c : Finset V → ℝ) (u v : V) (g : Finset V → Finset V)
    (z : V → ℂ) : ℂ :=
  ∑ S ∈ ((Finset.univ.erase u).erase v).powerset, (c (g S) : ℂ) * ∏ x ∈ S, z x

lemma notMem_of_mem_powerset_block {u v : V} {S : Finset V}
    (hS : S ∈ ((Finset.univ.erase u).erase v).powerset) : u ∉ S ∧ v ∉ S := by
  have hsub := Finset.mem_powerset.mp hS
  constructor
  · intro hu
    have := hsub hu
    exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase this)).1 rfl
  · intro hv
    exact (Finset.mem_erase.mp (hsub hv)).1 rfl

/-- **The four-block decomposition.** *For `u ≠ v`,*
`multiSum c z = A + B·z_u + C·z_v + D·z_u z_v` *where the blocks `A,B,C,D` are
sums over subsets avoiding `u,v` (hence independent of `z_u, z_v`).* -/
lemma multiSum_eq_blocks (c : Finset V → ℝ) {u v : V} (huv : u ≠ v) (z : V → ℂ) :
    multiSum c z
      = blockSum c u v id z
        + blockSum c u v (insert u) z * z u
        + blockSum c u v (insert v) z * z v
        + blockSum c u v (fun S => insert u (insert v S)) z * (z u * z v) := by
  classical
  set W := (Finset.univ.erase u).erase v with hW
  have hvW : v ∉ W := Finset.notMem_erase v _
  have huW : u ∉ insert v W := by
    rw [Finset.mem_insert]
    rintro (h | hu)
    · exact huv h
    · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1 rfl
  have huniv : insert u (insert v W) = Finset.univ := by
    rw [hW, Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩),
      Finset.insert_erase (Finset.mem_univ u)]
  have hsum : multiSum c z
      = ∑ S ∈ (insert u (insert v W)).powerset, (c S : ℂ) * ∏ x ∈ S, z x := by
    rw [huniv]
    unfold multiSum
    rw [← Finset.powerset_univ]
  rw [hsum, Finset.sum_powerset_insert huW, Finset.sum_powerset_insert hvW,
    Finset.sum_powerset_insert hvW]
  -- now four sums over W.powerset; identify each with its block
  have hmemS : ∀ S ∈ W.powerset, u ∉ S ∧ v ∉ S := by
    intro S hS
    rw [hW] at hS
    exact notMem_of_mem_powerset_block hS
  have e1 : ∑ S ∈ W.powerset, (c S : ℂ) * ∏ x ∈ S, z x = blockSum c u v id z := by
    rw [blockSum, ← hW]
    simp only [id_eq]
  have e2 : ∑ S ∈ W.powerset, (c (insert v S) : ℂ) * ∏ x ∈ insert v S, z x
      = blockSum c u v (insert v) z * z v := by
    rw [blockSum, ← hW, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.prod_insert (hmemS S hS).2]
    ring
  have e3 : ∑ S ∈ W.powerset, (c (insert u S) : ℂ) * ∏ x ∈ insert u S, z x
      = blockSum c u v (insert u) z * z u := by
    rw [blockSum, ← hW, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.prod_insert (hmemS S hS).1]
    ring
  have e4 : ∑ S ∈ W.powerset,
        (c (insert u (insert v S)) : ℂ) * ∏ x ∈ insert u (insert v S), z x
      = blockSum c u v (fun S => insert u (insert v S)) z * (z u * z v) := by
    rw [blockSum, ← hW, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hunotin : u ∉ insert v S := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact huv h
      · exact (hmemS S hS).1 h
    rw [Finset.prod_insert hunotin, Finset.prod_insert (hmemS S hS).2]
    ring
  rw [e1, e2, e3, e4]
  ring

/-- The blocks do not depend on the values of `z` at `u` and `v`. -/
lemma blockSum_update (c : Finset V → ℝ) {u v : V} (g : Finset V → Finset V)
    (z : V → ℂ) (s t : ℂ) :
    blockSum c u v g (Function.update (Function.update z u s) v t)
      = blockSum c u v g z := by
  unfold blockSum
  refine Finset.sum_congr rfl fun S hS => ?_
  congr 1
  refine Finset.prod_congr rfl fun x hx => ?_
  have hmem := notMem_of_mem_powerset_block (u := u) (v := v) hS
  have hxu : x ≠ u := fun h => hmem.1 (h ▸ hx)
  have hxv : x ≠ v := fun h => hmem.2 (h ▸ hx)
  rw [Function.update_apply, ite_eq_right hxv, Function.update_apply, ite_eq_right hxu]

/-- **The multivariate Lee–Yang theorem** (Asano 1970 / Ruelle 1971, Lee–Yang
special case). *For any finite edge list with real couplings `|a_e| ≤ 1`, the
multivariate partition function has no zeros in the open unit polydisk.* -/
theorem multiSum_isingCoeff_ne_zero (L : List (V × V × ℝ))
    (hL : ∀ p ∈ L, |p.2.2| ≤ 1) :
    ∀ z : V → ℂ, (∀ x, ‖z x‖ < 1) → multiSum (isingCoeff L) z ≠ 0 := by
  induction L with
  | nil =>
    intro z hz
    have hprod : multiSum (isingCoeff ([] : List (V × V × ℝ))) z
        = ∏ x : V, (z x + 1) := by
      unfold multiSum
      simp only [isingCoeff_nil, Complex.ofReal_one, one_mul]
      rw [Finset.prod_add, Finset.powerset_univ]
      refine (Finset.sum_congr rfl fun S _ => ?_).symm
      rw [Finset.prod_const_one, mul_one]
    rw [hprod]
    refine Finset.prod_ne_zero_iff.mpr fun x _ hzero => ?_
    have hx1 : z x = -1 := by linear_combination hzero
    have : ‖z x‖ = 1 := by rw [hx1]; simp
    linarith [hz x]
  | cons p L ih =>
    obtain ⟨u, v, a⟩ := p
    have ha : |a| ≤ 1 := hL (u, v, a) List.mem_cons_self
    have hL' : ∀ q ∈ L, |q.2.2| ≤ 1 := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    intro z hz
    by_cases huv : u = v
    · -- degenerate loop edge: never crosses, coefficient unchanged
      have hcoeff : isingCoeff ((u, v, a) :: L) = isingCoeff L := by
        funext S
        rw [isingCoeff_cons]
        have hnc : ¬ crosses u v S := by
          subst huv
          exact fun hc => hc Iff.rfl
        rw [ite_eq_right hnc, one_mul]
      rw [hcoeff]
      exact ih hL' z hz
    · -- genuine edge: decompose, transfer, reassemble
      set c := isingCoeff L with hc
      set A := blockSum c u v id z with hA
      set B := blockSum c u v (insert u) z with hB
      set C := blockSum c u v (insert v) z with hC
      set D := blockSum c u v (fun S => insert u (insert v S)) z with hD
      -- the bidisk hypothesis for (A,B,C,D), from the inductive hypothesis
      have hbase : ∀ s t : ℂ, ‖s‖ < 1 → ‖t‖ < 1 →
          A + B * s + C * t + D * (s * t) ≠ 0 := by
        intro s t hsn htn
        set z' := Function.update (Function.update z u s) v t with hz'
        have hz'disk : ∀ x, ‖z' x‖ < 1 := by
          intro x
          rw [hz', Function.update_apply]
          split
          · exact htn
          · rw [Function.update_apply]
            split
            · exact hsn
            · exact hz x
        have hne := ih hL' z' hz'disk
        rw [multiSum_eq_blocks c huv z'] at hne
        rw [hz'] at hne
        rw [blockSum_update, blockSum_update, blockSum_update, blockSum_update] at hne
        have hz'u : Function.update (Function.update z u s) v t u = s := by
          rw [Function.update_apply, ite_eq_right huv, Function.update_self]
        have hz'v : Function.update (Function.update z u s) v t v = t := by
          rw [Function.update_self]
        rw [hz'u, hz'v] at hne
        exact hne
      -- transfer the edge weight through the blocks
      have htr := edge_transfer ha hbase (z u) (z v) (hz u) (hz v)
      -- blocks of the new coefficient family
      have hcW : ∀ S, isingCoeff ((u, v, a) :: L) S
          = (if crosses u v S then a else 1) * c S := fun S => isingCoeff_cons _ _ _
      have hA' : blockSum (isingCoeff ((u, v, a) :: L)) u v id z = A := by
        rw [hA]
        unfold blockSum
        refine Finset.sum_congr rfl fun S hS => ?_
        have hmem := notMem_of_mem_powerset_block (u := u) (v := v) hS
        simp only [id_eq]
        rw [hcW, ite_eq_right (not_crosses_of_notMem hmem.1 hmem.2), one_mul]
      have hB' : blockSum (isingCoeff ((u, v, a) :: L)) u v (insert u) z
          = (a : ℂ) * B := by
        rw [hB]
        unfold blockSum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hmem := notMem_of_mem_powerset_block (u := u) (v := v) hS
        have hcr : crosses u v (insert u S) :=
          crosses_of_mem_notMem (Finset.mem_insert_self u S)
            (by rw [Finset.mem_insert]
                rintro (h | h)
                · exact huv h.symm
                · exact hmem.2 h)
        rw [hcW, ite_eq_left hcr]
        push_cast
        ring
      have hC' : blockSum (isingCoeff ((u, v, a) :: L)) u v (insert v) z
          = (a : ℂ) * C := by
        rw [hC]
        unfold blockSum
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hmem := notMem_of_mem_powerset_block (u := u) (v := v) hS
        have hcr : crosses u v (insert v S) :=
          crosses_of_notMem_mem
            (by rw [Finset.mem_insert]
                rintro (h | h)
                · exact huv h
                · exact hmem.1 h)
            (Finset.mem_insert_self v S)
        rw [hcW, ite_eq_left hcr]
        push_cast
        ring
      have hD' : blockSum (isingCoeff ((u, v, a) :: L)) u v
          (fun S => insert u (insert v S)) z = D := by
        rw [hD]
        unfold blockSum
        refine Finset.sum_congr rfl fun S hS => ?_
        have hcr : ¬ crosses u v (insert u (insert v S)) :=
          not_crosses_of_mem (Finset.mem_insert_self u _)
            (Finset.mem_insert_of_mem (Finset.mem_insert_self v S))
        rw [hcW, ite_eq_right hcr, one_mul]
      rw [multiSum_eq_blocks (isingCoeff ((u, v, a) :: L)) huv z, hA', hB', hC', hD']
      intro hcontra
      exact htr (by linear_combination hcontra)

/-! ## Step 5 — the circle theorem for the univariate partition polynomial -/

/-- The univariate partition function
`Q(ξ) = ∑_{S ⊆ V} c_L(S) ξ^{|S|}` (the diagonal of `multiSum`). -/
noncomputable def isingPartitionFun (L : List (V × V × ℝ)) (ξ : ℂ) : ℂ :=
  ∑ S : Finset V, (isingCoeff L S : ℂ) * ξ ^ S.card

lemma isingPartitionFun_eq_multiSum (L : List (V × V × ℝ)) (ξ : ℂ) :
    isingPartitionFun L ξ = multiSum (isingCoeff L) (fun _ => ξ) := by
  unfold isingPartitionFun multiSum
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_const]

/-- No zeros in the open unit disk (from the multivariate theorem, on the
diagonal). -/
theorem isingPartitionFun_ne_zero_of_norm_lt_one (L : List (V × V × ℝ))
    (hL : ∀ p ∈ L, |p.2.2| ≤ 1) {ξ : ℂ} (hξ : ‖ξ‖ < 1) :
    isingPartitionFun L ξ ≠ 0 := by
  rw [isingPartitionFun_eq_multiSum]
  exact multiSum_isingCoeff_ne_zero L hL _ (fun _ => hξ)

/-- The crossing weight is invariant under complementation: an edge crosses
`Sᶜ` iff it crosses `S`. -/
lemma isingCoeff_compl (L : List (V × V × ℝ)) (S : Finset V) :
    isingCoeff L Sᶜ = isingCoeff L S := by
  unfold isingCoeff
  congr 1
  refine List.map_congr_left fun p _ => ?_
  have hiff : crosses p.1 p.2.1 Sᶜ ↔ crosses p.1 p.2.1 S := by
    unfold crosses
    rw [Finset.mem_compl, Finset.mem_compl, not_iff_not]
    exact not_iff_not
  exact if_congr hiff rfl rfl

omit [Fintype V] in
/-- The constant coefficient is `1` (no edge crosses the empty set). -/
lemma isingCoeff_empty (L : List (V × V × ℝ)) :
    isingCoeff L (∅ : Finset V) = 1 := by
  unfold isingCoeff
  rw [List.prod_eq_one]
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  rw [ite_eq_right (not_crosses_of_notMem (Finset.notMem_empty _) (Finset.notMem_empty _))]

/-- `Q(0) = 1`. -/
lemma isingPartitionFun_zero (L : List (V × V × ℝ)) :
    isingPartitionFun L (0 : ℂ) = (1 : ℂ) := by
  unfold isingPartitionFun
  rw [Finset.sum_eq_single (∅ : Finset V)]
  · rw [Finset.card_empty, pow_zero, mul_one, isingCoeff_empty (V := V) L]
    norm_num
  · intro S _ hS
    have hcard : S.card ≠ 0 := fun h => hS (Finset.card_eq_zero.mp h)
    rw [zero_pow hcard, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Self-inversive symmetry.** *For `ξ ≠ 0`,*
`Q(ξ) = ξ^{|V|} · Q(ξ⁻¹)` — the reflection coming from `S ↦ Sᶜ` invariance of
the crossing weight. -/
lemma isingPartitionFun_reflect (L : List (V × V × ℝ)) {ξ : ℂ} (hξ : ξ ≠ 0) :
    isingPartitionFun L ξ = ξ ^ (Fintype.card V) * isingPartitionFun L ξ⁻¹ := by
  unfold isingPartitionFun
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv
    (⟨fun S : Finset V => Sᶜ, fun S : Finset V => Sᶜ, compl_compl, compl_compl⟩ :
      Equiv.Perm (Finset V)) _ _ fun S => ?_
  simp only [Equiv.coe_fn_mk]
  rw [isingCoeff_compl, Finset.card_compl]
  have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hpow : ξ ^ (Fintype.card V - S.card) * ξ ^ S.card = ξ ^ (Fintype.card V) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hn : ξ ^ (Fintype.card V) ≠ 0 := pow_ne_zero _ hξ
  have hfrac : (ξ⁻¹) ^ (Fintype.card V - S.card)
      = ξ ^ S.card * (ξ ^ (Fintype.card V))⁻¹ := by
    rw [inv_pow]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← mul_assoc, hpow, mul_inv_cancel₀ hn]
  rw [hfrac,
    show ξ ^ (Fintype.card V) * ((isingCoeff L S : ℂ)
        * (ξ ^ S.card * (ξ ^ (Fintype.card V))⁻¹))
      = (isingCoeff L S : ℂ) * ξ ^ S.card
        * (ξ ^ (Fintype.card V) * (ξ ^ (Fintype.card V))⁻¹) from by ring,
    mul_inv_cancel₀ hn, mul_one]

/-- **The Lee–Yang circle theorem** (Lee–Yang 1952, Theorem 3; Asano 1970;
Ruelle 1971). *For any finite site set `V` and any finite list of edges with
real couplings `|a_e| ≤ 1` — the ferromagnetic lattice gas has
`a_e = e^{−2βJ_e} ∈ (0,1]` — every zero of the partition polynomial
`Q(ξ) = ∑_{S ⊆ V} (∏_{e crossing S} a_e)·ξ^{|S|}` lies on the unit circle.* -/
theorem leeYang_circle (L : List (V × V × ℝ)) (hL : ∀ p ∈ L, |p.2.2| ≤ 1)
    {ξ : ℂ} (hroot : isingPartitionFun L ξ = 0) : ‖ξ‖ = 1 := by
  have hξ0 : ξ ≠ 0 := by
    intro h
    rw [h, isingPartitionFun_zero] at hroot
    exact one_ne_zero hroot
  refine le_antisymm ?_ ?_
  · -- no zeros outside: reflect to the inside
    by_contra hgt
    rw [not_le] at hgt
    have hinv : ‖ξ⁻¹‖ < 1 := by
      rw [norm_inv]
      rw [inv_lt_one_iff₀]
      right
      exact hgt
    have hne := isingPartitionFun_ne_zero_of_norm_lt_one L hL hinv
    rw [isingPartitionFun_reflect L hξ0] at hroot
    exact hne (by
      have hpow : ξ ^ (Fintype.card V) ≠ 0 := pow_ne_zero _ hξ0
      exact (mul_eq_zero.mp hroot).resolve_left hpow)
  · -- no zeros inside
    by_contra hlt
    rw [not_le] at hlt
    exact isingPartitionFun_ne_zero_of_norm_lt_one L hL hlt hroot

end SteinGate
