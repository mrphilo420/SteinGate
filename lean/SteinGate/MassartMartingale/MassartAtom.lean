/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-MASSART-M2C: atom conditional expectation for the joint indicator filtration

**Source.** J.-Y. Le Boudec, *An Elementary Proof of the Dvoretzky–Kiefer–Wolfowitz–Massart
Inequality*, arXiv:2607.04387 (2026), §2.2–2.3; H. W. J. Reeve, *A short proof of the
Dvoretzky–Kiefer–Wolfowitz–Massart inequality*, arXiv:2403.16651 (2024). The theorem is
Massart (1990).

**What this file proves.** The thresholds `u_k = ε + k/n`, the bit vectors `I_k`, and the
joint atoms of `(I_0, …, I_k)`. Each atom is a product of intervals, and
`massartAtom_condExp_ratio` computes the conditional expectation of
`(1 + λ/(1-u_{k+1}))^{N_{k+1}}` on the atom as
`(1 + λ/(1-u_k))^{N_k}`. This is the atom-level martingale step.

**Roadmap.**
- ✔ `massartU`, `massartBit` — thresholds and indicator bits
- ✔ `massartAtomInterval`, `massartAtom` — joint atoms as product boxes
- ✔ interval measurability and above/below classification
- ✔ `massartAtom_condExp_ratio` — the atom-level conditional expectation
- ⏳ extend from atoms to the joint filtration
- ⏳ the martingale `M_k` and Doob's maximal inequality
-/
import SteinGate.MassartMartingale.MassartJointBox

namespace SteinGate
open MeasureTheory ProbabilityTheory


noncomputable def massartU (n : ℕ) (ε : ℝ) (k : ℕ) : ℝ := ε + (k : ℝ) / n

lemma massartU_mono {n : ℕ} (hn : 0 < n) (ε : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    massartU n ε j ≤ massartU n ε k := by
  unfold massartU
  have hjk' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
  have hn' : (0 : ℝ) ≤ n := by positivity
  gcongr

lemma massartU_nonneg {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    0 ≤ massartU n ε k := by
  unfold massartU
  positivity

noncomputable def massartBit (n : ℕ) (ε : ℝ) (U : Fin n → ℝ) (k : ℕ) (i : Fin n) : Bool :=
  massartU n ε k < U i

noncomputable def massartAtomInterval (n : ℕ) (ε : ℝ) (k : ℕ)
    (ι : Fin (k + 1) → Fin n → Bool) (i : Fin n) : Set ℝ :=
  {x | x ∈ Set.Icc 0 1 ∧ ∀ j : Fin (k + 1), (massartU n ε j < x) ↔ (ι j i = true)}

noncomputable def massartAtom (n : ℕ) (ε : ℝ) (k : ℕ)
    (ι : Fin (k + 1) → Fin n → Bool) : Set (Fin n → ℝ) :=
  {U | ∀ i, U i ∈ massartAtomInterval n ε k ι i}

lemma massartAtomInterval_measurable {n : ℕ} (ε : ℝ) (k : ℕ)
    (ι : Fin (k + 1) → Fin n → Bool) (i : Fin n) :
    MeasurableSet (massartAtomInterval n ε k ι i) := by
  have h : MeasurableSet (⋂ j : Fin (k + 1),
      {x : ℝ | (massartU n ε j < x) ↔ (ι j i = true)}) := by
    apply MeasurableSet.iInter
    intro j
    by_cases hj : ι j i
    · have hset : {x : ℝ | (massartU n ε j < x) ↔ (ι j i = true)} = {x | massartU n ε j < x} := by
        ext x; simp [hj]
      rw [hset]
      exact measurableSet_lt measurable_const measurable_id
    · have hset : {x : ℝ | (massartU n ε j < x) ↔ (ι j i = true)} = {x | ¬ massartU n ε j < x} := by
        ext x; simp [hj]
      rw [hset]
      rw [show {x : ℝ | ¬ massartU n ε j < x} = Set.Iic (massartU n ε j) by
        ext x; simp [Set.mem_Iic, not_lt]]
      exact measurableSet_Iic
  have h' : MeasurableSet (Set.Icc (0 : ℝ) 1 ∩ ⋂ j : Fin (k + 1),
      {x : ℝ | (massartU n ε j < x) ↔ (ι j i = true)}) :=
    MeasurableSet.inter measurableSet_Icc h
  rw [show massartAtomInterval n ε k ι i =
      Set.Icc (0 : ℝ) 1 ∩ ⋂ j : Fin (k + 1),
        {x : ℝ | (massartU n ε j < x) ↔ (ι j i = true)} by
    ext x
    simp [massartAtomInterval, Set.mem_iInter, Set.mem_inter_iff]]
  exact h'

lemma massartAtomInterval_above {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ)
    (ι : Fin (k + 1) → Fin n → Bool) (i : Fin n)
    (hι : ∀ j : Fin (k + 1), ι j i = true) :
    massartAtomInterval n ε k ι i = Set.Ioc (massartU n ε k) 1 := by
  ext x
  constructor
  · rintro ⟨hx, hbits⟩
    have hk : massartU n ε k < x := by
      have := hbits ⟨k, Nat.lt_succ_self k⟩
      simpa [hι ⟨k, Nat.lt_succ_self k⟩] using this
    exact ⟨hk, hx.2⟩
  · rintro ⟨hkx, hx1⟩
    refine ⟨⟨?_, hx1⟩, ?_⟩
    · exact le_trans (massartU_nonneg hn hε k) (le_of_lt hkx)
    · intro j
      have hjk : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
      have hle : massartU n ε j ≤ massartU n ε k := massartU_mono hn ε hjk
      have hlt : massartU n ε j < x := lt_of_le_of_lt hle hkx
      simp [hlt, hι j]

lemma massartAtomInterval_below {n : ℕ} (hn : 0 < n) (ε : ℝ) (k : ℕ)
    (ι : Fin (k + 1) → Fin n → Bool) (i : Fin n)
    (hι : ∃ j : Fin (k + 1), ι j i = false) :
    massartAtomInterval n ε k ι i ⊆ Set.Icc 0 (massartU n ε k) := by
  rintro x ⟨hx, hbits⟩
  obtain ⟨j, hj⟩ := hι
  have hxj : ¬ massartU n ε j < x := by
    have := hbits j
    simpa [hj] using this
  have hxle : x ≤ massartU n ε j := le_of_not_gt hxj
  exact ⟨hx.1, le_trans hxle (massartU_mono hn ε (Nat.le_of_lt_succ j.isLt))⟩



theorem massartAtom_condExp_ratio {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    (k : ℕ) (hv : massartU n ε (k + 1) < 1) (lam : ℝ)
    (ι : Fin (k + 1) → Fin n → Bool)
    (hJpos : ∀ i, 0 < uniformOnUnitInterval.real (massartAtomInterval n ε k ι i)) :
    (∫ U in massartAtom n ε k ι,
        ∏ i, (1 + lam / (1 - massartU n ε (k + 1))) ^
          (if massartU n ε (k + 1) < U i then 1 else 0)
      ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval)))
      / (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)).real (massartAtom n ε k ι)
      = (1 + lam / (1 - massartU n ε k)) ^
          (Finset.univ.filter (fun i => ∀ j : Fin (k + 1), ι j i = true)).card := by
  have hJabove : ∀ i : Fin n,
      massartAtomInterval n ε k ι i = Set.Ioc (massartU n ε k) 1 ∨
        massartAtomInterval n ε k ι i ⊆ Set.Icc 0 (massartU n ε k) := by
    intro i
    by_cases hι : ∀ j : Fin (k + 1), ι j i = true
    · exact Or.inl (massartAtomInterval_above hn hε k ι i hι)
    · have hι' : ∃ j : Fin (k + 1), ι j i = false := by
        push Not at hι
        obtain ⟨j, hj⟩ := hι
        exact ⟨j, by cases h : ι j i <;> simp_all⟩
      exact Or.inr (massartAtomInterval_below hn ε k ι i hι')
  have h := box_condExp_ratio_gen (u := massartU n ε k) (v := massartU n ε (k + 1))
    (lam := lam) (massartU_nonneg hn hε k)
    (massartU_mono hn ε (Nat.le_succ k)) hv
    (fun i => massartAtomInterval n ε k ι i)
    (fun i => massartAtomInterval_measurable ε k ι i)
    hJabove hJpos
  change (∫ U in {U : Fin n → ℝ | ∀ i, U i ∈ massartAtomInterval n ε k ι i},
      ∏ i, (1 + lam / (1 - massartU n ε (k + 1))) ^
        (if massartU n ε (k + 1) < U i then 1 else 0)
      ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval)))
      / (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)).real
          {U : Fin n → ℝ | ∀ i, U i ∈ massartAtomInterval n ε k ι i}
      = (1 + lam / (1 - massartU n ε k)) ^
          (Finset.univ.filter (fun i => ∀ j : Fin (k + 1), ι j i = true)).card
  rw [h]
  congr 1
  congr 1
  apply Finset.filter_congr
  intro i hi
  constructor
  · intro hJ
    by_contra hι
    have hι' : ∃ j : Fin (k + 1), ι j i = false := by
      push Not at hι
      obtain ⟨j, hj⟩ := hι
      exact ⟨j, by cases h : ι j i <;> simp_all⟩
    have hbelow := massartAtomInterval_below hn ε k ι i hι'
    have huk_lt : massartU n ε k < 1 :=
      lt_of_le_of_lt (massartU_mono hn ε (Nat.le_succ k)) hv
    have hx : (massartU n ε k + 1) / 2 ∈ Set.Ioc (massartU n ε k) 1 :=
      ⟨by linarith, by linarith⟩
    have hx' : (massartU n ε k + 1) / 2 ∈ Set.Icc 0 (massartU n ε k) :=
      hbelow (by rw [hJ]; exact hx)
    linarith [hx'.2, huk_lt]
  · intro hι
    exact massartAtomInterval_above hn hε k ι i hι



end SteinGate
