/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# SB-MASSART-M2E: the joint-filtration martingale step

**Source.** J.-Y. Le Boudec, *An Elementary Proof of the Dvoretzky–Kiefer–Wolfowitz–Massart
Inequality*, arXiv:2607.04387 (2026), §2.2–2.3; H. W. J. Reeve, *A short proof of the
Dvoretzky–Kiefer–Wolfowitz–Massart inequality*, arXiv:2403.16651 (2024). The theorem is
Massart (1990).

**What this file proves.** The atom identity of `MassartAtom.lean` is lifted from single atoms
to the joint bit filtration of `MassartProcess.lean`. The key chain is

`∫_s M_{k+1} = ∫_{s ∩ [0,1]^n} M_{k+1} = ∑_{ι ∈ B} ∫_{atom ι} M_{k+1}
           = ∑_{ι ∈ B} ∫_{atom ι} M_k = ∫_{s ∩ [0,1]^n} M_k = ∫_s M_k`

for every `𝒢_k`-measurable `s`, where `s = (bits k)⁻¹' B` and the atoms are the level-`k`
product boxes. The two atom integrals are evaluated with `integral_box_gen` and
`prob_box_gen`, so no positivity of the atom measures is assumed: empty atoms contribute
zero on both sides.

The main output is `massartM_martingale`: `M` is a `Martingale` with respect to
`massartFiltration n ε K` under the product uniform measure.

**Roadmap.**
- ✔ `massartBox`, `ae_mem_massartBox` — the product measure is supported on `[0,1]^n`
- ✔ `massartAtom_eq_preimage` — atoms are the bit-cylinder sets
- ✔ `massartAtom_prod_identity` — the product algebra behind the atom ratio
- ✔ `integral_massartM_atom_self`, `integral_massartM_atom_succ` — the two atom integrals
- ✔ `setIntegral_massartM_succ` — the set-integral identity on `𝒢_k`
- ✔ `massartM_martingale` — the forward martingale
- ⏳ `∫ M_k = (1+λ)^n`
- ⏳ Doob's maximal inequality and the final `e^{-2nε²}` bound
-/
import SteinGate.MassartMartingale.MassartProcess

namespace SteinGate
open MeasureTheory ProbabilityTheory

abbrev massartBox (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n => Set.Icc (0:ℝ) 1)

lemma measurableSet_massartBox (n : ℕ) : MeasurableSet (massartBox n) :=
  MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Icc)

lemma uniformOnUnitInterval_Icc_one : uniformOnUnitInterval (Set.Icc (0:ℝ) 1) = 1 := by
  rw [uniformOnUnitInterval, Measure.restrict_apply measurableSet_Icc, Set.inter_self,
    Real.volume_Icc]
  norm_num

lemma ae_mem_massartBox (n : ℕ) :
    ∀ᵐ U ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval)), U ∈ massartBox n := by
  rw [MeasureTheory.ae_iff]
  rw [show {U : Fin n → ℝ | ¬ U ∈ massartBox n} = (massartBox n)ᶜ from rfl,
    MeasureTheory.measure_compl
    (MeasurableSet.pi Set.countable_univ (fun i _ => measurableSet_Icc))]
  · rw [MeasureTheory.Measure.pi_pi]
    simp [uniformOnUnitInterval_Icc_one]
  · rw [MeasureTheory.Measure.pi_pi]
    simp [uniformOnUnitInterval_Icc_one]

lemma massartAtom_eq_preimage (n : ℕ) (ε : ℝ) (k : ℕ)
    (ι : Fin (k + 1) → Fin n → Bool) :
    massartAtom n ε k ι =
      (massartBits n ε k) ⁻¹' {ι} ∩ massartBox n := by
  ext U
  simp only [massartAtom, massartBox, Set.mem_ofPred_eq, Set.mem_preimage,
    Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies,
    massartAtomInterval, massartBits]
  constructor
  · intro h
    refine ⟨?_, fun i => (h i).1⟩
    funext j i
    have hji := (h i).2 j
    by_cases hp : massartU n ε j < U i
    · have hι : ι j i = true := hji.mp hp
      simp [massartBits, hp, hι]
    · have hι : ι j i = false := by
        cases hb : ι j i
        · rfl
        · exact absurd (hji.mpr (by simp [hb])) hp
      simp [massartBits, hp, hι]
  · rintro ⟨hbits, hbox⟩ i
    refine ⟨hbox i, fun j => ?_⟩
    have hji : massartBits n ε k U j i = ι j i := congrFun (congrFun hbits j) i
    by_cases hp : massartU n ε j < U i
    · have hι : ι j i = true := by simpa [massartBits, hp] using hji
      exact ⟨fun _ => hι, fun _ => hp⟩
    · have hι : ι j i = false := by simpa [massartBits, hp] using hji
      exact ⟨fun h => absurd h hp, fun h => absurd h (by simp [hι])⟩



noncomputable def massartC (n : ℕ) (ε lam : ℝ) (k : ℕ) : ℝ :=
  1 + lam / (1 - massartU n ε k)

lemma massartM_eq_massartC (n : ℕ) (ε lam : ℝ) (K k : ℕ) (U : Fin n → ℝ) :
    massartM n ε lam K k U =
      ∏ i, (max (massartC n ε lam (min k K)) 0) ^
        (if massartU n ε (min k K) < U i then 1 else 0) := rfl

lemma massartAtomInterval_above_or_below {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ)
    (ι : Fin (k + 1) → Fin n → Bool) (i : Fin n) :
    massartAtomInterval n ε k ι i = Set.Ioc (massartU n ε k) 1 ∨
      massartAtomInterval n ε k ι i ⊆ Set.Icc 0 (massartU n ε k) := by
  by_cases h : ∀ j : Fin (k + 1), ι j i = true
  · exact Or.inl (massartAtomInterval_above hn hε k ι i h)
  · have h' : ∃ j : Fin (k + 1), ι j i = false := by
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact ⟨j, by cases hh : ι j i <;> simp_all⟩
    exact Or.inr (massartAtomInterval_below hn ε k ι i h')

lemma massartAtomInterval_eq_Ioc_iff {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ}
    (hK : massartU n ε k < 1) (ι : Fin (k + 1) → Fin n → Bool) (i : Fin n) :
    massartAtomInterval n ε k ι i = Set.Ioc (massartU n ε k) 1 ↔
      ∀ j : Fin (k + 1), ι j i = true := by
  constructor
  · intro hJ
    by_contra h
    have h' : ∃ j : Fin (k + 1), ι j i = false := by
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact ⟨j, by cases hh : ι j i <;> simp_all⟩
    have hbelow := massartAtomInterval_below hn ε k ι i h'
    have hx : (massartU n ε k + 1) / 2 ∈ Set.Ioc (massartU n ε k) 1 :=
      ⟨by linarith, by linarith⟩
    have hx' : (massartU n ε k + 1) / 2 ∈ Set.Icc 0 (massartU n ε k) :=
      hbelow (by rw [hJ]; exact hx)
    linarith [hx'.2]
  · exact massartAtomInterval_above hn hε k ι i



lemma massartAtom_prod_identity {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) {lam : ℝ}
    {k : ℕ} (huk : massartU n ε k < 1) (hv : massartU n ε (k+1) < 1)
    (ι : Fin (k + 1) → Fin n → Bool) :
    ∏ i, (if massartAtomInterval n ε k ι i = Set.Ioc (massartU n ε k) 1
        then ((massartU n ε (k+1) - massartU n ε k)
          + massartC n ε lam (k+1) * (1 - massartU n ε (k+1)))
        else uniformOnUnitInterval.real (massartAtomInterval n ε k ι i))
      = (∏ i, uniformOnUnitInterval.real (massartAtomInterval n ε k ι i))
        * (massartC n ε lam k) ^
          (Finset.univ.filter (fun i => ∀ j : Fin (k + 1), ι j i = true)).card := by
  classical
  have hfilter : (Finset.univ.filter
      (fun i : Fin n => massartAtomInterval n ε k ι i = Set.Ioc (massartU n ε k) 1))
      = Finset.univ.filter (fun i => ∀ j : Fin (k + 1), ι j i = true) := by
    apply Finset.filter_congr
    intro i _
    exact massartAtomInterval_eq_Ioc_iff hn hε huk ι i
  rw [← hfilter]
  have hstep : ∀ i : Fin n,
      (if massartAtomInterval n ε k ι i = Set.Ioc (massartU n ε k) 1
        then ((massartU n ε (k+1) - massartU n ε k)
          + massartC n ε lam (k+1) * (1 - massartU n ε (k+1)))
        else uniformOnUnitInterval.real (massartAtomInterval n ε k ι i))
      = (if massartAtomInterval n ε k ι i = Set.Ioc (massartU n ε k) 1
          then (1 - massartU n ε k)
          else uniformOnUnitInterval.real (massartAtomInterval n ε k ι i))
        * (if massartAtomInterval n ε k ι i = Set.Ioc (massartU n ε k) 1
            then massartC n ε lam k else 1) := by
    intro i
    by_cases h : massartAtomInterval n ε k ι i = Set.Ioc (massartU n ε k) 1
    · rw [if_pos h, if_pos h, if_pos h]
      unfold massartC
      have h1 : (1 : ℝ) - massartU n ε k ≠ 0 := by linarith
      have h2 : (1 : ℝ) - massartU n ε (k+1) ≠ 0 := by linarith
      field_simp
      ring
    · rw [if_neg h, if_neg h, if_neg h, mul_one]
  simp_rw [hstep]
  rw [Finset.prod_mul_distrib]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    by_cases h : massartAtomInterval n ε k ι i = Set.Ioc (massartU n ε k) 1
    · rw [if_pos h, h,
        uniformOnUnitInterval_real_Ioc _ _ (massartU_nonneg hn hε k) (le_of_lt huk) le_rfl]
    · rw [if_neg h]
  · have h2 : ∀ i : Fin n,
        (if massartAtomInterval n ε k ι i = Set.Ioc (massartU n ε k) 1
          then massartC n ε lam k else 1)
        = (if (massartAtomInterval n ε k ι i = Set.Ioc (massartU n ε k) 1) then
            (fun _ => massartC n ε lam k) i else (fun _ => (1:ℝ)) i) := fun i => rfl
    simp_rw [h2]
    rw [Finset.prod_ite]
    simp [Finset.prod_const]



lemma measurableSet_massartAtom (n : ℕ) (ε : ℝ) (k : ℕ)
    (ι : Fin (k + 1) → Fin n → Bool) : MeasurableSet (massartAtom n ε k ι) := by
  rw [massartAtom_eq_preimage]
  exact (comap_massartBits_le n ε k _
    (MeasurableSpace.measurableSet_comap.2 ⟨_, trivial, rfl⟩)).inter (measurableSet_massartBox n)

lemma massartM_eq_on_atom {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) {lam : ℝ}
    (hlam : 0 < lam) {K k : ℕ} (hk : k ≤ K) (hK1 : massartU n ε K < 1)
    (ι : Fin (k + 1) → Fin n → Bool) {U : Fin n → ℝ} (hU : U ∈ massartAtom n ε k ι) :
    massartM n ε lam K k U =
      (massartC n ε lam k) ^
        (Finset.univ.filter (fun i => ∀ j : Fin (k + 1), ι j i = true)).card := by
  classical
  have huk : massartU n ε k < 1 := lt_of_le_of_lt (massartU_mono hn ε hk) hK1
  have hc : 0 < massartC n ε lam k := by
    unfold massartC
    have h1 : (0:ℝ) < 1 - massartU n ε k := by linarith
    have h2 : 0 < lam / (1 - massartU n ε k) := div_pos hlam h1
    linarith
  unfold massartM at ⊢
  rw [min_eq_left hk]
  rw [show max (1 + lam / (1 - massartU n ε k)) 0
      = massartC n ε lam k from max_eq_left (le_of_lt hc)]
  have hbit : ∀ i : Fin n, (if massartU n ε k < U i then (1:ℕ) else 0)
      = (if (∀ j : Fin (k + 1), ι j i = true) then 1 else 0) := by
    intro i
    have hiff : massartU n ε k < U i ↔ ∀ j : Fin (k + 1), ι j i = true := by
      constructor
      · intro h j
        have := (hU i).2 j
        exact this.mp (lt_of_le_of_lt
          (massartU_mono hn ε (Nat.le_of_lt_succ j.isLt)) h)
      · intro h
        exact ((hU i).2 ⟨k, Nat.lt_succ_self k⟩).mpr (h ⟨k, Nat.lt_succ_self k⟩)
    by_cases hh : massartU n ε k < U i
    · rw [if_pos hh, if_pos (hiff.mp hh)]
    · rw [if_neg hh, if_neg (fun h' => hh (hiff.mpr h'))]
  simp_rw [hbit]
  rw [show (∏ i : Fin n, massartC n ε lam k ^
        (if (∀ j : Fin (k + 1), ι j i = true) then (1:ℕ) else 0))
      = massartC n ε lam k ^
        (∑ i : Fin n, if (∀ j : Fin (k + 1), ι j i = true) then (1:ℕ) else 0) from
    Finset.prod_pow_eq_pow_sum _ _ _]
  rw [Finset.sum_boole]
  simp

lemma integral_massartM_atom_self {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) {lam : ℝ}
    (hlam : 0 < lam) {K k : ℕ} (hk : k ≤ K) (hK1 : massartU n ε K < 1)
    (ι : Fin (k + 1) → Fin n → Bool) :
    ∫ U in massartAtom n ε k ι, massartM n ε lam K k U
        ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval))
      = (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)).real (massartAtom n ε k ι)
        * (massartC n ε lam k) ^
          (Finset.univ.filter (fun i => ∀ j : Fin (k + 1), ι j i = true)).card := by
  rw [MeasureTheory.setIntegral_congr_fun (measurableSet_massartAtom n ε k ι)
    (fun U hU => massartM_eq_on_atom hn hε hlam hk hK1 ι hU)]
  rw [MeasureTheory.setIntegral_const, smul_eq_mul]

lemma integral_massartM_atom_succ {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) {lam : ℝ}
    (hlam : 0 < lam) {K k : ℕ} (hk : k + 1 ≤ K) (hK1 : massartU n ε K < 1)
    (ι : Fin (k + 1) → Fin n → Bool) :
    ∫ U in massartAtom n ε k ι, massartM n ε lam K (k + 1) U
        ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval))
      = (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)).real (massartAtom n ε k ι)
        * (massartC n ε lam k) ^
          (Finset.univ.filter (fun i => ∀ j : Fin (k + 1), ι j i = true)).card := by
  have huk : massartU n ε k < 1 :=
    lt_of_le_of_lt (massartU_mono hn ε (le_trans (Nat.le_succ k) hk)) hK1
  have hv : massartU n ε (k+1) < 1 := lt_of_le_of_lt (massartU_mono hn ε hk) hK1
  have hc : 0 < massartC n ε lam (k+1) := by
    unfold massartC
    have h1 : (0:ℝ) < 1 - massartU n ε (k+1) := by linarith
    have h2 : 0 < lam / (1 - massartU n ε (k+1)) := div_pos hlam h1
    linarith
  unfold massartM at ⊢
  rw [min_eq_left hk]
  rw [show max (1 + lam / (1 - massartU n ε (k+1))) 0
      = massartC n ε lam (k+1) from max_eq_left (le_of_lt hc)]
  rw [show massartAtom n ε k ι =
      {U : Fin n → ℝ | ∀ i, U i ∈ massartAtomInterval n ε k ι i} from rfl]
  rw [integral_box_gen (u := massartU n ε k) (v := massartU n ε (k+1))
    (c := massartC n ε lam (k+1)) (massartU_nonneg hn hε k)
    (massartU_mono hn ε (Nat.le_succ k)) hv
    (fun i => massartAtomInterval n ε k ι i)
    (fun i => massartAtomInterval_measurable ε k ι i)
    (fun i => massartAtomInterval_above_or_below hn hε k ι i)]
  rw [prob_box_gen (fun i => massartAtomInterval n ε k ι i)]
  exact massartAtom_prod_identity hn hε huk hv ι



lemma massartAtom_disjoint {n : ℕ} (ε : ℝ) (k : ℕ)
    {ι ι' : Fin (k + 1) → Fin n → Bool} (hne : ι ≠ ι') :
    Disjoint (massartAtom n ε k ι) (massartAtom n ε k ι') := by
  refine Set.disjoint_left.mpr fun U h1 h2 => ?_
  rw [massartAtom_eq_preimage] at h1 h2
  exact hne (by rw [← h1.1, ← h2.1])

theorem setIntegral_massartM_succ {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε) {lam : ℝ}
    (hlam : 0 < lam) {K k : ℕ} (hk : k + 1 ≤ K) (hK1 : massartU n ε K < 1)
    (s : Set (Fin n → ℝ)) (hs : MeasurableSet[MeasurableSpace.comap (massartBits n ε k) ⊤] s) :
    ∫ U in s, massartM n ε lam K (k + 1) U
        ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval))
      = ∫ U in s, massartM n ε lam K k U
        ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval)) := by
  classical
  obtain ⟨t, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  set B : Finset (Fin (k + 1) → Fin n → Bool) :=
    Finset.univ.filter (fun ι => ι ∈ t) with hB
  have hcomap : MeasurableSet ((massartBits n ε k) ⁻¹' t) := comap_massartBits_le n ε k _ hs
  have hU : MeasurableSet (⋃ ι ∈ B, massartAtom n ε k ι) :=
    Finset.measurableSet_biUnion _ (fun ι _ => measurableSet_massartAtom n ε k ι)
  have hae : ∀ᵐ U ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval)),
      (U ∈ (massartBits n ε k) ⁻¹' t ↔ U ∈ ⋃ ι ∈ B, massartAtom n ε k ι) := by
    filter_upwards [ae_mem_massartBox n] with U hbox
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro h
      refine ⟨massartBits n ε k U, ?_, ?_⟩
      · rw [hB]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      · rw [massartAtom_eq_preimage]
        exact ⟨rfl, hbox⟩
    · rintro ⟨ι, hιB, hιatom⟩
      have hιt : ι ∈ t := by
        rw [hB] at hιB
        exact (Finset.mem_filter.mp hιB).2
      rw [massartAtom_eq_preimage] at hιatom
      rw [hιatom.1]
      exact hιt
  have hcongr : ∀ f : (Fin n → ℝ) → ℝ,
      ∫ U in (massartBits n ε k) ⁻¹' t, f U ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval))
        = ∫ U in ⋃ ι ∈ B, massartAtom n ε k ι, f U
            ∂(Measure.pi (fun _ : Fin n => uniformOnUnitInterval)) := by
    intro f
    rw [← integral_indicator hcomap, ← integral_indicator hU]
    apply integral_congr_ae
    filter_upwards [hae] with U hU'
    by_cases h : U ∈ (massartBits n ε k) ⁻¹' t
    · have h2 : U ∈ ⋃ ι ∈ B, massartAtom n ε k ι := hU'.mp h
      simp [Set.indicator, h, h2]
    · have h2 : U ∉ ⋃ ι ∈ B, massartAtom n ε k ι := fun hh => h (hU'.mpr hh)
      simp [Set.indicator, h, h2]
  rw [hcongr (massartM n ε lam K (k + 1)), hcongr (massartM n ε lam K k)]
  rw [integral_biUnion_finset B (fun ι _ => measurableSet_massartAtom n ε k ι)
    (fun ι _ ι' _ hne => massartAtom_disjoint ε k hne)
    (fun ι _ => (massartM_integrable n ε lam K (k + 1)).integrableOn)]
  rw [integral_biUnion_finset B (fun ι _ => measurableSet_massartAtom n ε k ι)
    (fun ι _ ι' _ hne => massartAtom_disjoint ε k hne)
    (fun ι _ => (massartM_integrable n ε lam K k).integrableOn)]
  exact Finset.sum_congr rfl fun ι _ =>
    (integral_massartM_atom_succ hn hε hlam hk hK1 ι).trans
      (integral_massartM_atom_self hn hε hlam (le_trans (Nat.le_succ k) hk) hK1 ι).symm



theorem massartM_martingale {n : ℕ} (hn : 0 < n) {ε lam : ℝ} (hε : 0 ≤ ε) (hlam : 0 < lam)
    {K : ℕ} (hK1 : massartU n ε K < 1) :
    Martingale (massartM n ε lam K) (massartFiltration n ε K)
      (Measure.pi (fun _ : Fin n => uniformOnUnitInterval)) := by
  refine martingale_of_setIntegral_eq_succ (𝒢 := massartFiltration n ε K) ?_ ?_ ?_
  · intro k
    exact massartM_stronglyMeasurable n ε lam K k
  · intro k
    exact massartM_integrable n ε lam K k
  · intro k s hs
    by_cases hk : k + 1 ≤ K
    · have h1 : min k K = k := min_eq_left (by omega)
      have h2 : min (k + 1) K = k + 1 := min_eq_left hk
      have hseq : (↑(massartFiltration n ε K) : ℕ → MeasurableSpace (Fin n → ℝ)) k
          = MeasurableSpace.comap (massartBits n ε k) ⊤ := by
        rw [show (↑(massartFiltration n ε K) : ℕ → MeasurableSpace (Fin n → ℝ)) k
            = MeasurableSpace.comap (massartBits n ε (min k K)) ⊤ from rfl, h1]
      have hs' : MeasurableSet[MeasurableSpace.comap (massartBits n ε k) ⊤] s := by
        rwa [hseq] at hs
      simpa only [massartM, h1, h2] using
        (setIntegral_massartM_succ hn hε hlam hk hK1 s hs').symm
    · have h1 : min k K = K := by omega
      have h2 : min (k + 1) K = K := by omega
      simp only [massartM, h1, h2]

end SteinGate
