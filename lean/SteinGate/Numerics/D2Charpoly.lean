/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.
Authors: Marco Mandap

# D2-CHARPLOY: the characteristic polynomial of the `d = 2` head compression

Ledger item 12.21c, Gap A, step 2 (see `docs/unported/GAP_A_ROUTE_2026-11-03.md`).
This module continues `SteinGate.Numerics.D2EigenvalueBridge` and computes the
characteristic polynomial of the extracted rational block `d2_headCovData`.

## What is proved

1. **Rank-12 splitting** (`d2_rankA_mul_rankB`).  The LDLᵀ certificate
   `d2_cert_0_cong` writes `d2_headCovData = Bᵀ · diag(D) · B` with exactly twelve
   nonzero pivots.  Restricting `diag(D)` to its support gives
   `d2_headCovData = d2_rankA * d2_rankB` with `d2_rankA : 32×12` and
   `d2_rankB : 12×32`, hence the 12×12 compression `d2_M12 = d2_rankB * d2_rankA`
   carries the whole nonzero spectrum.  The proof is symbolic: the pivot
   diagonal is the one-hot compression `E · diag(D_I) · Eᵀ`, and the sums
   collapse because `E` is one-hot.
2. **Two irreducible sextics** (`d2_charpoly_M1`, `d2_charpoly_M2`).  The 12×12
   compression is explicitly similar (rational `d2_P`, inverse `d2_Pinv`) to
   `diag(d2_M1, d2_M2)`, and each 6×6 block has an explicit monic sextic
   characteristic polynomial, certified by a seven-point `det` evaluation
   (`d2_charpoly6Check`).  No polynomial arithmetic is evaluated natively; only
   rational determinants of 6×6 matrices are.
3. **`d2_M12_charpoly_eq : d2_M12.charpoly = d2_Q1 * d2_Q2`.**  Both sextics are
   irreducible over ℚ (checked externally), so the twelve nonzero eigenvalues
   split into two Galois orbits of size six — one per sextic.

## Roadmap

- ✔ `d2_rankIdx` / `d2_rankE` / `d2_rankA` / `d2_rankB` / `d2_M12` — the rank-12 splitting.
- ✔ `d2_diag_eq` — one-hot compression of the pivot diagonal.
- ✔ `d2_rankA_mul_rankB` — `A · B = d2_headCovData`.
- ✔ `d2_charpoly6Check_sound` — a seven-point determinant test for a monic sextic.
- ✔ `d2_charpoly_M1`, `d2_charpoly_M2` — the two 6×6 blocks.
- ✔ `d2_M12_charpoly_eq` — the 12×12 compression's characteristic polynomial.
- ⏳ `d2_headCovData.charpoly = X^20 * (d2_Q1 * d2_Q2)` — the 32×32 lift, owned by
  the follow-up module `D2CharpolyLift` (not yet ported).  `Matrix.charpoly_mul_comm_of_le`
  is unusable at `Fin 32`/`Fin 12` in this toolchain; the replacement route pads
  the rectangular factorisation to square matrices.
- ⏳ per-bracket eigenvalue enclosures — owned by the Rouché/Taylor follow-up.

## Notes on axiom hygiene and cost

`Matrix.det` on `Fin 6` enumerates `Finset.univ : Finset (Equiv.Perm (Fin 6))`,
and Mathlib derives `Fintype (Equiv.Perm α)` by filtering the `6^6 = 46656`
functions `Fin 6 → Fin 6`.  `detM`/`det6` replace it by the Laplace expansion
along row `0` (`n! = 720` leaves at `n = 6`).

A second, larger cost was *recomputation*: `matEqB A B` indexes `A i j` for every
`(i,j)`, and a matrix *expression* has no sharing across indices, so comparing
`d2_M12 * d2_P` re-evaluated the whole `32×12` factorisation 144 times.  The
factors `d2_rankAli`, `d2_rankBli` are now given in closed form (one basis lookup
per entry) and `d2_M12`/`d2_blockDli` are stored as literal data, which brings the
whole module's native interpretation from `655 s` to `1.1 s`.

All 12×12 matrix checks (`d2_M12li_eq`, `d2_blockDiag_eq_li`, `d2_P_sim`,
`d2_P_left_inv`, `d2_P_right_inv`) and seven-point 6×6 Laplace determinant
checks (`d2_charpoly_M1`, `d2_charpoly_M2`) are kernel-verified over cleared
integer representations via `decide` (no `native_decide` / `Lean.ofReduceBool`).
-/
import SteinGate.Numerics.D2EigenvalueBridge

open Matrix Polynomial
open SteinGate

set_option maxRecDepth 100000

namespace SteinGate

def d2_rankIdx : Fin 12 → Fin 32 := ![5, 6, 7, 9, 10, 11, 13, 14, 15, 20, 24, 28]

def d2_rankDiag : Fin 12 → ℚ := fun k => d2_cert_0_diag (d2_rankIdx k)

def d2_rankE : Matrix (Fin 32) (Fin 12) ℚ := fun i k => if i = d2_rankIdx k then 1 else 0

def d2_rankSet : Finset (Fin 32) := {5, 6, 7, 9, 10, 11, 13, 14, 15, 20, 24, 28}

def d2_rankA : Matrix (Fin 32) (Fin 12) ℚ :=
  d2_cert_0_basisᵀ * d2_rankE * Matrix.diagonal d2_rankDiag

def d2_rankB : Matrix (Fin 12) (Fin 32) ℚ :=
  d2_rankEᵀ * d2_cert_0_basis

/-- Precomputed literal of `d2_rankA` (32×12).  `matEqB`-checks over a matrix
*expression* re-evaluate the expression once per entry; with `d2_rankA` itself a
product this costs `32·12·32·12` rational operations.  Precomputing the literal
turns the bridging check into a single pass and keeps the similarity checks
cheap. -/
def d2_rankAli : Matrix (Fin 32) (Fin 12) ℚ :=
  fun i j => d2_cert_0_basis (d2_rankIdx j) i * d2_rankDiag j

/-- Precomputed literal of `d2_rankB` (12×32). -/
def d2_rankBli : Matrix (Fin 12) (Fin 32) ℚ :=
  fun k j => d2_cert_0_basis (d2_rankIdx k) j

/-- Precomputed integer-cleared rows (denominator `94443148800`) of the 12×12 compression. -/
def d2_M12li_rows : List (List ℤ) := [
  [43483199760, 22771292544, 5509183680, 27182675520, 12920347440, 1502504640, 13458148704, 6296209920, 787026240, -2248646400, -4984499520, -4407346944],
  [22872950100, 37046449440, 19454806800, 12097285200, 20694573900, 9084020400, 3668104440, 7448641200, 1633782150, 11142846000, 4145941800, 337296960],
  [5562156600, 19554575040, 37297260000, -1152597600, 6924317400, 18451087200, -5584859280, -2572970400, 2554051500, 25621596000, 13999986000, 5448643200],
  [27607404825, 12231699480, -1159458300, 30724293600, 16560343800, 4292870400, 15051876840, 7870262400, 1967565600, -5129724600, -4017113100, -4328644320],
  [13213991700, 21070838880, 7014243600, 16676150400, 25578352800, 12878611200, 6117340320, 10016697600, 3756261600, 2683044000, 5276653200, 429287040],
  [1549457910, 9326260944, 18846467640, 4358914560, 12985932960, 23610787200, -2361078720, 918197280, 5755129380, 11299448160, 15543768240, 5666588928],
  [14018904900, 3803960160, -5762156400, 15437822400, 6230624400, -2384928000, 18363945600, 11222411200, 4754950200, -8994585600, -7870262400, -4197473280],
  [6640533900, 7821073260, -2687835150, 8172964800, 10329719400, 939065400, 11362691340, 15576561000, 8669585925, -6324318000, -4427022600, 590269680],
  [843242400, 1742700960, 2710422000, 2075673600, 3935131200, 5979355200, 4890805920, 8807198400, 13281067800, -3372969600, -562161600, 6071345280],
  [-2459457000, 12133321200, 27756729000, -5524318800, 2869366500, 11984263200, -9444314880, -6558552000, -3443239800, 43286443200, 26890063200, 12592419840],
  [-5607561960, 4643454816, 15599984400, -4449725280, 5804318520, 16956838080, -8499883392, -4722157440, -590269680, 27658350720, 32268075840, 15110903808],
  [-5164859700, 393513120, 6324318000, -4994589600, 491891400, 6439305600, -4722157440, 655855200, 6640533900, 13491878400, 15740524800, 18888629760]
]

/-- Precomputed literal of the 12×12 compression. -/
def d2_M12li : Matrix (Fin 12) (Fin 12) ℚ := matOfRowsZ 94443148800 d2_M12li_rows

/-- The 12×12 compression, stored as literal data. -/
def d2_M12 : Matrix (Fin 12) (Fin 12) ℚ := d2_M12li

theorem d2_rankIdx_injective : Function.Injective d2_rankIdx := by
  intro a b h
  revert a b
  decide

theorem d2_rankSet_eq : d2_rankSet = Finset.univ.image d2_rankIdx := by
  decide

theorem d2_rankIdx_mem (k : Fin 12) : d2_cert_0_diag (d2_rankIdx k) ≠ 0 := by
  fin_cases k <;> norm_num [d2_rankIdx, d2_cert_0_diag, d2_cert_0_diag_arr]

theorem d2_rankSet_spec (i : Fin 32) : i ∈ d2_rankSet ↔ d2_cert_0_diag i ≠ 0 := by
  fin_cases i <;> simp [d2_rankSet, d2_cert_0_diag, d2_cert_0_diag_arr]

theorem d2_rankIdx_spec (i : Fin 32) :
    (∃ k : Fin 12, d2_rankIdx k = i) ↔ d2_cert_0_diag i ≠ 0 := by
  rw [← d2_rankSet_spec i, d2_rankSet_eq]
  simp [Finset.mem_image]

/-- `diag(D) = E · diag(D_I) · Eᵀ`: the pivot diagonal is the one-hot compression. -/
theorem d2_diag_eq : Matrix.diagonal d2_cert_0_diag
    = d2_rankE * Matrix.diagonal d2_rankDiag * d2_rankEᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, d2_rankE,
    d2_rankDiag]
  have hinner : ∀ k : Fin 12,
      (∑ l : Fin 12, (if i = d2_rankIdx l then (1 : ℚ) else 0)
          * (if l = k then d2_cert_0_diag (d2_rankIdx l) else 0))
        = (if i = d2_rankIdx k then (1 : ℚ) else 0) * d2_cert_0_diag (d2_rankIdx k) := by
    intro k
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      rw [ite_eq_right hl, mul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [Finset.sum_congr rfl (fun k _ => by rw [hinner k])]
  by_cases hi : ∃ k : Fin 12, d2_rankIdx k = i
  · obtain ⟨k0, hk0⟩ := hi
    have huniq : ∀ k : Fin 12, d2_rankIdx k = i → k = k0 := fun k hk =>
      d2_rankIdx_injective (hk.trans hk0.symm)
    rw [Finset.sum_eq_single k0]
    · rw [hk0]
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_right hij, ite_eq_right (fun h : j = i => hij h.symm)]; ring
    · intro k _ hk
      rw [ite_eq_right (fun h : i = d2_rankIdx k => hk (huniq k h.symm))]
      ring
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · have hDi : d2_cert_0_diag i = 0 := by
      by_contra hne
      exact hi ((d2_rankIdx_spec i).mpr hne)
    rw [show (∑ k : Fin 12, (if i = d2_rankIdx k then (1 : ℚ) else 0)
        * d2_cert_0_diag (d2_rankIdx k) * (if j = d2_rankIdx k then (1 : ℚ) else 0)) = 0 from
      Finset.sum_eq_zero (fun k _ => by
        rw [ite_eq_right (fun h : i = d2_rankIdx k => hi ⟨k, h.symm⟩)]; ring)]
    rw [hDi]
    split <;> rfl

/-- The rank-12 splitting: `A · B = d2_headCovData`. -/
theorem d2_rankA_mul_rankB : d2_rankA * d2_rankB = d2_headCovData := by
  rw [d2_cert_0_cong, d2_diag_eq]
  unfold d2_rankA d2_rankB
  simp only [Matrix.mul_assoc]

/-! ### §1a Bridging the symbolic factors to their literals -/

/-- `A = Bᵀ · E · diag(D_I)` in closed form: the double sum collapses because
`E` is one-hot. -/
theorem d2_rankA_eq_li : d2_rankA = d2_rankAli := by
  ext i j
  simp only [d2_rankA, d2_rankAli, d2_rankDiag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, d2_rankE]
  have hinner : ∀ k : Fin 12,
      (∑ m : Fin 32, d2_cert_0_basis m i * (if m = d2_rankIdx k then (1 : ℚ) else 0))
        = d2_cert_0_basis (d2_rankIdx k) i := by
    intro k
    rw [Finset.sum_eq_single (d2_rankIdx k)]
    · simp
    · intro m _ hm
      rw [ite_eq_right (fun h : m = d2_rankIdx k => hm h), mul_zero]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [Finset.sum_congr rfl (fun k _ => by rw [hinner k])]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    rw [ite_eq_right hk, mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- `B = Eᵀ · B₀` in closed form. -/
theorem d2_rankB_eq_li : d2_rankB = d2_rankBli := by
  ext k j
  simp only [d2_rankB, d2_rankBli, d2_rankE, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_eq_single (d2_rankIdx k)]
  · simp
  · intro m _ hm
    rw [ite_eq_right (fun h : m = d2_rankIdx k => hm h), zero_mul]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private def d2_rankBli_rows : List (List ℤ) :=
  (List.finRange 12).map (fun k => d2_cert_0_basis_rows.getD (d2_rankIdx k).val [])

private def d2_rankAliT_rows : List (List ℤ) :=
  (List.finRange 12).map (fun j =>
    (d2_cert_0_basis_rows.getD (d2_rankIdx j).val []).map
      (· * d2_cert_0_diag_intList.getD (d2_rankIdx j).val 0))

private def d2_rankAli_rows : List (List ℤ) :=
  (List.finRange 32).map (fun i =>
    (List.finRange 12).map (fun j => (d2_rankAliT_rows.getD j.val []).getD i.val 0))

/-- The stored literal agrees with `B · A`, kernel-verified in `ℤ`. -/
theorem d2_M12li_eq : d2_M12li = d2_rankBli * d2_rankAli := by
  have hLenB32 : listAllLen 32 32 d2_cert_0_basis_rows = true := by decide
  have hLenB : listAllLen 12 32 d2_rankBli_rows = true := by decide
  have hLenAT : listAllLen 12 32 d2_rankAliT_rows = true := by decide
  have hLenM12 : listAllLen 12 12 d2_M12li_rows = true := by decide
  have hAT : checkTransposeZ 12 32 d2_rankAli_rows d2_rankAliT_rows = true := by decide
  have hB_eq : d2_rankBli = matOfRowsZ 360360 d2_rankBli_rows := by
    ext k j
    simp only [d2_rankBli, d2_cert_0_basis, matOfRowsZ, Matrix.of_apply, d2_rankBli_rows]
    rw [list_map_getD (fun k => d2_cert_0_basis_rows.getD (d2_rankIdx k).val [])
      (List.finRange 12) k.val k [] (by simp), finRange_getD k k]
  have hA_eq : d2_rankAli = matOfRowsZ (360360 * 11531520) d2_rankAli_rows := by
    ext i j
    simp only [d2_rankAli, d2_cert_0_basis, matOfRowsZ, Matrix.of_apply, d2_rankDiag,
      d2_rankAli_rows, d2_rankAliT_rows]
    have hbi : i.val < (d2_cert_0_basis_rows.getD (d2_rankIdx j).val []).length := by
      rw [listAllLen_getD hLenB32 (d2_rankIdx j)]; exact i.isLt
    rw [list_map_getD _ (List.finRange 32) i.val i [] (by simp), finRange_getD i i,
      list_map_getD _ (List.finRange 12) j.val j 0 (by simp), finRange_getD j j,
      list_map_getD _ (List.finRange 12) j.val j [] (by simp), finRange_getD j j,
      list_map_getD _ (d2_cert_0_basis_rows.getD (d2_rankIdx j).val []) i.val 0 0 hbi,
      d2_cert_0_diag_eq_int (d2_rankIdx j)]
    push_cast
    ring
  rw [d2_M12li, hB_eq, hA_eq]
  exact (matOfRowsZ_mul_eq_scaled (n := 12) (k := 32) (m := 12)
    (DA := 360360) (DB := 360360 * 11531520) (DC := 94443148800)
    (by norm_num) (by norm_num) (by norm_num)
    (sL := 1) (sR := 15855840) (by decide) (by decide) (by norm_num)
    d2_rankBli_rows d2_rankAli_rows d2_rankAliT_rows d2_M12li_rows
    hLenB hLenAT hLenM12 hAT (by decide)).symm

/-- `d2_M12` is the compression `B · A`. -/
theorem d2_M12_eq_rank : d2_M12 = d2_rankB * d2_rankA := by
  rw [d2_rankB_eq_li, d2_rankA_eq_li]
  exact d2_M12li_eq

/-! ## §2 Reduction to the 12x12 compression -/

/-! ### §2a A computable Laplace determinant

`Matrix.det` on `Fin 6` sums over `Finset.univ : Finset (Equiv.Perm (Fin 6))`, and
Mathlib derives `Fintype (Equiv.Perm α)` by filtering the `6^6 = 46656` functions
`Fin 6 → Fin 6`.  `detM` instead performs the Laplace expansion along row `0`,
recursing on the `(n)×(n)` minor, which touches exactly `n!` leaves (720 at
`n = 6`) and never enumerates permutations. -/

/-- Explicit Laplace expansion of the determinant, by recursion on the size.
`detM (n+1) M` sums the `n+1` entries of row `0`, each multiplied by the
determinant of the minor obtained by deleting row `0` and column `j`. -/
def detM : (n : ℕ) → Matrix (Fin n) (Fin n) ℚ → ℚ
  | 0, _ => 1
  | n + 1, M =>
      ∑ j : Fin (n + 1), (-1 : ℚ) ^ (j : ℕ) * M 0 j *
        detM n (M.submatrix Fin.succ j.succAbove)

/-- `detM` agrees with `Matrix.det`. -/
theorem detM_eq_det : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ), detM n M = M.det
  | 0, _ => by rw [detM, Matrix.det_fin_zero]
  | n + 1, M => by
      rw [detM, Matrix.det_succ_row_zero]
      exact Finset.sum_congr rfl fun j _ => by rw [detM_eq_det n]

/-- The six-term Laplace determinant. -/
def det6 (M : Matrix (Fin 6) (Fin 6) ℚ) : ℚ := detM 6 M

theorem det6_eq_det (M : Matrix (Fin 6) (Fin 6) ℚ) : det6 M = M.det := detM_eq_det 6 M

/-- Computable charpoly of a 6x6 rational matrix, checked at seven rational points. -/
def d2_charpoly6Check (M : Matrix (Fin 6) (Fin 6) ℚ) (vals : Fin 7 → ℚ) : Bool :=
  (List.finRange 7).all fun k =>
    (det6 (Matrix.scalar (Fin 6) (((k : ℕ) : ℚ)) - M) == vals k)

theorem d2_charpoly6Check_sound {M : Matrix (Fin 6) (Fin 6) ℚ} {q : Polynomial ℚ}
    {vals : Fin 7 → ℚ} (hq : q.natDegree ≤ 6) (hvals : ∀ k : Fin 7, q.eval ((k : ℕ) : ℚ) = vals k)
    (h : d2_charpoly6Check M vals = true) : M.charpoly = q := by
  have hpt : ∀ k : Fin 7, M.charpoly.eval ((k : ℕ) : ℚ) = q.eval ((k : ℕ) : ℚ) := by
    intro k
    have hk : (det6 (Matrix.scalar (Fin 6) ((k : ℕ) : ℚ) - M) == vals k) = true := by
      have := List.all_eq_true.mp h k (by simp)
      simpa using this
    rw [Matrix.eval_charpoly, ← det6_eq_det, hvals k]
    exact beq_iff_eq.mp hk
  symm
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun k : Fin 7 => ((k : ℕ) : ℚ))
    ?_ ?_ ?_
  · intro a b hab
    exact Fin.ext (Nat.cast_injective hab)
  · intro k; exact (hpt k).symm
  · rw [Fintype.card_fin]
    have h1 : M.charpoly.natDegree = 6 := Matrix.charpoly_natDegree_eq_dim M
    omega

noncomputable def d2_Q1 : Polynomial ℚ :=
  C ((1:ℚ)/2097152) + C ((-5:ℚ)/65536) * X + C ((61:ℚ)/16384) * X ^ 2 + C ((-35:ℚ)/512) * X ^ 3
    + C ((33:ℚ)/64) * X ^ 4 + C ((-3:ℚ)/2) * X ^ 5 + X ^ 6

noncomputable def d2_Q2 : Polynomial ℚ :=
  C ((125:ℚ)/8388608) + C ((-1525:ℚ)/1048576) * X + C ((1315:ℚ)/32768) * X ^ 2
    + C ((-2935:ℚ)/8192) * X ^ 3 + C ((343:ℚ)/256) * X ^ 4 + C ((-67:ℚ)/32) * X ^ 5 + X ^ 6

def d2_M1 : Matrix (Fin 6) (Fin 6) ℚ :=
  !![    (127:ℚ)/260, (1379:ℚ)/7800, (695:ℚ)/2028, (1423:ℚ)/9360, (573:ℚ)/2600, (11:ℚ)/78;
    (3:ℚ)/16, (1:ℚ)/5, (29:ℚ)/208, (29:ℚ)/192, (3:ℚ)/32, (5:ℚ)/48;
    (163:ℚ)/480, (449:ℚ)/3600, (1141:ℚ)/3120, (457:ℚ)/2880, (1081:ℚ)/4800, (119:ℚ)/864;
    (1:ℚ)/8, (2:ℚ)/15, (7:ℚ)/52, (7:ℚ)/48, (7:ℚ)/80, (7:ℚ)/72;
    (13:ℚ)/72, (73:ℚ)/1080, (7:ℚ)/36, (37:ℚ)/432, (13:ℚ)/60, (25:ℚ)/216;
    (1:ℚ)/16, (1:ℚ)/15, (7:ℚ)/104, (7:ℚ)/96, (3:ℚ)/40, (1:ℚ)/12]

def d2_M2 : Matrix (Fin 6) (Fin 6) ℚ :=
  !![    (197:ℚ)/480, (349:ℚ)/900, (107:ℚ)/520, (29:ℚ)/160, (11:ℚ)/1200, (-2:ℚ)/135;
    (31:ℚ)/104, (991:ℚ)/1560, (279:ℚ)/2704, (253:ℚ)/832, (-7:ℚ)/160, (71:ℚ)/1872;
    (163:ℚ)/768, (281:ℚ)/1440, (10:ℚ)/39, (71:ℚ)/288, (13:ℚ)/320, (7:ℚ)/288;
    (43:ℚ)/320, (221:ℚ)/600, (1:ℚ)/5, (53:ℚ)/120, (-3:ℚ)/400, (11:ℚ)/120;
    (43:ℚ)/576, (71:ℚ)/1080, (7:ℚ)/78, (1:ℚ)/12, (41:ℚ)/360, (73:ℚ)/648;
    (1:ℚ)/32, (19:ℚ)/120, (3:ℚ)/52, (3:ℚ)/16, (1:ℚ)/10, (17:ℚ)/72]

def d2_P_rows : List (List ℤ) := [
  [149909760, 9993984, 11531520, 12492480, 14990976, 16656640, 131171040, -9993984, -11531520, -12492480, -14990976, -16656640],
  [10038600, 151248240, 772200, 836550, 1003860, 1115400, -10038600, 129832560, -772200, -836550, -1003860, -1115400],
  [10810800, -139819680, 831600, 900900, 1081080, 1201200, -10810800, 139819680, -831600, -900900, -1081080, -1201200],
  [11711700, 780780, 153153000, 13663650, 16396380, 18218200, -11711700, -780780, 127927800, -13663650, -16396380, -18218200],
  [12776400, 851760, 13759200, 155446200, 2555280, 2839200, -12776400, -851760, -13759200, 125634600, -2555280, -2839200],
  [14054040, 936936, 15135120, -138198060, 2810808, 3123120, -14054040, -936936, -15135120, 138198060, -2810808, -3123120],
  [15615600, 1041040, 16816800, 2602600, 159279120, 20820800, -15615600, -1041040, -16816800, -2602600, 121801680, -20820800],
  [17567550, 1171170, 18918900, 2927925, 21081060, 163963800, -17567550, -1171170, -18918900, -2927925, -21081060, 117117000],
  [20077200, 1338480, 21621600, 3346200, 24092640, -133848000, -20077200, -1338480, -21621600, -3346200, -24092640, 133848000],
  [-140540400, -9369360, 12612600, -9759750, 11711700, -10410400, 140540400, 9369360, -12612600, 9759750, -11711700, 10410400],
  [0, 0, -140540400, -11711700, 14054040, -12492480, 0, 0, 140540400, 11711700, -14054040, 12492480],
  [0, 0, 0, 0, -140540400, -15615600, 0, 0, 0, 0, 140540400, 15615600]
]
def d2_PT_rows : List (List ℤ) := [
  [149909760, 10038600, 10810800, 11711700, 12776400, 14054040, 15615600, 17567550, 20077200, -140540400, 0, 0],
  [9993984, 151248240, -139819680, 780780, 851760, 936936, 1041040, 1171170, 1338480, -9369360, 0, 0],
  [11531520, 772200, 831600, 153153000, 13759200, 15135120, 16816800, 18918900, 21621600, 12612600, -140540400, 0],
  [12492480, 836550, 900900, 13663650, 155446200, -138198060, 2602600, 2927925, 3346200, -9759750, -11711700, 0],
  [14990976, 1003860, 1081080, 16396380, 2555280, 2810808, 159279120, 21081060, 24092640, 11711700, 14054040, -140540400],
  [16656640, 1115400, 1201200, 18218200, 2839200, 3123120, 20820800, 163963800, -133848000, -10410400, -12492480, -15615600],
  [131171040, -10038600, -10810800, -11711700, -12776400, -14054040, -15615600, -17567550, -20077200, 140540400, 0, 0],
  [-9993984, 129832560, 139819680, -780780, -851760, -936936, -1041040, -1171170, -1338480, 9369360, 0, 0],
  [-11531520, -772200, -831600, 127927800, -13759200, -15135120, -16816800, -18918900, -21621600, -12612600, 140540400, 0],
  [-12492480, -836550, -900900, -13663650, 125634600, 138198060, -2602600, -2927925, -3346200, 9759750, 11711700, 0],
  [-14990976, -1003860, -1081080, -16396380, -2555280, -2810808, 121801680, -21081060, -24092640, -11711700, -14054040, 140540400],
  [-16656640, -1115400, -1201200, -18218200, -2839200, -3123120, -20820800, 117117000, 133848000, 10410400, 12492480, 15615600]
]
def d2_P : Matrix (Fin 12) (Fin 12) ℚ := matOfRowsZ 281080800 d2_P_rows

def d2_Pinv_rows : List (List ℤ) := [
  [5405400, 0, 720720, 0, 0, 831600, 0, 0, 997920, -4763880, 263340, 399168],
  [0, 5405400, -5019300, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 5405400, 0, 900900, 0, 0, 1081080, 694980, -4594590, 432432],
  [0, 0, 0, 0, 5405400, -4914000, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 5405400, 0, 1201200, 772200, 900900, -4324320],
  [0, 0, 0, 0, 0, 0, 0, 5405400, -4729725, 0, 0, 0],
  [5405400, 0, 0, 0, 0, 0, 0, 0, 0, 5765760, 960960, 1153152],
  [0, 5405400, 5791500, 0, 0, 0, 0, 0, 0, 831600, 138600, 166320],
  [0, 0, 0, 5405400, 0, 0, 0, 0, 0, 450450, 5930925, 1261260],
  [0, 0, 0, 0, 5405400, 5896800, 0, 0, 0, 1081080, 1261260, 432432],
  [0, 0, 0, 0, 0, 0, 5405400, 0, 0, 600600, 700700, 6246240],
  [0, 0, 0, 0, 0, 0, 0, 5405400, 6081075, 1544400, 1801800, 2162160]
]
def d2_PinvT_rows : List (List ℤ) := [
  [5405400, 0, 0, 0, 0, 0, 5405400, 0, 0, 0, 0, 0],
  [0, 5405400, 0, 0, 0, 0, 0, 5405400, 0, 0, 0, 0],
  [720720, -5019300, 0, 0, 0, 0, 0, 5791500, 0, 0, 0, 0],
  [0, 0, 5405400, 0, 0, 0, 0, 0, 5405400, 0, 0, 0],
  [0, 0, 0, 5405400, 0, 0, 0, 0, 0, 5405400, 0, 0],
  [831600, 0, 900900, -4914000, 0, 0, 0, 0, 0, 5896800, 0, 0],
  [0, 0, 0, 0, 5405400, 0, 0, 0, 0, 0, 5405400, 0],
  [0, 0, 0, 0, 0, 5405400, 0, 0, 0, 0, 0, 5405400],
  [997920, 0, 1081080, 0, 1201200, -4729725, 0, 0, 0, 0, 0, 6081075],
  [-4763880, 0, 694980, 0, 772200, 0, 5765760, 831600, 450450, 1081080, 600600, 1544400],
  [263340, 0, -4594590, 0, 900900, 0, 960960, 138600, 5930925, 1261260, 700700, 1801800],
  [399168, 0, 432432, 0, -4324320, 0, 1153152, 166320, 1261260, 432432, 6246240, 2162160]
]
def d2_Pinv : Matrix (Fin 12) (Fin 12) ℚ := matOfRowsZ 5405400 d2_Pinv_rows

def d2_Q1vals : Fin 7 → ℚ := ![(1:ℚ)/2097152, (-102943:ℚ)/2097152, (49739969:ℚ)/2097152, (848199841:ℚ)/2097152, (5636482433:ℚ)/2097152, (23595714401:ℚ)/2097152, (74754278977:ℚ)/2097152]
def d2_Q2vals : Fin 7 → ℚ := ![(125:ℚ)/8388608, (-616491:ℚ)/8388608, (131943725:ℚ)/8388608, (2679568517:ℚ)/8388608, (19064844765:ℚ)/8388608, (82842915125:ℚ)/8388608, (268733132429:ℚ)/8388608]


/-! ## §3 The two 6x6 blocks -/

theorem d2_Q1_natDegree : d2_Q1.natDegree ≤ 6 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  have h0 : m ≠ 0 := by omega
  have h1 : m ≠ 1 := by omega
  have h2 : m ≠ 2 := by omega
  have h3 : m ≠ 3 := by omega
  have h4 : m ≠ 4 := by omega
  have h5 : m ≠ 5 := by omega
  have h6 : m ≠ 6 := by omega
  have h1' : ¬ (1 = m) := by omega
  simp [d2_Q1, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, h0, h1', h2, h3, h4, h5, h6]

theorem d2_Q2_natDegree : d2_Q2.natDegree ≤ 6 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  have h0 : m ≠ 0 := by omega
  have h1 : m ≠ 1 := by omega
  have h2 : m ≠ 2 := by omega
  have h3 : m ≠ 3 := by omega
  have h4 : m ≠ 4 := by omega
  have h5 : m ≠ 5 := by omega
  have h6 : m ≠ 6 := by omega
  have h1' : ¬ (1 = m) := by omega
  simp [d2_Q2, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, h0, h1', h2, h3, h4, h5, h6]

theorem d2_Q1_eval (k : Fin 7) : d2_Q1.eval (((k : ℕ) : ℚ)) = d2_Q1vals k := by
  fin_cases k <;> simp [d2_Q1, d2_Q1vals] <;> norm_num

theorem d2_Q2_eval (k : Fin 7) : d2_Q2.eval (((k : ℕ) : ℚ)) = d2_Q2vals k := by
  fin_cases k <;> simp [d2_Q2, d2_Q2vals] <;> norm_num

def detZ : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n + 1, M =>
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) * M 0 j *
        detZ n (M.submatrix Fin.succ j.succAbove)

theorem detZ_eq_det : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ),
    (detZ n M : ℚ) = (M.map (Int.cast : ℤ → ℚ)).det
  | 0, _ => by simp [detZ, Matrix.det_fin_zero]
  | n + 1, M => by
      simp only [detZ, Matrix.det_succ_row_zero, Int.cast_sum, Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [detZ_eq_det n]
      rfl

def shiftMatZ (r : Fin 6 → ℤ) (M_rZ : Matrix (Fin 6) (Fin 6) ℤ) (k : Fin 7) :
    Matrix (Fin 6) (Fin 6) ℤ :=
  fun i j => (if i = j then r i * (k.val : ℤ) else 0) - M_rZ i j

theorem charpoly6_of_detZ {M : Matrix (Fin 6) (Fin 6) ℚ} {q : Polynomial ℚ}
    (r : Fin 6 → ℤ) (M_rZ : Matrix (Fin 6) (Fin 6) ℤ)
    (hr : ∀ i, r i ≠ 0)
    (hscaled : ∀ i j : Fin 6, (r i : ℚ) * M i j = (M_rZ i j : ℚ))
    (hq : q.natDegree ≤ 6) (valDen : ℤ) (hden : valDen ≠ 0) (valsNum : Fin 7 → ℤ)
    (hvals : ∀ k : Fin 7, q.eval ((k.val : ℕ) : ℚ) = (valsNum k : ℚ) / (valDen : ℚ))
    (hcheck : (List.finRange 7).all (fun k =>
      detZ 6 (shiftMatZ r M_rZ k) * valDen == valsNum k * (∏ i : Fin 6, r i)) = true) :
    M.charpoly = q := by
  have hpt : ∀ k : Fin 7, M.charpoly.eval ((k.val : ℕ) : ℚ) = q.eval ((k.val : ℕ) : ℚ) := by
    intro k
    have hk := beq_iff_eq.mp (List.all_eq_true.mp hcheck k (by simp))
    have hmulMat : Matrix.diagonal (fun i => (r i : ℚ))
          * (Matrix.scalar (Fin 6) ((k.val : ℕ) : ℚ) - M)
        = (shiftMatZ r M_rZ k).map (Int.cast : ℤ → ℚ) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.map_apply, shiftMatZ]
      rw [Finset.sum_eq_single i (fun l _ hl => by rw [ite_eq_right (Ne.symm hl), zero_mul])
        (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left (rfl : i = i)]
      by_cases hij : i = j
      · subst hij; simp only [ite_true, mul_sub, hscaled i i]; push_cast; ring
      · simp only [hij, ite_false, zero_sub]; rw [mul_neg, hscaled i j]; push_cast; ring
    have hdetEq : (∏ i : Fin 6, (r i : ℚ))
          * (Matrix.scalar (Fin 6) ((k.val : ℕ) : ℚ) - M).det
        = (detZ 6 (shiftMatZ r M_rZ k) : ℚ) := by
      have h1 := congrArg Matrix.det hmulMat
      rw [Matrix.det_mul, Matrix.det_diagonal, ← detZ_eq_det] at h1
      exact h1
    have hprod_ne : (∏ i : Fin 6, (r i : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => Int.cast_ne_zero.mpr (hr i))
    have hdenQ : (valDen : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden
    have hkQ : (detZ 6 (shiftMatZ r M_rZ k) : ℚ) * (valDen : ℚ)
        = (valsNum k : ℚ) * (∏ i : Fin 6, (r i : ℚ)) := by
      exact_mod_cast hk
    rw [Matrix.eval_charpoly, hvals k]
    have hdetRatio : (Matrix.scalar (Fin 6) ((k.val : ℕ) : ℚ) - M).det
        = (detZ 6 (shiftMatZ r M_rZ k) : ℚ) / (∏ i : Fin 6, (r i : ℚ)) := by
      rw [eq_div_iff hprod_ne, mul_comm]; exact hdetEq
    rw [hdetRatio, div_eq_div_iff hprod_ne hdenQ]
    exact hkQ
  symm
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun k : Fin 7 => ((k : ℕ) : ℚ))
    (fun a b hab => Fin.ext (Nat.cast_injective hab)) (fun k => (hpt k).symm) ?_
  rw [Fintype.card_fin]
  have h1 : M.charpoly.natDegree = 6 := Matrix.charpoly_natDegree_eq_dim M
  omega

private def d2_M1_rlcm : Fin 6 → ℤ := ![608400, 12480, 561600, 9360, 2160, 6240]
private def d2_M1_rZ : Matrix (Fin 6) (Fin 6) ℤ := !![297180, 107562, 208500, 92495, 134082, 85800;
    2340, 2496, 1740, 1885, 1170, 1300;
    190710, 70044, 205380, 89115, 126477, 77350;
    1170, 1248, 1260, 1365, 819, 910;
    390, 146, 420, 185, 468, 250;
    390, 416, 420, 455, 468, 520]
private def d2_Q1vals_num : Fin 7 → ℤ := ![1, (-102943:ℤ), 49739969, 848199841, 5636482433, 23595714401, 74754278977]

private theorem d2_M1_scaled_eq :
    ∀ i j : Fin 6, (d2_M1_rlcm i : ℚ) * d2_M1 i j = (d2_M1_rZ i j : ℚ) := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [d2_M1_rlcm, d2_M1, d2_M1_rZ]

private def d2_M2_rlcm : Fin 6 → ℤ := ![280800, 486720, 149760, 4800, 336960, 18720]
private def d2_M2_rZ : Matrix (Fin 6) (Fin 6) ℤ := !![115245, 108888, 57780, 50895, 2574, (-4160:ℤ);
    145080, 309192, 50220, 148005, (-21294:ℤ), 18460;
    31785, 29224, 38400, 36920, 6084, 3640;
    645, 1768, 960, 2120, (-36:ℤ), 440;
    25155, 22152, 30240, 28080, 38376, 37960;
    585, 2964, 1080, 3510, 1872, 4420]
private def d2_Q2vals_num : Fin 7 → ℤ := ![125, (-616491:ℤ), 131943725, 2679568517, 19064844765, 82842915125, 268733132429]

private theorem d2_M2_scaled_eq :
    ∀ i j : Fin 6, (d2_M2_rlcm i : ℚ) * d2_M2 i j = (d2_M2_rZ i j : ℚ) := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [d2_M2_rlcm, d2_M2, d2_M2_rZ]

theorem d2_charpoly_M1 : d2_M1.charpoly = d2_Q1 :=
  charpoly6_of_detZ d2_M1_rlcm d2_M1_rZ (fun i => by fin_cases i <;> decide)
    d2_M1_scaled_eq d2_Q1_natDegree 2097152 (by decide) d2_Q1vals_num
    (fun k => by rw [d2_Q1_eval]; fin_cases k <;> norm_num [d2_Q1vals, d2_Q1vals_num])
    (by decide)

theorem d2_charpoly_M2 : d2_M2.charpoly = d2_Q2 :=
  charpoly6_of_detZ d2_M2_rlcm d2_M2_rZ (fun i => by fin_cases i <;> decide)
    d2_M2_scaled_eq d2_Q2_natDegree 8388608 (by decide) d2_Q2vals_num
    (fun k => by rw [d2_Q2_eval]; fin_cases k <;> norm_num [d2_Q2vals, d2_Q2vals_num])
    (by decide)

/-! ## §4 Block-diagonal compression of the 12x12 matrix -/

/-- `diag(M1, M2)` reindexed onto `Fin 12` (`6 + 6`). -/
def d2_blockDiag : Matrix (Fin 12) (Fin 12) ℚ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks d2_M1 (0 : Matrix (Fin 6) (Fin 6) ℚ)
      (0 : Matrix (Fin 6) (Fin 6) ℚ) d2_M2)

theorem d2_charpoly_blockDiag : d2_blockDiag.charpoly
    = d2_M1.charpoly * d2_M2.charpoly := by
  unfold d2_blockDiag
  rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁]

/-- Precomputed integer-cleared rows (denominator `87609600`) of the block-diagonal form. -/
def d2_blockDli_rows : List (List ℤ) := [
  [42793920, 15488928, 30024000, 13319280, 19307808, 12355200, 0, 0, 0, 0, 0, 0],
  [16426800, 17521920, 12214800, 13232700, 8213400, 9126000, 0, 0, 0, 0, 0, 0],
  [29750760, 10926864, 32039280, 13901940, 19730412, 12066600, 0, 0, 0, 0, 0, 0],
  [10951200, 11681280, 11793600, 12776400, 7665840, 8517600, 0, 0, 0, 0, 0, 0],
  [15818400, 5921760, 17035200, 7503600, 18982080, 10140000, 0, 0, 0, 0, 0, 0],
  [5475600, 5840640, 5896800, 6388200, 6570720, 7300800, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 35956440, 33973056, 18027360, 15879240, 803088, -1297920],
  [0, 0, 0, 0, 0, 0, 26114400, 55654560, 9039600, 26640900, -3832920, 3322800],
  [0, 0, 0, 0, 0, 0, 18594225, 17096040, 22464000, 21598200, 3559140, 2129400],
  [0, 0, 0, 0, 0, 0, 11772540, 32269536, 17521920, 38694240, -657072, 8030880],
  [0, 0, 0, 0, 0, 0, 6540300, 5759520, 7862400, 7300800, 9977760, 9869600],
  [0, 0, 0, 0, 0, 0, 2737800, 13871520, 5054400, 16426800, 8760960, 20685600]
]
def d2_blockDliT_rows : List (List ℤ) := [
  [42793920, 16426800, 29750760, 10951200, 15818400, 5475600, 0, 0, 0, 0, 0, 0],
  [15488928, 17521920, 10926864, 11681280, 5921760, 5840640, 0, 0, 0, 0, 0, 0],
  [30024000, 12214800, 32039280, 11793600, 17035200, 5896800, 0, 0, 0, 0, 0, 0],
  [13319280, 13232700, 13901940, 12776400, 7503600, 6388200, 0, 0, 0, 0, 0, 0],
  [19307808, 8213400, 19730412, 7665840, 18982080, 6570720, 0, 0, 0, 0, 0, 0],
  [12355200, 9126000, 12066600, 8517600, 10140000, 7300800, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 35956440, 26114400, 18594225, 11772540, 6540300, 2737800],
  [0, 0, 0, 0, 0, 0, 33973056, 55654560, 17096040, 32269536, 5759520, 13871520],
  [0, 0, 0, 0, 0, 0, 18027360, 9039600, 22464000, 17521920, 7862400, 5054400],
  [0, 0, 0, 0, 0, 0, 15879240, 26640900, 21598200, 38694240, 7300800, 16426800],
  [0, 0, 0, 0, 0, 0, 803088, -3832920, 3559140, -657072, 9977760, 8760960],
  [0, 0, 0, 0, 0, 0, -1297920, 3322800, 2129400, 8030880, 9869600, 20685600]
]

def d2_blockDli : Matrix (Fin 12) (Fin 12) ℚ := matOfRowsZ 87609600 d2_blockDli_rows

private def d2_M1_rows73 : List (List ℤ) := [
  [3566160, 1290744, 2502000, 1109940, 1608984, 1029600],
  [1368900, 1460160, 1017900, 1102725, 684450, 760500],
  [2479230, 910572, 2669940, 1158495, 1644201, 1005550],
  [912600, 973440, 982800, 1064700, 638820, 709800],
  [1318200, 493480, 1419600, 625300, 1581840, 845000],
  [456300, 486720, 491400, 532350, 547560, 608400]
]
private def d2_M2_rows87 : List (List ℤ) := [
  [35956440, 33973056, 18027360, 15879240, 803088, -1297920],
  [26114400, 55654560, 9039600, 26640900, -3832920, 3322800],
  [18594225, 17096040, 22464000, 21598200, 3559140, 2129400],
  [11772540, 32269536, 17521920, 38694240, -657072, 8030880],
  [6540300, 5759520, 7862400, 7300800, 9977760, 9869600],
  [2737800, 13871520, 5054400, 16426800, 8760960, 20685600]
]

private def blockDiagRows87 : List (List ℤ) :=
  (d2_M1_rows73.map (fun r => r.map (· * 12) ++ List.replicate 6 0)) ++
    (d2_M2_rows87.map (fun r => List.replicate 6 0 ++ r))

theorem d2_blockDiag_eq_li : d2_blockDiag = d2_blockDli := by
  have hM1 : d2_M1 = matOfRowsZ 7300800 d2_M1_rows73 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [d2_M1, matOfRowsZ, d2_M1_rows73]
  have hM2 : d2_M2 = matOfRowsZ 87609600 d2_M2_rows87 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [d2_M2, matOfRowsZ, d2_M2_rows87]
  have hBD : d2_blockDiag = matOfRowsZ 87609600 blockDiagRows87 := by
    have hLen1 : listAllLen 6 6 d2_M1_rows73 = true := by decide
    have hLen2 : listAllLen 6 6 d2_M2_rows87 = true := by decide
    have hlen1 := listAllLen_length hLen1
    have hlen2 := listAllLen_length hLen2
    have hsymm_inl : ∀ (u : Fin 12) (hu : u.val < 6),
        (finSumFinEquiv (m := 6) (n := 6)).symm u = Sum.inl ⟨u.val, hu⟩ := by
      intro u hu; rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_left]; ext; rfl
    have hsymm_inr : ∀ (u : Fin 12) (hu : ¬ u.val < 6),
        (finSumFinEquiv (m := 6) (n := 6)).symm u = Sum.inr ⟨u.val - 6, by omega⟩ := by
      intro u hu; rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_right]; ext; simp; omega
    ext i j
    simp only [d2_blockDiag, Matrix.reindex_apply, Matrix.submatrix_apply,
      matOfRowsZ, Matrix.of_apply, blockDiagRows87]
    by_cases hi : i.val < 6 <;> by_cases hj : j.val < 6
    · simp only [hsymm_inl i hi, hsymm_inl j hj, Matrix.fromBlocks_apply₁₁, hM1, matOfRowsZ, Matrix.of_apply]
      have hi1 : i.val < (d2_M1_rows73.map (fun r => r.map (· * 12) ++ List.replicate 6 0)).length := by
        rw [List.length_map, hlen1]; exact hi
      have hjr : j.val < (d2_M1_rows73.getD i.val []).length := by
        rw [listAllLen_getD hLen1 ⟨i.val, hi⟩]; exact hj
      have hjr_map : j.val < ((d2_M1_rows73.getD i.val []).map (· * 12)).length := by
        rw [List.length_map]; exact hjr
      rw [list_append_getD_left _ _ i.val [] hi1,
        list_map_getD _ d2_M1_rows73 i.val [] [] (by rw [hlen1]; exact hi),
        list_append_getD_left _ _ j.val 0 hjr_map,
        list_map_getD _ (d2_M1_rows73.getD i.val []) j.val 0 0 hjr]
      push_cast; ring
    · simp only [hsymm_inl i hi, hsymm_inr j hj, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hi1 : i.val < (d2_M1_rows73.map (fun r => r.map (· * 12) ++ List.replicate 6 0)).length := by
        rw [List.length_map, hlen1]; exact hi
      have hlen_row : ((d2_M1_rows73.getD i.val []).map (· * 12)).length = 6 := by
        rw [List.length_map, listAllLen_getD hLen1 ⟨i.val, hi⟩]
      have hjr : ((d2_M1_rows73.getD i.val []).map (· * 12)).length ≤ j.val := by
        rw [hlen_row]; omega
      have hjr2 : j.val - ((d2_M1_rows73.getD i.val []).map (· * 12)).length < 6 := by
        rw [hlen_row]; omega
      rw [list_append_getD_left _ _ i.val [] hi1,
        list_map_getD _ d2_M1_rows73 i.val [] [] (by rw [hlen1]; exact hi),
        list_append_getD_right _ _ j.val 0 hjr, list_replicate_getD 6 _ 0 0 hjr2]
      simp
    · simp only [hsymm_inr i hi, hsymm_inl j hj, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      have hlenM1 : (d2_M1_rows73.map (fun r => r.map (· * 12) ++ List.replicate 6 0)).length = 6 := by
        rw [List.length_map, hlen1]
      have hi1 : (d2_M1_rows73.map (fun r => r.map (· * 12) ++ List.replicate 6 0)).length ≤ i.val := by
        rw [hlenM1]; omega
      have hi2 : i.val - (d2_M1_rows73.map (fun r => r.map (· * 12) ++ List.replicate 6 0)).length < d2_M2_rows87.length := by
        rw [hlenM1, hlen2]; omega
      rw [list_append_getD_right _ _ i.val [] hi1,
        list_map_getD _ d2_M2_rows87 _ [] [] hi2,
        list_append_getD_left _ _ j.val 0 (by rw [List.length_replicate]; omega),
        list_replicate_getD 6 _ 0 0 (by omega)]
      simp
    · simp only [hsymm_inr i hi, hsymm_inr j hj, Matrix.fromBlocks_apply₂₂,
        hM2, matOfRowsZ, Matrix.of_apply]
      have hlenM1 : (d2_M1_rows73.map (fun r => r.map (· * 12) ++ List.replicate 6 0)).length = 6 := by
        rw [List.length_map, hlen1]
      have hi1 : (d2_M1_rows73.map (fun r => r.map (· * 12) ++ List.replicate 6 0)).length ≤ i.val := by
        rw [hlenM1]; omega
      have hi2 : i.val - (d2_M1_rows73.map (fun r => r.map (· * 12) ++ List.replicate 6 0)).length < d2_M2_rows87.length := by
        rw [hlenM1, hlen2]; omega
      rw [list_append_getD_right _ _ i.val [] hi1,
        list_map_getD _ d2_M2_rows87 _ [] [] hi2,
        list_append_getD_right _ _ j.val 0 (by rw [List.length_replicate]; omega),
        hlenM1, List.length_replicate]
  rw [hBD]
  have heq : blockDiagRows87 = d2_blockDli_rows := beq_iff_eq.mp (by decide)
  rw [heq, d2_blockDli]

/-- `P` conjugates `d2_M12` to the block-diagonal form. -/
theorem d2_P_sim : d2_M12 * d2_P = d2_P * d2_blockDli := by
  have hLenM12 : listAllLen 12 12 d2_M12li_rows = true := by decide
  have hLenP : listAllLen 12 12 d2_P_rows = true := by decide
  have hLenPT : listAllLen 12 12 d2_PT_rows = true := by decide
  have hLenBDT : listAllLen 12 12 d2_blockDliT_rows = true := by decide
  have hPT : checkTransposeZ 12 12 d2_P_rows d2_PT_rows = true := by decide
  have hBDT : checkTransposeZ 12 12 d2_blockDli_rows d2_blockDliT_rows = true := by decide
  have hL : d2_M12 * d2_P = matOfRowsZ (94443148800 * 281080800) (matMulListZ d2_M12li_rows d2_PT_rows) :=
    matOfRowsZ_mul_eq_scaled (n := 12) (k := 12) (m := 12)
      (DA := 94443148800) (DB := 281080800) (DC := 94443148800 * 281080800)
      (by norm_num) (by norm_num) (by norm_num)
      (sL := 1) (sR := 1) (by decide) (by decide) (by norm_num)
      d2_M12li_rows d2_P_rows d2_PT_rows (matMulListZ d2_M12li_rows d2_PT_rows)
      hLenM12 hLenPT (by decide) hPT (by decide)
  have hR : d2_P * d2_blockDli = matOfRowsZ (281080800 * 87609600) (matMulListZ d2_P_rows d2_blockDliT_rows) :=
    matOfRowsZ_mul_eq_scaled (n := 12) (k := 12) (m := 12)
      (DA := 281080800) (DB := 87609600) (DC := 281080800 * 87609600)
      (by norm_num) (by norm_num) (by norm_num)
      (sL := 1) (sR := 1) (by decide) (by decide) (by norm_num)
      d2_P_rows d2_blockDli_rows d2_blockDliT_rows (matMulListZ d2_P_rows d2_blockDliT_rows)
      hLenP hLenBDT (by decide) hBDT (by decide)
  have hEq : matMulListZ d2_M12li_rows d2_PT_rows = scaleRowsZ 1078 (matMulListZ d2_P_rows d2_blockDliT_rows) :=
    beq_iff_eq.mp (by decide)
  rw [hL, hR]
  ext i j
  simp only [matOfRowsZ, Matrix.of_apply]
  have hiR : i.val < (matMulListZ d2_P_rows d2_blockDliT_rows).length := by
    unfold matMulListZ; simp [(listAllLen_length hLenP)]
  have hjR : j.val < ((matMulListZ d2_P_rows d2_blockDliT_rows).getD i.val []).length := by
    unfold matMulListZ
    rw [list_map_getD _ d2_P_rows i.val [] [] (by rw [listAllLen_length hLenP]; exact i.isLt)]
    simp [(listAllLen_length hLenBDT)]
  rw [hEq, scaleRowsZ_getD 1078 _ i.val j.val hiR hjR]
  push_cast
  ring

theorem d2_P_left_inv : d2_P * d2_Pinv = 1 := by
  rw [← matOfRowsZ_idRowsZ 12]
  exact matOfRowsZ_mul_eq_scaled (n := 12) (k := 12) (m := 12)
    (DA := 281080800) (DB := 5405400) (DC := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (sL := 1) (sR := 281080800 * 5405400) (by decide) (by decide) (by norm_num)
    d2_P_rows d2_Pinv_rows d2_PinvT_rows (idRowsZ 12)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem d2_P_right_inv : d2_Pinv * d2_P = 1 := by
  rw [← matOfRowsZ_idRowsZ 12]
  exact matOfRowsZ_mul_eq_scaled (n := 12) (k := 12) (m := 12)
    (DA := 5405400) (DB := 281080800) (DC := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (sL := 1) (sR := 5405400 * 281080800) (by decide) (by decide) (by norm_num)
    d2_Pinv_rows d2_P_rows d2_PT_rows (idRowsZ 12)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem d2_charpoly_M12 : d2_M12.charpoly = d2_M1.charpoly * d2_M2.charpoly := by
  have h1 : d2_M12 = (d2_M12 * d2_P) * d2_Pinv := by
    rw [Matrix.mul_assoc, d2_P_left_inv, Matrix.mul_one]
  have h2 : d2_M12 = d2_P * d2_blockDli * d2_Pinv := by
    rw [h1, d2_P_sim]
  rw [h2, Matrix.charpoly_mul_comm (d2_P * d2_blockDli) d2_Pinv, ← Matrix.mul_assoc,
    d2_P_right_inv, Matrix.one_mul, ← d2_blockDiag_eq_li, d2_charpoly_blockDiag]

/-! ## §5 The 12x12 compression's characteristic polynomial -/

/-- **The characteristic polynomial of the 12x12 head compression.** It is the product
of the two explicit irreducible sextics `d2_Q1`, `d2_Q2`. -/
theorem d2_M12_charpoly_eq : d2_M12.charpoly = d2_Q1 * d2_Q2 := by
  rw [d2_charpoly_M12, d2_charpoly_M1, d2_charpoly_M2]

/-! ## §6 Eigenvalue / characteristic-polynomial link (stage-3 intermediate)

These lemmas are the cheap half of stage 3: the real characteristic polynomial is
the image of the rational one, and every eigenvalue is a root of it.  Turning that
into *bracket* enclosures `wLo j ≤ d2_eigenvalues (11 - j) ≤ wHi j` still needs
(i) the 32×32 factorisation `charpoly = X^20 · Q1 · Q2` (owned by
`D2CharpolyLift`, not yet ported) and (ii) a sign-change/Sturm count on `Q1`,
`Q2` at the rational bracket endpoints. -/

theorem d2_MR_charpoly_eq :
    MR.charpoly = d2_headCovData.charpoly.map (algebraMap ℚ ℝ) := by
  unfold MR
  rw [Matrix.charpoly_map]

theorem d2_headCovRaw_charpoly_eq_MR : d2_headCovRaw.charpoly = MR.charpoly :=
  congrArg Matrix.charpoly d2_headCovRaw_eq_MR

/-- `charpoly` of the honest real head covariance is the image of the rational
`charpoly` under `ℚ → ℝ`. -/
theorem d2_headCovRaw_charpoly_eq_map :
    d2_headCovRaw.charpoly = d2_headCovData.charpoly.map (algebraMap ℚ ℝ) := by
  rw [d2_headCovRaw_charpoly_eq_MR, d2_MR_charpoly_eq]

/-- Every eigenvalue of the head covariance is a root of its characteristic
polynomial. -/
theorem d2_eigenvalues_isRoot (i : Fin d2_r) :
    d2_headCovRaw.charpoly.IsRoot (d2_eigenvalues i) := by
  have h := d2_headCovRaw_herm.eigenvalues_mem_spectrum_real i
  rwa [Matrix.mem_spectrum_iff_isRoot_charpoly] at h

end SteinGate
