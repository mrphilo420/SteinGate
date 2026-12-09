import Mathlib
import SteinGate.Numerics.HermitianInertiaSpike

open Matrix QuadraticMap BigOperators
open SteinGate

/-! ## d=2 head-covariance inertia certificate (ledger item 12.21c).
The 32×32 rational head covariance S = top-left block of the official
`cvmGalerkinRatMatrixFin 2 4`, extracted and SHA-256-pinned via
`numerics_data/d2_head_cov_extract.lean`. This file certifies the inertia
of S: `sigPos = 12`, `sigNeg = 0` (hence nullity 20, no negative eigenvalue),
a sharper certificate to the qualitative Laurent–Massart bound used by the
capstone. All congruence, invertibility, and sign-count checks are kernel-verified
via cleared-denominator integer row lists and `decide` (no `native_decide` /
`Lean.ofReduceBool`). -/


def matMul {n m k : ℕ} (A : Matrix (Fin n) (Fin k) ℚ) (B : Matrix (Fin k) (Fin m) ℚ) :
    Matrix (Fin n) (Fin m) ℚ :=
  Matrix.of fun i j => ((List.finRange k).map fun idx => A i idx * B idx j).sum

theorem matMul_eq_mul {n m k : ℕ} (A : Matrix (Fin n) (Fin k) ℚ)
    (B : Matrix (Fin k) (Fin m) ℚ) : matMul A B = A * B := by
  ext i j
  simp only [matMul, Matrix.mul_apply, Matrix.of_apply]
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

def matEqB {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℚ) : Bool :=
  (List.finRange n).all (fun i => (List.finRange m).all (fun j => A i j == B i j))

theorem matEqB_sound {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℚ)
    (h : matEqB A B = true) : A = B := by
  ext i j
  have h0 : (List.finRange n).all
      (fun i' => (List.finRange m).all (fun j' => A i' j' == B i' j')) = true := h
  rw [List.all_eq_true] at h0
  have h1 := h0 i (by simp)
  rw [List.all_eq_true] at h1
  exact LawfulBEq.eq_of_beq (h1 j (by simp))

theorem matEqB_of_eq {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℚ) (h : A = B) :
    matEqB A B = true := by
  subst h
  unfold matEqB
  simp [List.all_eq_true]

/-- `matMulDiag B D i j = Σ_k B k i * D k * B k j` = `Bᵀ · diag(D) · B`. -/
def matMulDiag {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (D : Fin n → ℚ) :
    Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => ((List.finRange n).map fun k => B k i * D k * B k j).sum

/-- Inner-sum collapse: `Σ_l B l i * (Matrix.diagonal D) l k = B k i * D k`. -/
theorem diag_inner_sum {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (D : Fin n → ℚ)
    (i k : Fin n) : (∑ l, B l i * Matrix.diagonal D l k) = B k i * D k := by
  simp only [Matrix.diagonal_apply]
  rw [Finset.sum_eq_single k
      (fun l _ hl => by rw [ite_eq_right hl, mul_zero])
      (fun h => (h (Finset.mem_univ _)).elim)]
  rw [ite_eq_left (rfl : k = k)]

/-- The symbolic bridge: `matMulDiag B D = Bᵀ * Matrix.diagonal D * B`. -/
theorem matMulDiag_eq_mul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (D : Fin n → ℚ) :
    matMulDiag B D = Bᵀ * Matrix.diagonal D * B := by
  ext i j
  rw [matMulDiag, Matrix.of_apply,
      ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [show (fun k => (∑ l, B l i * Matrix.diagonal D l k) * B k j) =
        (fun k => B k i * D k * B k j) by
      funext k; rw [diag_inner_sum B D i k]]

/-! ## Kernel-reducible `List (List ℤ)` matrix machinery -/

def dotListZ : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotListZ as bs
  | _, _ => 0

theorem dotListZ_eq_sum :
    ∀ (k : ℕ) (r c : List ℤ), r.length = k → c.length = k →
      (dotListZ r c : ℚ) = ∑ idx : Fin k, (r.getD idx.val 0 : ℚ) * (c.getD idx.val 0 : ℚ)
  | 0, [], [], _, _ => by simp [dotListZ]
  | k + 1, a :: r, b :: c, hr, hc => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hr hc
    have ih := dotListZ_eq_sum k r c hr hc
    rw [dotListZ, Int.cast_add, Int.cast_mul, ih, Fin.sum_univ_succ]
    simp

def matMulListZ (A BT : List (List ℤ)) : List (List ℤ) :=
  A.map (fun rowA => BT.map (fun colB => dotListZ rowA colB))

def matOfRowsZ {n m : ℕ} (D : ℚ) (rows : List (List ℤ)) : Matrix (Fin n) (Fin m) ℚ :=
  Matrix.of fun i j => (((rows.getD i.val []).getD j.val 0 : ℤ) : ℚ) / D

theorem list_map_getD {α β : Type*} (f : α → β) (l : List α) (i : ℕ) (d₁ : α) (d₂ : β)
    (h : i < l.length) : (l.map f).getD i d₂ = f (l.getD i d₁) := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
      simpa using ih i h

theorem list_map_getD_eq {α β : Type*} (f : α → β) (l : List α) (i : ℕ) (d : α) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simpa using ih i

theorem list_zipWith_getD {α β γ : Type*} (f : α → β → γ) (la : List α) (lb : List β)
    (i : ℕ) (da : α) (db : β) (dc : γ) (ha : i < la.length) (hb : i < lb.length) :
    (List.zipWith f la lb).getD i dc = f (la.getD i da) (lb.getD i db) := by
  induction la generalizing lb i with
  | nil => simp at ha
  | cons a la ih =>
    cases lb with
    | nil => simp at hb
    | cons b lb =>
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at ha hb
        simpa using ih lb i ha hb

theorem finRange_getD {n : ℕ} (i d : Fin n) :
    (List.finRange n).getD i.val d = i := by
  have hi : i.val < (List.finRange n).length := by simp
  rw [List.getD_eq_getElem _ _ hi]
  ext
  simp

theorem list_append_getD_left {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  induction l₁ generalizing i with
  | nil => simp at h
  | cons a l₁ ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
      simpa using ih i h

theorem list_append_getD_right {α : Type*} (l₁ l₂ : List α) (i : ℕ) (d : α) (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  induction l₁ generalizing i with
  | nil => simp
  | cons a l₁ ih =>
    cases i with
    | zero => simp at h
    | succ i =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at h
      simpa [Nat.succ_sub_succ] using ih i h

theorem list_replicate_getD {α : Type*} (k i : ℕ) (a d : α) (h : i < k) :
    (List.replicate k a).getD i d = a := by
  rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_replicate]

def scaleRowsZ (s : ℤ) (rows : List (List ℤ)) : List (List ℤ) :=
  if s = 1 then rows else rows.map (fun r => r.map (· * s))

theorem scaleRowsZ_getD (s : ℤ) (rows : List (List ℤ)) (i j : ℕ)
    (hi : i < rows.length) (hj : j < (rows.getD i []).length) :
    ((scaleRowsZ s rows).getD i []).getD j 0 = (rows.getD i []).getD j 0 * s := by
  unfold scaleRowsZ
  split_ifs with hs
  · subst hs; simp
  · rw [list_map_getD (fun r => r.map (· * s)) rows i [] [] hi,
      list_map_getD (· * s) (rows.getD i []) j 0 0 hj]

def listAllLen (m k : ℕ) (rows : List (List ℤ)) : Bool :=
  (rows.length == m) && rows.all (fun r => r.length == k)

theorem listAllLen_length {m k : ℕ} {rows : List (List ℤ)}
    (h : listAllLen m k rows = true) : rows.length = m := by
  unfold listAllLen at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact h.1

theorem listAllLen_getD {m k : ℕ} {rows : List (List ℤ)}
    (h : listAllLen m k rows = true) (i : Fin m) :
    (rows.getD i.val []).length = k := by
  unfold listAllLen at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hi : i.val < rows.length := h.1 ▸ i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  exact h.2 _ (List.getElem_mem hi)

theorem matMulListZ_getD (A BT : List (List ℤ)) (i j : ℕ)
    (hi : i < A.length) (hj : j < BT.length) :
    ((matMulListZ A BT).getD i []).getD j 0 = dotListZ (A.getD i []) (BT.getD j []) := by
  unfold matMulListZ
  rw [list_map_getD (fun rowA => BT.map (fun colB => dotListZ rowA colB)) A i [] [] hi,
    list_map_getD (fun colB => dotListZ (A.getD i []) colB) BT j [] 0 hj]

def checkTransposeZ (m k : ℕ) (B BT : List (List ℤ)) : Bool :=
  (List.finRange m).all (fun j => (List.finRange k).all (fun i =>
    (BT.getD j.val []).getD i.val 0 == (B.getD i.val []).getD j.val 0))

theorem checkTransposeZ_sound {m k : ℕ} {B BT : List (List ℤ)}
    (h : checkTransposeZ m k B BT = true) (j : Fin m) (i : Fin k) :
    (BT.getD j.val []).getD i.val 0 = (B.getD i.val []).getD j.val 0 := by
  unfold checkTransposeZ at h
  rw [List.all_eq_true] at h
  have hj := h j (by simp)
  rw [List.all_eq_true] at hj
  exact beq_iff_eq.mp (hj i (by simp))

theorem matOfRowsZ_mul_eq_scaled {n k m : ℕ} {DA DB DC : ℚ}
    (hDA : DA ≠ 0) (hDB : DB ≠ 0) (hDC : DC ≠ 0)
    {sL sR : ℤ} (hsL : sL ≠ 0) (hsR : sR ≠ 0)
    (hScale : (sL : ℚ) * (DA * DB) = (sR : ℚ) * DC)
    (rowsA rowsB colsBT rowsC : List (List ℤ))
    (hLenA : listAllLen n k rowsA = true)
    (hLenBT : listAllLen m k colsBT = true)
    (hLenC : listAllLen n m rowsC = true)
    (hBT : checkTransposeZ m k rowsB colsBT = true)
    (hEq : (scaleRowsZ sL (matMulListZ rowsA colsBT) == scaleRowsZ sR rowsC) = true) :
    (@matOfRowsZ n k DA rowsA) * (@matOfRowsZ k m DB rowsB) = (@matOfRowsZ n m DC rowsC) := by
  have heqList := beq_iff_eq.mp hEq
  ext i j
  simp only [Matrix.mul_apply, matOfRowsZ, Matrix.of_apply]
  have hiA : i.val < rowsA.length := by rw [listAllLen_length hLenA]; exact i.isLt
  have hjBT : j.val < colsBT.length := by rw [listAllLen_length hLenBT]; exact j.isLt
  have hiC : i.val < rowsC.length := by rw [listAllLen_length hLenC]; exact i.isLt
  have hjC : j.val < (rowsC.getD i.val []).length := by rw [listAllLen_getD hLenC i]; exact j.isLt
  have hdot : (dotListZ (rowsA.getD i.val []) (colsBT.getD j.val []) : ℚ)
      = ∑ x : Fin k, ((rowsA.getD i.val []).getD x.val 0 : ℚ)
          * ((rowsB.getD x.val []).getD j.val 0 : ℚ) := by
    rw [dotListZ_eq_sum k _ _ (listAllLen_getD hLenA i) (listAllLen_getD hLenBT j)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [checkTransposeZ_sound hBT j x]
  have hLHS : ∑ x : Fin k, (((rowsA.getD i.val []).getD x.val 0 : ℤ) : ℚ) / DA
        * ((((rowsB.getD x.val []).getD j.val 0 : ℤ) : ℚ) / DB)
      = (dotListZ (rowsA.getD i.val []) (colsBT.getD j.val []) : ℚ) / (DA * DB) := by
    rw [hdot, Finset.sum_div]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  rw [hLHS]
  have hiM : i.val < (matMulListZ rowsA colsBT).length := by unfold matMulListZ; simp [hiA]
  have hjM : j.val < ((matMulListZ rowsA colsBT).getD i.val []).length := by
    unfold matMulListZ
    rw [list_map_getD (fun rowA => colsBT.map (fun colB => dotListZ rowA colB))
      rowsA i.val [] [] hiA]
    simp [hjBT]
  have hcell : ((scaleRowsZ sL (matMulListZ rowsA colsBT)).getD i.val []).getD j.val 0
      = ((scaleRowsZ sR rowsC).getD i.val []).getD j.val 0 := by rw [heqList]
  rw [scaleRowsZ_getD sL (matMulListZ rowsA colsBT) i.val j.val hiM hjM,
    scaleRowsZ_getD sR rowsC i.val j.val hiC hjC, matMulListZ_getD _ _ _ _ hiA hjBT] at hcell
  have hmul : (dotListZ (rowsA.getD i.val []) (colsBT.getD j.val []) : ℚ) * (sL : ℚ)
      = ((rowsC.getD i.val []).getD j.val 0 : ℚ) * (sR : ℚ) := by
    exact_mod_cast hcell
  have hsLQ : (sL : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hsL
  have hsRQ : (sR : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hsR
  calc (dotListZ (rowsA.getD i.val []) (colsBT.getD j.val []) : ℚ) / (DA * DB)
      = ((dotListZ (rowsA.getD i.val []) (colsBT.getD j.val []) : ℚ) * (sL : ℚ))
          / ((sL : ℚ) * (DA * DB)) := by field_simp
    _ = (((rowsC.getD i.val []).getD j.val 0 : ℚ) * (sR : ℚ)) / ((sR : ℚ) * DC) := by
        rw [hmul, hScale]
    _ = ((rowsC.getD i.val []).getD j.val 0 : ℚ) / DC := by field_simp

def idRowsZ (n : ℕ) : List (List ℤ) :=
  (List.finRange n).map (fun i => (List.finRange n).map (fun j => if i = j then 1 else 0))

theorem matOfRowsZ_idRowsZ (n : ℕ) : matOfRowsZ 1 (idRowsZ n) = (1 : Matrix (Fin n) (Fin n) ℚ) := by
  ext i j
  simp only [matOfRowsZ, Matrix.of_apply, idRowsZ, Matrix.one_apply, div_one]
  rw [list_map_getD _ (List.finRange n) i.val i [] (by simp),
    list_map_getD _ (List.finRange n) j.val j 0 (by simp),
    finRange_getD i i, finRange_getD j j]
  split_ifs <;> simp

def d2_headCovData_rows : List (List ℤ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 15, 14, 13, 0, 14, 12, 10, 0, 13, 10, 7, 0, 0, 0, 0, 12, -3, -2, -1, 8, -6, -4, -2, 4, -9, -6, -3],
  [0, 0, 0, 0, 0, 14, 28, 26, 0, 12, 24, 20, 0, 10, 20, 14, 0, 0, 0, 0, 24, 10, -4, -2, 16, 4, -8, -4, 8, -2, -12, -6],
  [0, 0, 0, 0, 0, 13, 26, 39, 0, 10, 20, 30, 0, 7, 14, 21, 0, 0, 0, 0, 36, 23, 10, -3, 24, 14, 4, -6, 12, 5, -2, -9],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 14, 12, 10, 0, 28, 24, 20, 0, 26, 20, 14, 0, 0, 0, 0, 8, -6, -4, -2, 16, -12, -8, -4, 8, -18, -12, -6],
  [0, 0, 0, 0, 0, 12, 24, 20, 0, 24, 48, 40, 0, 20, 40, 28, 0, 0, 0, 0, 16, 4, -8, -4, 32, 8, -16, -8, 16, -4, -24, -12],
  [0, 0, 0, 0, 0, 10, 20, 30, 0, 20, 40, 60, 0, 14, 28, 42, 0, 0, 0, 0, 24, 14, 4, -6, 48, 28, 8, -12, 24, 10, -4, -18],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 13, 10, 7, 0, 26, 20, 14, 0, 39, 30, 21, 0, 0, 0, 0, 4, -9, -6, -3, 8, -18, -12, -6, 12, -27, -18, -9],
  [0, 0, 0, 0, 0, 10, 20, 14, 0, 20, 40, 28, 0, 30, 60, 42, 0, 0, 0, 0, 8, -2, -12, -6, 16, -4, -24, -12, 24, -6, -36, -18],
  [0, 0, 0, 0, 0, 7, 14, 21, 0, 14, 28, 42, 0, 21, 42, 63, 0, 0, 0, 0, 12, 5, -2, -9, 24, 10, -4, -18, 36, 15, -6, -27],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 12, 24, 36, 0, 8, 16, 24, 0, 4, 8, 12, 0, 0, 0, 0, 48, 36, 24, 12, 32, 24, 16, 8, 16, 12, 8, 4],
  [0, 0, 0, 0, 0, -3, 10, 23, 0, -6, 4, 14, 0, -9, -2, 5, 0, 0, 0, 0, 36, 39, 26, 13, 24, 30, 20, 10, 12, 21, 14, 7],
  [0, 0, 0, 0, 0, -2, -4, 10, 0, -4, -8, 4, 0, -6, -12, -2, 0, 0, 0, 0, 24, 26, 28, 14, 16, 20, 24, 12, 8, 14, 20, 10],
  [0, 0, 0, 0, 0, -1, -2, -3, 0, -2, -4, -6, 0, -3, -6, -9, 0, 0, 0, 0, 12, 13, 14, 15, 8, 10, 12, 14, 4, 7, 10, 13],
  [0, 0, 0, 0, 0, 8, 16, 24, 0, 16, 32, 48, 0, 8, 16, 24, 0, 0, 0, 0, 32, 24, 16, 8, 64, 48, 32, 16, 32, 24, 16, 8],
  [0, 0, 0, 0, 0, -6, 4, 14, 0, -12, 8, 28, 0, -18, -4, 10, 0, 0, 0, 0, 24, 30, 20, 10, 48, 60, 40, 20, 24, 42, 28, 14],
  [0, 0, 0, 0, 0, -4, -8, 4, 0, -8, -16, 8, 0, -12, -24, -4, 0, 0, 0, 0, 16, 20, 24, 12, 32, 40, 48, 24, 16, 28, 40, 20],
  [0, 0, 0, 0, 0, -2, -4, -6, 0, -4, -8, -12, 0, -6, -12, -18, 0, 0, 0, 0, 8, 10, 12, 14, 16, 20, 24, 28, 8, 14, 20, 26],
  [0, 0, 0, 0, 0, 4, 8, 12, 0, 8, 16, 24, 0, 12, 24, 36, 0, 0, 0, 0, 16, 12, 8, 4, 32, 24, 16, 8, 48, 36, 24, 12],
  [0, 0, 0, 0, 0, -9, -2, 5, 0, -18, -4, 10, 0, -27, -6, 15, 0, 0, 0, 0, 12, 21, 14, 7, 24, 42, 28, 14, 36, 63, 42, 21],
  [0, 0, 0, 0, 0, -6, -12, -2, 0, -12, -24, -4, 0, -18, -36, -6, 0, 0, 0, 0, 8, 14, 20, 10, 16, 28, 40, 20, 24, 42, 60, 30],
  [0, 0, 0, 0, 0, -3, -6, -9, 0, -6, -12, -18, 0, -9, -18, -27, 0, 0, 0, 0, 4, 7, 10, 13, 8, 14, 20, 26, 12, 21, 30, 39]
]
def d2_headCovData_arr : Array ℚ :=
  (d2_headCovData_rows.flatten.map (fun z : ℤ => (z : ℚ) / 256)).toArray
def d2_headCovData : Matrix (Fin 32) (Fin 32) ℚ :=
  matOfRowsZ 256 d2_headCovData_rows

def d2_cert_0_basis_rows : List (List ℤ) := [
  [360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 360360, 336336, 312312, 0, 336336, 288288, 240240, 0, 312312, 240240, 168168, 0, 0, 0, 0, 288288, -72072, -48048, -24024, 192192, -144144, -96096, -48048, 96096, -216216, -144144, -72072],
  [0, 0, 0, 0, 0, 0, 360360, 334620, 0, -25740, 308880, 257400, 0, -51480, 257400, 180180, 0, 0, 0, 0, 308880, 308880, -51480, -25740, 205920, 231660, -102960, -51480, 102960, 154440, -154440, -77220],
  [0, 0, 0, 0, 0, 0, 0, 360360, 0, -27720, -55440, 277200, 0, -55440, -110880, 194040, 0, 0, 0, 0, 332640, 332640, 332640, -27720, 221760, 249480, 277200, -55440, 110880, 166320, 221760, -83160],
  [0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 330330, 300300, 0, 330330, 270270, 210210, 0, 0, 0, 0, -30030, -30030, -30030, -30030, 240240, -120120, -90090, -60060, 120120, -210210, -150150, -90090],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 327600, 0, -32760, 294840, 229320, 0, 0, 0, 0, -32760, -32760, -32760, -32760, 262080, 262080, -98280, -65520, 131040, 163800, -163800, -98280],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, -36036, -72072, 252252, 0, 0, 0, 0, -36036, -36036, -36036, -36036, 288288, 288288, 288288, -72072, 144144, 180180, 216216, -108108],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 320320, 280280, 0, 0, 0, 0, -40040, -40040, -40040, -40040, -80080, -80080, -80080, -80080, 160160, -200200, -160160, -120120],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 315315, 0, 0, 0, 0, -45045, -45045, -45045, -45045, -90090, -90090, -90090, -90090, 180180, 180180, -180180, -135135],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, -51480, -51480, -51480, -51480, -102960, -102960, -102960, -102960, 205920, 205920, 205920, -154440],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 360360, 360360, 360360, 300300, 300300, 300300, 300300, 240240, 240240, 240240, 240240],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 360360, 360360, 360360, 288288, 288288, 288288, 288288],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 360360, 360360, 360360],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360]
]
def d2_cert_0_basisT_rows : List (List ℤ) := [
  [360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 336336, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 312312, 334620, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 336336, -25740, -27720, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 288288, 308880, -55440, 0, 330330, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 240240, 257400, 277200, 0, 300300, 327600, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 312312, -51480, -55440, 0, 330330, -32760, -36036, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 240240, 257400, -110880, 0, 270270, 294840, -72072, 0, 320320, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 168168, 180180, 194040, 0, 210210, 229320, 252252, 0, 280280, 315315, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 288288, 308880, 332640, 0, -30030, -32760, -36036, 0, -40040, -45045, -51480, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -72072, 308880, 332640, 0, -30030, -32760, -36036, 0, -40040, -45045, -51480, 0, 0, 0, 0, 360360, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -48048, -51480, 332640, 0, -30030, -32760, -36036, 0, -40040, -45045, -51480, 0, 0, 0, 0, 360360, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -24024, -25740, -27720, 0, -30030, -32760, -36036, 0, -40040, -45045, -51480, 0, 0, 0, 0, 360360, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 192192, 205920, 221760, 0, 240240, 262080, 288288, 0, -80080, -90090, -102960, 0, 0, 0, 0, 300300, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -144144, 231660, 249480, 0, -120120, 262080, 288288, 0, -80080, -90090, -102960, 0, 0, 0, 0, 300300, 0, 0, 0, 360360, 360360, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -96096, -102960, 277200, 0, -90090, -98280, 288288, 0, -80080, -90090, -102960, 0, 0, 0, 0, 300300, 0, 0, 0, 360360, 0, 360360, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -48048, -51480, -55440, 0, -60060, -65520, -72072, 0, -80080, -90090, -102960, 0, 0, 0, 0, 300300, 0, 0, 0, 360360, 0, 0, 360360, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 96096, 102960, 110880, 0, 120120, 131040, 144144, 0, 160160, 180180, 205920, 0, 0, 0, 0, 240240, 0, 0, 0, 288288, 0, 0, 0, 360360, 0, 0, 0],
  [0, 0, 0, 0, 0, -216216, 154440, 166320, 0, -210210, 163800, 180180, 0, -200200, 180180, 205920, 0, 0, 0, 0, 240240, 0, 0, 0, 288288, 0, 0, 0, 360360, 360360, 0, 0],
  [0, 0, 0, 0, 0, -144144, -154440, 221760, 0, -150150, -163800, 216216, 0, -160160, -180180, 205920, 0, 0, 0, 0, 240240, 0, 0, 0, 288288, 0, 0, 0, 360360, 0, 360360, 0],
  [0, 0, 0, 0, 0, -72072, -77220, -83160, 0, -90090, -98280, -108108, 0, -120120, -135135, -154440, 0, 0, 0, 0, 240240, 0, 0, 0, 288288, 0, 0, 0, 360360, 0, 0, 360360]
]
def d2_cert_0_basis_arr : Array ℚ :=
  (d2_cert_0_basis_rows.flatten.map (fun z : ℤ => (z : ℚ) / 360360)).toArray
def d2_cert_0_basis : Matrix (Fin 32) (Fin 32) ℚ :=
  matOfRowsZ 360360 d2_cert_0_basis_rows

def d2_cert_0_basisInv_rows : List (List ℤ) := [
  [360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 360360, -336336, 0, 0, -360360, 330330, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 360360, -334620, 0, 0, -360360, 327600, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 360360, 0, 27720, 30030, -327600, 0, 0, 0, 0, 0, 0, 0, 0, -360360, 0, 0, 360360, 300300, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, -330330, 0, 0, -360360, 320320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, -327600, 0, 0, -360360, 315315, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 36036, 40040, -315315, 0, 0, 0, 0, 0, 0, 0, 0, -360360, 0, 0, 360360, 288288, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, -320320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, -315315, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 51480, 0, 0, 0, 60060, 0, 0, 0, -288288, 0, 0, 360360],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, -360360, -360360, -360360, -300300, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, -360360, -360360, -360360, -288288, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, -360360, -360360, -360360],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360]
]
def d2_cert_0_basisInvT_rows : List (List ℤ) := [
  [360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -336336, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -334620, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -360360, 0, 27720, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 330330, -360360, 30030, 0, -330330, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 327600, -327600, 0, 0, -327600, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -360360, 0, 36036, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 320320, -360360, 40040, 0, -320320, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 315315, -315315, 0, 0, -315315, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -360360, 0, 0, 0, 0, 0, 0, 0, 51480, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -360360, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -360360, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -360360, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 300300, 0, 0, 0, -360360, 0, 0, 0, 60060, 0, 0, 0, 0, -300300, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -360360, 360360, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -360360, 0, 360360, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -360360, 0, 0, 360360, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 288288, 0, 0, 0, -288288, 0, 0, 0, 0, 0, 0, 0, 0, -288288, 0, 0, 0, 360360, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -360360, 360360, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -360360, 0, 360360, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -360360, 0, 0, 360360]
]
def d2_cert_0_basisInv_arr : Array ℚ :=
  (d2_cert_0_basisInv_rows.flatten.map (fun z : ℤ => (z : ℚ) / 360360)).toArray
def d2_cert_0_basisInv : Matrix (Fin 32) (Fin 32) ℚ :=
  matOfRowsZ 360360 d2_cert_0_basisInv_rows

def d2_cert_0_diag_arr : Array ℚ := #[(0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (15:ℚ)/256, (7:ℚ)/120, (13:ℚ)/224, (0:ℚ), (3:ℚ)/52, (11:ℚ)/192, (5:ℚ)/88, (0:ℚ), (9:ℚ)/160, (1:ℚ)/18, (7:ℚ)/128, (0:ℚ), (0:ℚ), (0:ℚ), (0:ℚ), (3:ℚ)/56, (0:ℚ), (0:ℚ), (0:ℚ), (5:ℚ)/96, (0:ℚ), (0:ℚ), (0:ℚ), (1:ℚ)/20, (0:ℚ), (0:ℚ), (0:ℚ)]
def d2_cert_0_diag : Fin 32 → ℚ := fun i => d2_cert_0_diag_arr.getD i.val 0

def d2_cert_0_diag_intList : List ℤ := [0, 0, 0, 0, 0, 675675, 672672, 669240, 0, 665280, 660660, 655200, 0, 648648, 640640, 630630, 0, 0, 0, 0, 617760, 0, 0, 0, 600600, 0, 0, 0, 576576, 0, 0, 0]

theorem d2_cert_0_diag_eq_int (i : Fin 32) :
    d2_cert_0_diag i = (d2_cert_0_diag_intList.getD i.val 0 : ℚ) / 11531520 := by
  fin_cases i <;> norm_num [d2_cert_0_diag, d2_cert_0_diag_arr, d2_cert_0_diag_intList]

private def d2_cert_0_basisDiag_rows : List (List ℤ) :=
  List.zipWith (fun d row => row.map (· * d)) d2_cert_0_diag_intList d2_cert_0_basis_rows

private def d2_cert_0_basisDiagT_rows : List (List ℤ) :=
  (List.range 32).map (fun j => d2_cert_0_basisDiag_rows.map (fun r => r.getD j 0))

/-- Congruence: S = matMulDiag B D (= Bᵀ·diag(D)·B). -/
def d2_cert_0_congB : Bool := matEqB d2_headCovData (matMulDiag d2_cert_0_basis d2_cert_0_diag)
/-- Invertibility: B · Binv = I. -/
def d2_cert_0_inv1B : Bool := matEqB (matMul d2_cert_0_basis d2_cert_0_basisInv) (1 : Matrix (Fin 32) (Fin 32) ℚ)
/-- Invertibility: Binv · B = I. -/
def d2_cert_0_inv2B : Bool := matEqB (matMul d2_cert_0_basisInv d2_cert_0_basis) (1 : Matrix (Fin 32) (Fin 32) ℚ)

theorem d2_cert_0_cong :
    d2_headCovData = (d2_cert_0_basis)ᵀ * Matrix.diagonal (d2_cert_0_diag) * d2_cert_0_basis := by
  have hLenB : listAllLen 32 32 d2_cert_0_basis_rows = true := by decide
  have hLenBT : listAllLen 32 32 d2_cert_0_basisT_rows = true := by decide
  have hLenDT : listAllLen 32 32 d2_cert_0_basisDiagT_rows = true := by decide
  have hLenS : listAllLen 32 32 d2_headCovData_rows = true := by decide
  have hBT : checkTransposeZ 32 32 d2_cert_0_basis_rows d2_cert_0_basisT_rows = true := by decide
  have hDT : checkTransposeZ 32 32 d2_cert_0_basisDiag_rows d2_cert_0_basisDiagT_rows = true := by
    decide
  have hT_eq : (d2_cert_0_basis)ᵀ = matOfRowsZ 360360 d2_cert_0_basisT_rows := by
    ext i j
    simp only [Matrix.transpose_apply, d2_cert_0_basis, matOfRowsZ, Matrix.of_apply]
    rw [checkTransposeZ_sound hBT i j]
  have hDiag_eq : Matrix.diagonal (d2_cert_0_diag) * d2_cert_0_basis
      = matOfRowsZ (11531520 * 360360) d2_cert_0_basisDiag_rows := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, d2_cert_0_basis, matOfRowsZ, Matrix.of_apply]
    rw [Finset.sum_eq_single i (fun l _ hl => by rw [if_neg (Ne.symm hl), zero_mul])
      (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl]
    have hlenD : d2_cert_0_diag_intList.length = 32 := by decide
    have hlenB := listAllLen_length hLenB
    have hiDiag : i.val < d2_cert_0_basisDiag_rows.length := by
      unfold d2_cert_0_basisDiag_rows; simp [hlenD, hlenB]
    have hrowB : (d2_cert_0_basis_rows.getD i.val []).length = 32 := listAllLen_getD hLenB i
    have hcell : (d2_cert_0_basisDiag_rows.getD i.val []).getD j.val 0
        = (d2_cert_0_basis_rows.getD i.val []).getD j.val 0 * d2_cert_0_diag_intList.getD i.val 0 := by
      unfold d2_cert_0_basisDiag_rows
      have hlenBi : i.val < d2_cert_0_basis_rows.length := by rw [hlenB]; exact i.isLt
      have hlenDi : i.val < d2_cert_0_diag_intList.length := by rw [hlenD]; exact i.isLt
      have hjB' : j.val < (d2_cert_0_basis_rows.getD i.val []).length := by
        rw [hrowB]; exact j.isLt
      rw [list_zipWith_getD (fun d row => row.map (· * d))
          d2_cert_0_diag_intList d2_cert_0_basis_rows i.val 0 [] [] hlenDi hlenBi,
        list_map_getD (· * d2_cert_0_diag_intList.getD i.val 0)
          (d2_cert_0_basis_rows.getD i.val []) j.val 0 0 hjB']
    rw [hcell, d2_cert_0_diag_eq_int i]
    push_cast
    ring
  rw [Matrix.mul_assoc, hT_eq, hDiag_eq]
  exact (matOfRowsZ_mul_eq_scaled (n := 32) (k := 32) (m := 32)
    (DA := 360360) (DB := 11531520 * 360360) (DC := 256)
    (by norm_num) (by norm_num) (by norm_num)
    (sL := 1) (sR := 45045 * 360360 * 360360) (by decide) (by decide) (by norm_num)
    d2_cert_0_basisT_rows d2_cert_0_basisDiag_rows d2_cert_0_basisDiagT_rows d2_headCovData_rows
    hLenBT hLenDT hLenS hDT (by decide)).symm

theorem d2_cert_0_inv1 : d2_cert_0_basis * d2_cert_0_basisInv = (1 : Matrix (Fin 32) (Fin 32) ℚ) := by
  rw [← matOfRowsZ_idRowsZ 32]
  exact matOfRowsZ_mul_eq_scaled (n := 32) (k := 32) (m := 32)
    (DA := 360360) (DB := 360360) (DC := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (sL := 1) (sR := 360360 * 360360) (by decide) (by decide) (by norm_num)
    d2_cert_0_basis_rows d2_cert_0_basisInv_rows d2_cert_0_basisInvT_rows (idRowsZ 32)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem d2_cert_0_inv2 : d2_cert_0_basisInv * d2_cert_0_basis = (1 : Matrix (Fin 32) (Fin 32) ℚ) := by
  rw [← matOfRowsZ_idRowsZ 32]
  exact matOfRowsZ_mul_eq_scaled (n := 32) (k := 32) (m := 32)
    (DA := 360360) (DB := 360360) (DC := 1)
    (by norm_num) (by norm_num) (by norm_num)
    (sL := 1) (sR := 360360 * 360360) (by decide) (by decide) (by norm_num)
    d2_cert_0_basisInv_rows d2_cert_0_basis_rows d2_cert_0_basisT_rows (idRowsZ 32)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem d2_cert_0_congB_eq : d2_cert_0_congB = true :=
  matEqB_of_eq _ _ (by rw [matMulDiag_eq_mul]; exact d2_cert_0_cong)

theorem d2_cert_0_inv1B_eq : d2_cert_0_inv1B = true :=
  matEqB_of_eq _ _ (by rw [matMul_eq_mul]; exact d2_cert_0_inv1)

theorem d2_cert_0_inv2B_eq : d2_cert_0_inv2B = true :=
  matEqB_of_eq _ _ (by rw [matMul_eq_mul]; exact d2_cert_0_inv2)

/-! ## Cast ℚ → ℝ via `Matrix.map (algebraMap ℚ ℝ)` for the inertia corollaries. -/
noncomputable def MR : Matrix (Fin 32) (Fin 32) ℝ := d2_headCovData.map (algebraMap ℚ ℝ)
noncomputable def BR : Matrix (Fin 32) (Fin 32) ℝ := d2_cert_0_basis.map (algebraMap ℚ ℝ)
noncomputable def BinvR : Matrix (Fin 32) (Fin 32) ℝ := d2_cert_0_basisInv.map (algebraMap ℚ ℝ)
def dR : Fin 32 → ℝ := fun i => (d2_cert_0_diag i : ℝ)

theorem MR_cong : MR = BRᵀ * Matrix.diagonal dR * BR := by
  rw [MR, BR, d2_cert_0_cong, Matrix.map_mul, Matrix.map_mul,
      Matrix.transpose_map,
      Matrix.diagonal_map (RingHom.map_zero (algebraMap ℚ ℝ))]
  rfl

theorem BR_inv1 : BR * BinvR = 1 := by
  rw [BR, BinvR, ← Matrix.map_mul, d2_cert_0_inv1]
  exact Matrix.map_one _ (RingHom.map_zero (algebraMap ℚ ℝ)) (RingHom.map_one (algebraMap ℚ ℝ))

theorem BR_inv2 : BinvR * BR = 1 := by
  rw [BinvR, BR, ← Matrix.map_mul, d2_cert_0_inv2]
  exact Matrix.map_one _ (RingHom.map_zero (algebraMap ℚ ℝ)) (RingHom.map_one (algebraMap ℚ ℝ))

theorem pos_set_cast : {i : Fin 32 | 0 < dR i} = {i | 0 < d2_cert_0_diag i} := by
  ext i
  show 0 < (d2_cert_0_diag i : ℝ) ↔ 0 < d2_cert_0_diag i
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem neg_set_cast : {i : Fin 32 | dR i < 0} = {i | d2_cert_0_diag i < 0} := by
  ext i
  show (d2_cert_0_diag i : ℝ) < 0 ↔ d2_cert_0_diag i < 0
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-- `sigPos S = 12` — the 12 χ²₁ weights, kernel-verified over cleared integer pivots. -/
theorem sigPos_MR : sigPos MR.toQuadraticForm' = 12 := by
  rw [MR_cong, sigPos_of_congr BR BinvR dR BR_inv1 BR_inv2, pos_set_cast,
      Set.ncard_eq_toFinset_card']
  have hset : ({i : Fin 32 | 0 < d2_cert_0_diag i} : Set (Fin 32)).toFinset
      = Finset.univ.filter (fun i : Fin 32 => 0 < d2_cert_0_diag_intList.getD i.val 0) := by
    ext i
    simp only [Set.mem_toFinset, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [d2_cert_0_diag_eq_int i]
    constructor
    · intro h
      have hnum : (0 : ℚ) < (d2_cert_0_diag_intList.getD i.val 0 : ℚ) := by nlinarith
      exact_mod_cast hnum
    · intro h
      have hnum : (0 : ℚ) < (d2_cert_0_diag_intList.getD i.val 0 : ℚ) := by exact_mod_cast h
      linarith
  rw [hset]
  decide

theorem sigNeg_MR : sigNeg MR.toQuadraticForm' = 0 := by
  rw [MR_cong, sigNeg_of_congr BR BinvR dR BR_inv1 BR_inv2, neg_set_cast,
      Set.ncard_eq_toFinset_card']
  have hset : ({i : Fin 32 | d2_cert_0_diag i < 0} : Set (Fin 32)).toFinset
      = Finset.univ.filter (fun i : Fin 32 => d2_cert_0_diag_intList.getD i.val 0 < 0) := by
    ext i
    simp only [Set.mem_toFinset, Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [d2_cert_0_diag_eq_int i]
    constructor
    · intro h
      have hnum : (d2_cert_0_diag_intList.getD i.val 0 : ℚ) < 0 := by nlinarith
      exact_mod_cast hnum
    · intro h
      have hnum : (d2_cert_0_diag_intList.getD i.val 0 : ℚ) < 0 := by exact_mod_cast h
      linarith
  rw [hset]
  decide

/-! Nullity = 32 - sigPos - sigNeg = 20. -/
theorem d2_headCov_nullity :
    (32 : ℕ) - sigPos MR.toQuadraticForm' - sigNeg MR.toQuadraticForm' = 20 := by
  rw [sigPos_MR, sigNeg_MR]
