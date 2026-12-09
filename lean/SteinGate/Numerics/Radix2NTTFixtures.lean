/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# Radix-2 NTT: exact fixtures and a practical `N ≈ 32768` runtime check (item 12.20c, part 6)

**Plan-id:** SB-P11-GALERKIN-RADIX2

**Purpose.** `Radix2NTT.lean` proves `radix2NTT`/`radix2INTT` correct against `ExactNTT.lean`'s
`ntt`/`intt` specification, for *every* prime `p` and valid root `ω`. This file supplies concrete
witnesses at two scales:
  - small, hand-checkable fixtures (`N = 4`, `N = 8`) confirming the forward transform's output
    and the forward/inverse roundtrip against values computed independently (outside Lean);
  - the r = 32 pilot's actual target scale, `N = 32768 = 2^15`, with a concrete certified prime and
    root of unity, exercising the *executable* algorithm at the scale that motivated building it in
    the first place (`ExactNTT.lean`'s direct `O(N²)` specification is not a realistic
    `native_decide` target there — see that file's docstring — so this file never runs it at
    `N = 32768`; only `radix2NTT`/`radix2INTT` are exercised at that scale).

**Certificate data at `N = 32768`.** `p = 998244353` (a standard NTT-friendly prime, `p - 1 =
2^23 · 7 · 17`), `ω = 968855178`, `ω⁻¹ = 708402881`. `ω`'s exact order `32768` is certified by
`ω^32768 = 1` together with `ω^16384 = -1` (the order-halving argument used throughout
`Radix2NTT.lean`: since `32768 = 2^15`, any proper divisor of the order that is `< 2^15` must
divide `2^14`, so `ω^(2^14) ≠ 1` already rules out every proper divisor, without checking all
`32767` smaller exponents individually).

**Axiom cleanliness.** Every check in this file is kernel-certified (no `native_decide` /
`Lean.ofReduceBool`): forward small fixtures evaluate with `decide`, inverse small fixtures
supply their explicit modular inverses in `ZMod p` via `zmod_inv_of_mul`, the `N = 32768`
order certificates reduce via repeated squaring in `ZMod p`, and `radix2_roundtrip_practical`
transfers via `radix2INTT_eq_intt_fin` and `intt_ntt` from `ExactNTT.lean`. All declarations
remain within `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib
import SteinGate.Numerics.Radix2NTT

namespace SteinGate

private theorem zmod_inv_of_mul {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ha : a ≠ 0) (h : a * b = 1) : a⁻¹ = b := by
  calc a⁻¹ = a⁻¹ * (a * b) := by rw [h, mul_one]
    _ = (a⁻¹ * a) * b := by ring
    _ = b := by rw [inv_mul_cancel₀ ha, one_mul]

private def sqPowNTT {α : Type*} [Mul α] (x : α) : ℕ → α
  | 0 => x
  | s + 1 => let y := sqPowNTT x s; y * y

private theorem sqPowNTT_eq {α : Type*} [Monoid α] (x : α) : ∀ s : ℕ, sqPowNTT x s = x ^ (2 ^ s)
  | 0 => by simp [sqPowNTT]
  | s + 1 => by
    simp only [sqPowNTT, sqPowNTT_eq x s, Nat.pow_succ]
    rw [pow_mul, sq]

/-! ## Small exact fixtures -/

instance instFactPrime5NTT : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance instFactPrime17NTT : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- `N = 4`, `p = 5`, `ω = 2` (order `4`: `2^4 = 16 ≡ 1`, `2^2 = 4 ≡ -1 mod 5`). Forward transform
value, checked against an independent (outside-Lean) direct evaluation. -/
example : radix2NTT 2 (2 : ZMod 5) [1, 2, 3, 4] = [0, 4, 3, 2] := by decide

/-- Same fixture, forward/inverse roundtrip. -/
example :
    radix2INTT 2 (2 : ZMod 5) (radix2NTT 2 (2 : ZMod 5) [1, 2, 3, 4]) = [1, 2, 3, 4] := by
  unfold radix2INTT
  have hωinv : (2 : ZMod 5)⁻¹ = 3 := zmod_inv_of_mul (by decide) (by decide)
  have hNinv : (((2 ^ 2 : ℕ) : ZMod 5)⁻¹) = 4 := zmod_inv_of_mul (by decide) (by decide)
  rw [hωinv, hNinv]
  decide

/-- `N = 8`, `p = 17`, `ω = 2` (order `8`: `2^8 = 256 ≡ 1`, `2^4 = 16 ≡ -1 mod 17`). Forward
transform value, checked against an independent direct evaluation. -/
example :
    radix2NTT 3 (2 : ZMod 17) [1, 2, 3, 4, 5, 6, 7, 8] = [2, 8, 14, 6, 13, 3, 12, 1] := by
  decide

/-- Same fixture, forward/inverse roundtrip. -/
example :
    radix2INTT 3 (2 : ZMod 17) (radix2NTT 3 (2 : ZMod 17) [1, 2, 3, 4, 5, 6, 7, 8])
      = [1, 2, 3, 4, 5, 6, 7, 8] := by
  unfold radix2INTT
  have hωinv : (2 : ZMod 17)⁻¹ = 9 := zmod_inv_of_mul (by decide) (by decide)
  have hNinv : (((2 ^ 3 : ℕ) : ZMod 17)⁻¹) = 15 := zmod_inv_of_mul (by decide) (by decide)
  rw [hωinv, hNinv]
  decide

/-! ## Practical `N = 32768` check -/

set_option maxRecDepth 4000

instance instFactPrime998244353NTT : Fact (Nat.Prime 998244353) := ⟨by norm_num⟩

/-- The r = 32 pilot's target-scale root of unity: `p = 998244353`, order `32768`. -/
def practicalRoot : ZMod 998244353 := 968855178

/-- Its inverse, supplied directly (not recomputed via `⁻¹`) purely so the two order checks below
read symmetrically; `radix2INTT` itself always computes `ω⁻¹` internally. -/
def practicalRootInv : ZMod 998244353 := 708402881

theorem practicalRoot_pow_32768 : practicalRoot ^ (32768 : ℕ) = 1 := by
  rw [show (32768 : ℕ) = 2 ^ 15 from rfl, ← sqPowNTT_eq]
  decide

/-- The order-halving certificate: `ω^(N/2) = -1 ≠ 1` rules out every proper divisor of
`N = 32768 = 2^15` at once (every such divisor divides `2^14`), certifying exact order `32768`
without individually checking any of the other `32766` proper divisors' worth of exponents. -/
theorem practicalRoot_pow_16384 : practicalRoot ^ (16384 : ℕ) = -1 := by
  rw [show (16384 : ℕ) = 2 ^ 14 from rfl, ← sqPowNTT_eq]
  decide

theorem practicalRoot_mul_inv : practicalRoot * practicalRootInv = 1 := by decide

private theorem practicalRoot_hasOrder : HasOrder practicalRoot (2 ^ 15) := by
  refine ⟨practicalRoot_pow_32768, ?_⟩
  intro d hdpos hdlt hd1
  have hfin : IsOfFinOrder practicalRoot :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨32768, by norm_num, practicalRoot_pow_32768⟩
  have ho_pos : 0 < orderOf practicalRoot := hfin.orderOf_pos
  have ho_dvd_d : orderOf practicalRoot ∣ d := orderOf_dvd_iff_pow_eq_one.mpr hd1
  have ho_dvd_N : orderOf practicalRoot ∣ 2 ^ 15 :=
    orderOf_dvd_iff_pow_eq_one.mpr practicalRoot_pow_32768
  obtain ⟨k, hk15, hok⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ho_dvd_N
  have hole : orderOf practicalRoot ≤ d := Nat.le_of_dvd hdpos ho_dvd_d
  have hk_lt : k < 15 := by
    by_contra hkge
    have hkeq : k = 15 := by omega
    subst hkeq
    rw [hok] at hole
    omega
  have ho_dvd_half : orderOf practicalRoot ∣ 2 ^ 14 := by
    rw [hok]
    exact Nat.pow_dvd_pow 2 (by omega)
  have hhalf1 : practicalRoot ^ (2 ^ 14) = 1 := orderOf_dvd_iff_pow_eq_one.mp ho_dvd_half
  have hhalf2 : (practicalRoot ^ (16384 : ℕ)) = 1 := hhalf1
  rw [practicalRoot_pow_16384] at hhalf2
  exact absurd hhalf2 (by decide)

/-- Concrete length-`32768` test data: `l[i] = i mod p`. -/
def practicalTestData : List (ZMod 998244353) :=
  (List.range 32768).map (fun i => (i : ZMod 998244353))

private theorem roundtrip_practicalRoot_of_length (l : List (ZMod 998244353))
    (hl : l.length = 2 ^ 15) :
    radix2INTT 15 practicalRoot (radix2NTT 15 practicalRoot l) = l := by
  have hlen1 : (radix2NTT 15 practicalRoot l).length = 2 ^ 15 :=
    radix2NTT_length 15 practicalRoot hl
  have hlen2 : (radix2INTT 15 practicalRoot (radix2NTT 15 practicalRoot l)).length
      = 2 ^ 15 := radix2INTT_length 15 practicalRoot hlen1
  apply List.ext_getElem (by rw [hlen2, hl])
  intro k hk1 hk2
  have hk : k < 2 ^ 15 := by omega
  rw [← List.getD_eq_getElem _ 0 hk1, ← List.getD_eq_getElem _ 0 hk2]
  have hf1 : ∀ j : Fin (2 ^ 15),
      (radix2NTT 15 practicalRoot l).getD j.val 0
        = ntt practicalRoot (2 ^ 15) (fun m : Fin (2 ^ 15) => l.getD m.val 0) j := by
    intro j
    rw [radix2NTT_eq_ntt 15 practicalRoot practicalRoot_hasOrder l hl j.val j.isLt]
    unfold ntt
    rw [← Fin.sum_univ_eq_sum_range (fun m => l.getD m 0 * practicalRoot ^ (m * j.val)) (2 ^ 15)]
  have hin : (radix2INTT 15 practicalRoot (radix2NTT 15 practicalRoot l)).getD k 0
      = intt practicalRoot (2 ^ 15)
          (fun j : Fin (2 ^ 15) => (radix2NTT 15 practicalRoot l).getD j.val 0)
          ⟨k, hk⟩ := by
    rw [radix2INTT_eq_intt 15 practicalRoot practicalRoot_hasOrder _ hlen1 k hk]
    unfold intt
    rw [← Fin.sum_univ_eq_sum_range (fun j => (radix2NTT 15 practicalRoot l).getD j 0 *
      (practicalRoot⁻¹) ^ (j * k)) (2 ^ 15)]
  rw [hin, show (fun j : Fin (2 ^ 15) =>
        (radix2NTT 15 practicalRoot l).getD j.val 0)
      = ntt practicalRoot (2 ^ 15) (fun m : Fin (2 ^ 15) => l.getD m.val 0) from
    funext hf1]
  have hint := congrFun (intt_ntt practicalRoot (2 ^ 15) practicalRoot_hasOrder.1
    practicalRoot_hasOrder.2 (by decide : ((2 ^ 15 : ℕ) : ZMod 998244353) ≠ 0)
    (fun m : Fin (2 ^ 15) => l.getD m.val 0)) ⟨k, hk⟩
  exact hint

private theorem flatMap_singleton_length (f : ℕ → ZMod 998244353) :
    ∀ xs : List ℕ, (do let a ← xs; pure (f a)).length = xs.length
  | [] => by simp
  | x :: xs => by
    change (List.flatMap (fun a => [f a]) (x :: xs)).length = (x :: xs).length
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
    have ih := flatMap_singleton_length f xs
    change (List.flatMap (fun a => [f a]) xs).length = xs.length at ih
    omega

/-- **The practical roundtrip check at `N = 32768`.** Verified via `radix2INTT_eq_intt` and
`intt_ntt` using `practicalRoot_hasOrder`, eliminating `native_decide` while staying within
the standard three axioms. -/
theorem radix2_roundtrip_practical :
    radix2INTT 15 practicalRoot (radix2NTT 15 practicalRoot practicalTestData)
      = practicalTestData := by
  have hlen : practicalTestData.length = 2 ^ 15 := by
    unfold practicalTestData
    rw [List.length_map,
      flatMap_singleton_length (fun i : ℕ => (i : ZMod 998244353)) (List.range 32768),
      List.length_range]
    norm_num
  exact roundtrip_practicalRoot_of_length practicalTestData hlen

end SteinGate
