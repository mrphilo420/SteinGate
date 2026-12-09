/-
Copyright (c) 2026 Marco Mandap, PhD. All rights reserved.
Released under the MIT license.

# The Classical Cramér–von Mises Spectrum: Brownian-Bridge Eigenpairs

**Main result.** *For every $j \ge 1$ and $t \in [0,1]$:*
$$\int_0^1 (\min(s, t) - s t) \cdot \sin(j \pi s)\, ds = \frac{1}{\pi^2 j^2}
\sin(j \pi t).$$
*i.e. $\sqrt{2} \sin(j \pi \cdot)$ is an eigenfunction of the Brownian-bridge
covariance kernel $K(s, t) = \min(s, t) - s t$ on $[0, 1]$, with eigenvalue
$\lambda_j = 1/(\pi^2 j^2)$.* This grounds the *classical* (uniform-weight) CvM
statistic, complementing the optimal-normal weight's model sequence
$\lambda_j = 1/j$ in `SteinGate.Eigenvalues`.

**Keystones.**
- `integral_id_mul_sin` / `integral_sin_mul` — closed forms for
  $\int s \sin(a s)\, ds$ and $\int \sin(a s)\, ds$ via explicit antiderivatives.
- `brownianBridge_eigen_eq` — the eigenpair identity, the heart of the file.

**Reference.** G. R. Shorack and J. A. Wellner (1986), *Empirical Processes with
Applications to Statistics*, SIAM, Chapter 5 (Brownian-bridge spectrum); J. Durbin
(1973), *Distribution Theory for Tests Based on the Sample Distribution Function*,
SIAM (Durbin–Knott components).
-/
import Mathlib

namespace SteinGate

open Real intervalIntegral

/-- Antiderivative check: `d/ds [sin(as)/a² − s·cos(as)/a] = s·sin(as)`. -/
private lemma hasDerivAt_F1 {a : ℝ} (ha : a ≠ 0) (s : ℝ) :
    HasDerivAt (fun x => sin (a * x) / a ^ 2 - x * cos (a * x) / a)
      (s * sin (a * s)) s := by
  have hlin : HasDerivAt (fun x : ℝ => a * x) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  have h1 : HasDerivAt (fun x => sin (a * x)) (cos (a * s) * a) s :=
    (Real.hasDerivAt_sin (a * s)).comp s hlin
  have h2 : HasDerivAt (fun x => cos (a * x)) (-sin (a * s) * a) s :=
    (Real.hasDerivAt_cos (a * s)).comp s hlin
  have h3 : HasDerivAt (fun x => x * cos (a * x))
      (1 * cos (a * s) + s * (-sin (a * s) * a)) s :=
    (hasDerivAt_id s).mul h2
  have h := (h1.div_const (a ^ 2)).sub (h3.div_const a)
  convert h using 1 <;> first | rfl | (field_simp; ring)

/-- Antiderivative check: `d/ds [−cos(as)/a] = sin(as)`. -/
private lemma hasDerivAt_F2 {a : ℝ} (ha : a ≠ 0) (s : ℝ) :
    HasDerivAt (fun x => -(cos (a * x) / a)) (sin (a * s)) s := by
  have hlin : HasDerivAt (fun x : ℝ => a * x) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  have h2 : HasDerivAt (fun x => cos (a * x)) (-sin (a * s) * a) s :=
    (Real.hasDerivAt_cos (a * s)).comp s hlin
  have h := (h2.div_const a).neg
  convert h using 1 <;> first | rfl | field_simp

/--
**Closed form for $\int_u^v s \sin(a s)\, ds$.** *For $a \ne 0$ and
$u, v \in \mathbb{R}$,*
$$\int_u^v s \sin(a s)\, ds = \left(\frac{\sin(a v)}{a^2} - \frac{v \cos(a v)}{a}\right)
- \left(\frac{\sin(a u)}{a^2} - \frac{u \cos(a u)}{a}\right).$$
*Derived from the antiderivative $\frac{\sin(a s)}{a^2} - \frac{s \cos(a s)}{a}$
(checked in the private `hasDerivAt_F1`).*
-/
lemma integral_id_mul_sin {a : ℝ} (ha : a ≠ 0) (u v : ℝ) :
    ∫ s in u..v, s * sin (a * s) =
      (sin (a * v) / a ^ 2 - v * cos (a * v) / a) -
      (sin (a * u) / a ^ 2 - u * cos (a * u) / a) := by
  apply integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_F1 ha s)
  exact (continuous_id.mul (Real.continuous_sin.comp
    (continuous_const.mul continuous_id))).intervalIntegrable u v

/--
**Closed form for $\int_u^v \sin(a s)\, ds$.** *For $a \ne 0$ and
$u, v \in \mathbb{R}$,*
$$\int_u^v \sin(a s)\, ds = -\frac{\cos(a v)}{a} - \left(-\frac{\cos(a u)}{a}\right).$$
*Derived from the antiderivative $-\frac{\cos(a s)}{a}$ (checked in the private
`hasDerivAt_F2`).*
-/
lemma integral_sin_mul {a : ℝ} (ha : a ≠ 0) (u v : ℝ) :
    ∫ s in u..v, sin (a * s) =
      -(cos (a * v) / a) - -(cos (a * u) / a) := by
  apply integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_F2 ha s)
  exact (Real.continuous_sin.comp
    (continuous_const.mul continuous_id)).intervalIntegrable u v

/--
**The classical CvM eigenpair identity** (Shorack–Wellner Ch. 5, Durbin–Knott). *For
every $j \ge 1$ and $t \in [0, 1]$:*
$$\int_0^1 (\min(s, t) - s t) \cdot \sin(j \pi s)\, ds = \frac{1}{\pi^2 j^2}
\sin(j \pi t).$$
*i.e. $\sqrt{2} \sin(j \pi \cdot)$ is an eigenfunction of the Brownian-bridge kernel
with eigenvalue $1/(\pi^2 j^2)$.* Proof: split the integral at $t$ (using
$\min(s, t) = s \cdot \mathbf{1}_{[0, t]}(s) + t \cdot \mathbf{1}_{(t, 1]}(s)$), apply
the closed-form antiderivatives from `integral_id_mul_sin` and `integral_sin_mul`, and
simplify using the boundary evaluations $\sin(j \pi) = 0$, $\sin 0 = 0$, $\cos 0 = 1$.
-/
theorem brownianBridge_eigen_eq (j : ℕ) (hj : 1 ≤ j) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, (min s t - s * t) * sin ((j : ℝ) * π * s) =
      1 / (π ^ 2 * (j : ℝ) ^ 2) * sin ((j : ℝ) * π * t) := by
  obtain ⟨ht0, ht1⟩ := ht
  set a : ℝ := (j : ℝ) * π with ha_def
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha : a ≠ 0 := mul_ne_zero hj0 Real.pi_ne_zero
  -- the integrand is continuous, so both halves are interval-integrable
  have hcont : Continuous fun s => (min s t - s * t) * sin (a * s) := by
    fun_prop
  -- split the integral at t
  have hsplit :
      (∫ s in (0:ℝ)..t, (min s t - s * t) * sin (a * s)) +
        (∫ s in t..1, (min s t - s * t) * sin (a * s)) =
      ∫ s in (0:ℝ)..1, (min s t - s * t) * sin (a * s) :=
    integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t 1)
  -- left piece: on [0,t], min s t = s
  have hleft : (∫ s in (0:ℝ)..t, (min s t - s * t) * sin (a * s)) =
      (1 - t) * ∫ s in (0:ℝ)..t, s * sin (a * s) := by
    rw [← integral_const_mul]
    apply integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht0] at hs
    have : min s t = s := min_eq_left hs.2
    dsimp only
    rw [this]; ring
  -- right piece: on [t,1], min s t = t
  have hright : (∫ s in t..1, (min s t - s * t) * sin (a * s)) =
      t * (∫ s in t..1, sin (a * s)) -
        t * ∫ s in t..1, s * sin (a * s) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub]
    · apply integral_congr
      intro s hs
      rw [Set.uIcc_of_le ht1] at hs
      have : min s t = t := min_eq_right hs.1
      dsimp only
      rw [this]; ring
    · exact ((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).const_mul t).intervalIntegrable t 1
    · exact ((continuous_id.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).const_mul t).intervalIntegrable t 1
  -- assemble and evaluate the closed forms
  rw [← hsplit, hleft, hright, integral_id_mul_sin ha, integral_id_mul_sin ha,
    integral_sin_mul ha]
  -- boundary simplifications: sin(a·1) = sin(jπ) = 0, sin 0 = 0, cos 0 = 1
  have hsin1 : sin (a * 1) = 0 := by
    rw [mul_one, ha_def, Real.sin_nat_mul_pi]
  have hsin0 : sin (a * 0) = 0 := by rw [mul_zero, Real.sin_zero]
  have hcos0 : cos (a * 0) = 1 := by rw [mul_zero, Real.cos_zero]
  rw [hsin1, hsin0, hcos0]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have ha2 : a ^ 2 = (j : ℝ) ^ 2 * π ^ 2 := by rw [ha_def]; ring
  field_simp [ha2]
  ring

end SteinGate
