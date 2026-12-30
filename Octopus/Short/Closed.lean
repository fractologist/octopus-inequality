/-
Copyright (c) 2026 Joe P. Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe P. Chen
-/
import Octopus.Short.Rep
import Octopus.Short.Uniform

/-!
# The closed form of `2 K D - D²`

Summation of `Q_eq` over all legs gives the closed form of `2 K D - D²`. Consequences: the eigenvalues of `D` on a
vector `y` with `p y = 12 y` for `|W| = 4`, and the eigenvalues for equal weights on a joint eigenvector of
the sum of all transpositions and the Jucys-Murphy element.
-/

namespace Octopus.Short

open Finset

section closed

variable {W : Type*} [Fintype W] [DecidableEq W]
variable {R : Type*} [Ring R] [Algebra ℝ R] (φ : Equiv.Perm W →* R)

/-- The sum over ordered triples of distinct legs. Each set of three legs occurs six times. -/
noncomputable def sum3 (x : W) (w : W → ℝ) : R :=
  ∑ i ∈ univ.erase x, ∑ j ∈ univ.erase x, ∑ k ∈ univ.erase x, (w i * w j * w k) • P φ i j k x

/-- The sum over ordered quadruples of distinct legs. Each set of four legs occurs 24 times. -/
noncomputable def sum4 (x : W) (w : W → ℝ) : R :=
  ∑ i ∈ univ.erase x, ∑ j ∈ univ.erase x, ∑ k ∈ univ.erase x, ∑ l ∈ univ.erase x,
    (w i * w j * w k * w l) • P φ i j k l

/-- The fourfold sum of operators. -/
noncomputable def SS (s : Finset W) (w : W → ℝ) (F : W → W → W → W → R) : R :=
  ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, (w i * w j * w k * w l) • F i j k l

omit [Fintype W] [DecidableEq W] in
theorem SS_add (s : Finset W) (w : W → ℝ) (F G : W → W → W → W → R) :
    SS s w (fun i j k l => F i j k l + G i j k l) = SS s w F + SS s w G := by
  simp only [SS, smul_add, sum_add_distrib]

omit [Fintype W] [DecidableEq W] in
theorem SS_sub (s : Finset W) (w : W → ℝ) (F G : W → W → W → W → R) :
    SS s w (fun i j k l => F i j k l - G i j k l) = SS s w F - SS s w G := by
  simp only [SS, smul_sub, sum_sub_distrib]

omit [Fintype W] [DecidableEq W] in
theorem SS_swap12 (s : Finset W) (w : W → ℝ) (F : W → W → W → W → R) :
    SS s w (fun i j k l => F j i k l) = SS s w F := by
  unfold SS; rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => by rw [mul_comm (w j) (w i)]

omit [Fintype W] [DecidableEq W] in
theorem SS_swap23 (s : Finset W) (w : W → ℝ) (F : W → W → W → W → R) :
    SS s w (fun i j k l => F i k j l) = SS s w F := by
  unfold SS
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
    rw [mul_right_comm (w i)]

omit [Fintype W] [DecidableEq W] in
theorem SS_swap34 (s : Finset W) (w : W → ℝ) (F : W → W → W → W → R) :
    SS s w (fun i j k l => F i j l k) = SS s w F := by
  unfold SS
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [mul_right_comm (w i * w j)]

omit [Fintype W] [DecidableEq W] in
/-- A sum of products over two pairs of legs factors. -/
theorem SS_mul (s : Finset W) (w : W → ℝ) (f g : W → W → R) :
    SS s w (fun i j k l => f i j * g k l) =
      (∑ i ∈ s, ∑ j ∈ s, (w i * w j) • f i j) * ∑ k ∈ s, ∑ l ∈ s, (w k * w l) • g k l := by
  simp only [SS, sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [mul_sum]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
    rw [smul_mul_smul_comm, mul_assoc (w i * w j)]

theorem sum_cc (x : W) (w : W → ℝ) :
    ∑ i ∈ univ.erase x, ∑ j ∈ univ.erase x, (w i * w j) • ((cc i j : ℤ) : R) =
      algebraMap ℝ R (Kc x w) := by
  simp only [Kc, map_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [map_mul, map_intCast, Algebra.smul_def]

theorem SS_Q (x : W) (w : W → ℝ) : SS (univ.erase x) w (Q φ x) =
    (12 * Kc x w) • DR φ x w - (6 : ℝ) • (DR φ x w * DR φ x w) := by
  set s := (univ : Finset W).erase x with hs
  have hB : SS s w (B φ x) = (4 * Kc x w) • DR φ x w - (2 : ℝ) • (DR φ x w * DR φ x w) := by
    have h : B φ x = fun i j k l => ((cc i j : ℤ) : R) * d φ x k l + ((cc i j : ℤ) : R) * d φ x k l +
        (d φ x i j * ((cc k l : ℤ) : R) + d φ x i j * ((cc k l : ℤ) : R)) -
        (d φ x i j * d φ x k l + d φ x k l * d φ x i j) := by
      funext i j k l
      have hc : d φ x i j * ((cc k l : ℤ) : R) = ((cc k l : ℤ) : R) * d φ x i j :=
        (Int.cast_commute _ _).symm.eq
      rw [B, hc, two_mul, two_mul, add_smul, add_smul, zsmul_eq_mul, zsmul_eq_mul]
    have h2 : SS s w (fun i j k l => d φ x k l * d φ x i j) = DR φ x w * DR φ x w := by
      have h3 := SS_mul s w (d φ x) (d φ x)
      rw [← SS_swap23, ← SS_swap12, ← SS_swap34, ← SS_swap23] at h3
      exact h3
    rw [h, SS_sub, SS_add, SS_add, SS_add, SS_add, h2, SS_mul, SS_mul, SS_mul]
    have hD : ∑ i ∈ s, ∑ j ∈ s, (w i * w j) • d φ x i j = DR φ x w := rfl
    rw [sum_cc, hD, ← Algebra.commutes, ← Algebra.smul_def]
    module
  have h1 : SS s w (fun i j k l => B φ x i k j l) = SS s w (B φ x) := SS_swap23 s w (B φ x)
  have h2 : SS s w (fun i j k l => B φ x i l j k) = SS s w (B φ x) :=
    (SS_swap34 s w fun i j k l => B φ x i k j l).trans h1
  have h : Q φ x = fun i j k l => B φ x i j k l + B φ x i k j l + B φ x i l j k := rfl
  rw [h, SS_add, SS_add, h1, h2, hB]
  module

theorem SS_P (x : W) (w : W → ℝ) :
    SS (univ.erase x) w (fun i j k _ => P φ i j k x) = (∑ l ∈ univ.erase x, w l) • sum3 φ x w := by
  simp only [SS, sum3, smul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [← sum_smul, ← mul_sum, smul_smul, mul_comm]

/-- **The closed form.** In terms of sets of legs, it says
`2 K D - D² = 4 (C ∑_T w_T p (T ∪ {x}) - ∑_F w_F p F)`. -/
theorem closed_form (x : W) (w : W → ℝ) :
    (12 * Kc x w) • DR φ x w - (6 : ℝ) • (DR φ x w * DR φ x w) =
      (4 * ∑ l ∈ univ.erase x, w l) • sum3 φ x w - sum4 φ x w := by
  rw [← SS_Q]
  set s := (univ : Finset W).erase x with hs
  have h : SS s w (Q φ x) = SS s w (fun i j k l => P φ i j k x + P φ i j l x + P φ i k l x +
      P φ j k l x - P φ i j k l) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk =>
      sum_congr rfl fun l hl => ?_
    rw [Q_eq φ (mem_erase.1 hi).1 (mem_erase.1 hj).1 (mem_erase.1 hk).1 (mem_erase.1 hl).1]
  have h0 := SS_P φ x w
  have h1 : SS s w (fun i j _ l => P φ i j l x) = SS s w (fun i j k _ => P φ i j k x) :=
    SS_swap34 s w fun i j k _ => P φ i j k x
  have h2 : SS s w (fun i _ k l => P φ i k l x) = SS s w (fun i j k _ => P φ i j k x) :=
    (SS_swap23 s w fun i j _ l => P φ i j l x).trans h1
  have h3 : SS s w (fun _ j k l => P φ j k l x) = SS s w (fun i j k _ => P φ i j k x) :=
    (SS_swap12 s w fun i _ k l => P φ i k l x).trans h2
  have h4 : SS s w (P φ) = sum4 φ x w := rfl
  rw [h, SS_sub, SS_add, SS_add, SS_add, h1, h2, h3, h4, h0]
  module

/-- For four points `i, k, l, x`: `2 K D - D² = 4 C w_i w_k w_l p`. -/
theorem closed_form_four {x i k l : W} (w : W → ℝ) (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l)
    (h : univ.erase x = {i, k, l}) :
    (2 * Kc x w) • DR φ x w - DR φ x w * DR φ x w =
      (4 * (w i + w k + w l) * (w i * w k * w l)) • p φ i k l x := by
  have mem : ∀ {a}, a ∈ ({i, k, l} : Finset W) → a ≠ x := fun {a} ha => by
    rw [← h] at ha; exact (mem_erase.1 ha).1
  have hi := mem (a := i) (by simp)
  have hk := mem (a := k) (by simp)
  have hl := mem (a := l) (by simp)
  have hs : ∀ f : W → R, ∑ a ∈ ({i, k, l} : Finset W), f a = f i + (f k + f l) := fun f => by
    rw [sum_insert (by simp [hik, hil]), sum_insert (by simp [hkl]), sum_singleton]
  have hC : ∑ a ∈ ({i, k, l} : Finset W), w a = w i + (w k + w l) := by
    rw [sum_insert (by simp [hik, hil]), sum_insert (by simp [hkl]), sum_singleton]
  have c := closed_form φ x w
  have h4 : sum4 φ x w = 0 := by
    rw [sum4, h]
    simp only [hs, P_self12, P_self13, P_self14, P_self23, P_self24, P_self34, smul_zero, add_zero]
  have h3 : sum3 φ x w = (6 * (w i * w k * w l)) • p φ i k l x := by
    rw [sum3, h, ← P_of_ne φ hik hil hi hkl hk hl]
    simp only [hs, P_self12, P_self13, P_self23, smul_zero, add_zero, zero_add]
    have e1 : P φ i l k x = P φ i k l x := P_swap23 φ i k l x
    have e2 : P φ k i l x = P φ i k l x := P_swap12 φ i k l x
    have e3 : P φ k l i x = P φ i k l x := (P_swap23 φ k i l x).trans e2
    have e4 : P φ l i k x = P φ i k l x := (P_swap12 φ i l k x).trans e1
    have e5 : P φ l k i x = P φ i k l x := (P_swap23 φ l i k x).trans e4
    rw [e1, e2, e3, e4, e5]
    module
  rw [h4, h3, h, hC, sub_zero] at c
  have c2 := congrArg (fun A => ((6 : ℝ)⁻¹) • A) c
  simp only [smul_sub, smul_smul] at c2
  convert c2 using 1
  · congr 1
    · congr 1; ring
    · norm_num
  · congr 1; ring

end closed

section vectors

variable {W : Type*} [Fintype W] [DecidableEq W]
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : Equiv.Perm W →* Module.End ℝ V)

/-- Four points: on a vector with `p y = 12 y`, that is, in the part of type `(2, 2)`, an eigenvalue `a`
of `D` satisfies `a² - 2 K a + 48 C w_i w_k w_l = 0`. -/
theorem eigenvalue_two_two {x i k l : W} (w : W → ℝ) (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l)
    (h : univ.erase x = {i, k, l}) {y : V} (hy : y ≠ 0) (hp : p φ i k l x y = (12 : ℝ) • y) {a : ℝ}
    (ha : DR φ x w y = a • y) :
    a ^ 2 - 2 * Kc x w * a + 48 * (w i + w k + w l) * (w i * w k * w l) = 0 := by
  have c := LinearMap.congr_fun (closed_form_four φ w hik hil hkl h) y
  change (2 * Kc x w) • DR φ x w y - DR φ x w (DR φ x w y) =
    (4 * (w i + w k + w l) * (w i * w k * w l)) • p φ i k l x y at c
  rw [ha, map_smul, ha, hp] at c
  have c2 : (a ^ 2 - 2 * Kc x w * a + 48 * (w i + w k + w l) * (w i * w k * w l)) • y = 0 := by
    have : (a ^ 2 - 2 * Kc x w * a + 48 * (w i + w k + w l) * (w i * w k * w l)) • y =
        (4 * (w i + w k + w l) * (w i * w k * w l)) • (12 : ℝ) • y -
          ((2 * Kc x w) • a • y - a • a • y) := by module
    rw [this, ← c, sub_self]
  exact (smul_eq_zero.1 c2).resolve_right hy

/-- Equal weights: if the sum of all transpositions acts on `y` by `t`, and the Jucys-Murphy element of
the center acts by `c`, then `D y = (n (n - 1) + 2 t - 2 n c) y`. The sum over ordered pairs is `2 t`. -/
theorem DR_one_eigenvector (x : W) {y : V} {t c : ℝ}
    (ht : (∑ a, ∑ b ∈ univ.erase a, τ φ a b) y = (2 * t) • y)
    (hc : (∑ i ∈ univ.erase x, τ φ i x) y = c • y) :
    DR φ x (fun _ => 1) y =
      ((Fintype.card W : ℝ) * ((Fintype.card W : ℝ) - 1) + 2 * t - 2 * (Fintype.card W : ℝ) * c) • y := by
  rw [DR_one, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, ht,
    hc, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
  change _ • y + _ - _ = _
  push_cast
  module

end vectors

/-- For positive weights, equality forces `p` to vanish on every four-point set of legs, too. -/
theorem p_legs_eq_zero {W : Type*} [Fintype W] [DecidableEq W] (x : W) (c : W → ℝ) (f : Fn W)
    (hc : ∀ y, 0 < c y) (h : ip (Dop x c f) (Dop x c f) = 2 * (Kc x c * ip f (Dop x c f)))
    {i j k l : W} (hi : i ≠ x) (hj : j ≠ x) (hk : k ≠ x) (hl : l ≠ x) (hij : i ≠ j) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) : p rho i j k l f = 0 := by
  have h1 := (normSq_Dop_eq_iff x c f hc).1 h
  have h0 : ip f (0 : Fn W) = 0 := by simp [ip]
  have hQ := Q_nonneg hi hj hk hl f
  rw [Q_distinct rho hi hj hk hl hij hik hil hjk hjl hkl, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
    h1 i j k hi hj hk hij hik hjk, h1 i j l hi hj hl hij hil hjl, h1 i k l hi hk hl hik hil hkl,
    h1 j k l hj hk hl hjk hjl hkl, add_zero, add_zero, add_zero, ip_sub_right, h0] at hQ
  have h2 := p_nonneg hij hik hil hjk hjl hkl f
  exact p_apply_eq_zero hij hik hil hjk hjl hkl (by linarith)

end Octopus.Short
