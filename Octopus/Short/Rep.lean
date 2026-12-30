/-
Copyright (c) 2026 Joe P. Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe P. Chen
-/
import Octopus.Short.Equality
import Mathlib.LinearAlgebra.Trace
import Mathlib.GroupTheory.Perm.Sign

/-!
# The operator `D` in an arbitrary representation

`DR φ x w = ∑ w_i w_j d_{ij}` in an `ℝ`-algebra with a homomorphism `φ` from the permutations of `W`.

* `DR_one`: for weights `1`, `D = n (n - 1) + ∑_{a ≠ b} (a b) - 2 n X` with `X = ∑_{i ≠ x} (i x)`.
* `trace_DR`: the trace of `D` is `K (dim V - χ)`, where `χ` is the character at a transposition.
* `Dop_coef`: `D` acts on the function `σ ↦ ℓ (φ σ y)` through `y`.
* `compare`: the quadratic form of `2 K D - D²` is at least `m⁴` times the one for weights `1`, if all
  weights are at least `m`.
-/

namespace Octopus.Short

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

section algebra

variable {R : Type*} [Ring R] [Algebra ℝ R] (φ : Equiv.Perm W →* R)

/-- `∑ w_i w_j d_{ij}` -/
noncomputable def DR (x : W) (w : W → ℝ) : R :=
  ∑ i ∈ univ.erase x, ∑ j ∈ univ.erase x, (w i * w j) • d φ x i j

omit [Algebra ℝ R] in
/-- For weights `1`, `D` is a combination of the sum of all transpositions and the Jucys-Murphy
element of the center. The sum over ordered pairs `a ≠ b` counts each transposition twice. -/
theorem sum_d (x : W) : ∑ i ∈ univ.erase x, ∑ j ∈ univ.erase x, d φ x i j =
    ((Fintype.card W : ℤ) * ((Fintype.card W : ℤ) - 1)) • (1 : R) +
      ∑ a, ∑ b ∈ univ.erase a, τ φ a b -
      (2 * (Fintype.card W : ℤ)) • ∑ i ∈ univ.erase x, τ φ i x := by
  set s := (univ : Finset W).erase x with hs
  set X := ∑ i ∈ s, τ φ i x with hX
  have hcard : (s.card : ℤ) = (Fintype.card W : ℤ) - 1 := by
    have h := card_erase_add_one (mem_univ x)
    rw [card_univ] at h
    rw [hs]; omega
  -- the sum over all pairs of legs
  have hall : ∀ a : W, ∑ b ∈ univ.erase a, τ φ a b = ∑ b, τ φ a b - 1 := fun a => by
    rw [← add_sum_erase univ _ (mem_univ a), τ_self]; abel
  have hrow : ∀ a : W, ∑ b, τ φ a b = τ φ a x + ∑ b ∈ s, τ φ a b := fun a =>
    (add_sum_erase univ _ (mem_univ x)).symm
  have hx : ∑ b ∈ s, τ φ x b = X := sum_congr rfl fun b _ => τ_comm φ x b
  have hT : ∑ a, ∑ b ∈ univ.erase a, τ φ a b =
      (2 : ℤ) • X + (1 : R) + ∑ i ∈ s, ∑ j ∈ s, τ φ i j - (Fintype.card W : ℤ) • (1 : R) := by
    simp only [hall, sum_sub_distrib, hrow, sum_add_distrib]
    rw [← add_sum_erase univ (fun a => τ φ a x) (mem_univ x),
      ← add_sum_erase univ (fun a => ∑ b ∈ s, τ φ a b) (mem_univ x), hx, τ_self, sum_const, card_univ,
      ← natCast_zsmul]
    abel
  have hD : ∑ i ∈ s, ∑ j ∈ s, d φ x i j =
      ((s.card : ℤ) * (s.card : ℤ)) • (1 : R) - (2 * (s.card : ℤ)) • X + ∑ i ∈ s, ∑ j ∈ s, τ φ i j := by
    simp only [d, sum_add_distrib, sum_sub_distrib, sum_const, ← natCast_zsmul, ← smul_sum, ← hX]
    module
  rw [hD, hT, hcard]
  module

theorem DR_one (x : W) : DR φ x (fun _ => 1) =
    ((Fintype.card W : ℤ) * ((Fintype.card W : ℤ) - 1)) • (1 : R) +
      ∑ a, ∑ b ∈ univ.erase a, τ φ a b -
      (2 * (Fintype.card W : ℤ)) • ∑ i ∈ univ.erase x, τ φ i x := by
  rw [← sum_d]
  simp only [DR, mul_one, one_smul]

end algebra

section module

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (φ : Equiv.Perm W →* Module.End ℝ V)

omit [Fintype W] in
/-- All transpositions have the same trace. -/
theorem trace_τ {a b i j : W} (hab : a ≠ b) (hij : i ≠ j) :
    LinearMap.trace ℝ V (τ φ i j) = LinearMap.trace ℝ V (τ φ a b) := by
  obtain ⟨g, hg⟩ := isConj_iff.1 (Equiv.Perm.isConj_swap hab hij)
  rw [τ, τ, ← hg, map_mul φ, map_mul φ, LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul φ, inv_mul_cancel,
    map_one, one_mul]

/-- The trace of `D`. -/
theorem trace_DR (x : W) (w : W → ℝ) {a b : W} (hab : a ≠ b) :
    LinearMap.trace ℝ V (DR φ x w) =
      Kc x w * (LinearMap.trace ℝ V 1 - LinearMap.trace ℝ V (τ φ a b)) := by
  simp only [DR, Kc, map_sum, map_smul, sum_mul]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hi := (mem_erase.1 hi).1
  have hj := (mem_erase.1 hj).1
  rw [d, map_add, map_sub, map_sub, trace_τ φ hab hi, trace_τ φ hab hj, smul_eq_mul]
  rcases eq_or_ne i j with rfl | hij
  · rw [τ_self, cc, ite_eq_left rfl]; push_cast; ring
  · rw [trace_τ φ hab hij, cc, ite_eq_right hij]; push_cast; ring

/-- The function `σ ↦ ℓ (φ σ y)`. -/
def coef (l : Module.Dual ℝ V) (y : V) : Fn W := fun σ => l (φ σ y)

/-- `D` acts on `σ ↦ ℓ (φ σ y)` through `y`. -/
theorem Dop_coef (x : W) (w : W → ℝ) (l : Module.Dual ℝ V) (y : V) :
    Dop x w (coef φ l y) = coef φ l (DR φ x w y) := by
  let e : V →ₗ[ℝ] Fn W :=
    { toFun := coef φ l
      map_add' := fun a b => by funext σ; simp [coef]
      map_smul' := fun c a => by funext σ; simp [coef] }
  have hs : ∀ i j : W, s i j (e y) = e (τ φ i j y) := fun i j => by
    funext σ
    change l (φ (σ * Equiv.swap i j) y) = l (φ σ (φ (Equiv.swap i j) y))
    rw [map_mul]; rfl
  have hd : ∀ i j : W, d rho x i j (e y) = e (d φ x i j y) := fun i j => by
    change e y - s i x (e y) - s j x (e y) + s i j (e y) =
      e (y - τ φ i x y - τ φ j x y + τ φ i j y)
    rw [hs, hs, hs, map_add, map_sub, map_sub]
  let ev : Module.End ℝ V →+ V :=
    { toFun := fun A => A y, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hDR : DR φ x w y = ∑ i ∈ univ.erase x, ∑ j ∈ univ.erase x, (w i * w j) • d φ x i j y := by
    change ev (DR φ x w) = _
    rw [DR, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_sum]; rfl
  change Dop x w (e y) = e (DR φ x w y)
  rw [Dop_apply, hDR, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hd, map_smul]

end module

/-- Comparison with equal weights. -/
theorem compare (x : W) (w : W → ℝ) (m : ℝ) (f : Fn W) (hm : 0 ≤ m) (hw : ∀ y, m ≤ w y) :
    m ^ 4 * (2 * (Kc x (fun _ => 1) * ip f (Dop x (fun _ => 1) f)) -
        ip (Dop x (fun _ => 1) f) (Dop x (fun _ => 1) f)) ≤
      2 * (Kc x w * ip f (Dop x w f)) - ip (Dop x w f) (Dop x w f) := by
  have h1 := S4_Q x (fun _ => 1) f
  have h2 := S4_Q x w f
  have h : m ^ 4 * S4 (univ.erase x) (fun _ => 1) (fun i j k l => ip f (Q rho x i j k l f)) ≤
      S4 (univ.erase x) w (fun i j k l => ip f (Q rho x i j k l f)) := by
    simp only [S4, mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun k hk =>
      sum_le_sum fun l hl => ?_
    have hq := Q_nonneg (mem_erase.1 hi).1 (mem_erase.1 hj).1 (mem_erase.1 hk).1 (mem_erase.1 hl).1 f
    have hp : m * m * m * m ≤ w i * w j * w k * w l := by
      have a1 := mul_le_mul (hw i) (hw j) hm (hm.trans (hw i))
      have a2 := mul_le_mul a1 (hw k) hm ((mul_nonneg hm hm).trans a1)
      exact mul_le_mul a2 (hw l) hm ((mul_nonneg (mul_nonneg hm hm) hm).trans a2)
    calc _ = m * m * m * m * ip f (Q rho x i j k l f) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp hq
  rw [h1, h2] at h
  linarith

end Octopus.Short
