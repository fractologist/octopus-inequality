/-
Copyright (c) 2026 Joe P. Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe P. Chen
-/
import Octopus.Short.Rep
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Hooks: the operator `D` on the exterior algebra

The exterior powers of the standard representation are the irreducible representations of the hooks.
Let `v = ∑ w_i (e_i - e_x)`. On the exterior algebra of `ℝ^W`, `D = 2 ε_v ι_v`, where `ε_v` is left
multiplication by `v` and `ι_v` is the contraction with `v`. Therefore `D² = 2 K D`, and the kernel of `D`
is the kernel of `ι_v`.
-/

namespace Octopus.Short

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The exterior algebra of `ℝ^W`. -/
abbrev Ext (W : Type*) := ExteriorAlgebra ℝ (W → ℝ)

/-- The permutation representation: `(σ m) a = m (σ⁻¹ a)`, so `e_a` goes to `e_{σ a}`. -/
def perm (σ : Equiv.Perm W) : (W → ℝ) →ₗ[ℝ] (W → ℝ) where
  toFun m := fun a => m (σ⁻¹ a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The action of the permutations on the exterior algebra. -/
noncomputable def ext : Equiv.Perm W →* Module.End ℝ (Ext W) where
  toFun σ := (ExteriorAlgebra.map (perm σ)).toLinearMap
  map_one' := by
    have h : perm (1 : Equiv.Perm W) = LinearMap.id := rfl
    rw [h, ExteriorAlgebra.map_id]; rfl
  map_mul' σ π := by
    have h : perm (σ * π) = (perm σ).comp (perm π) := by
      ext m a; simp [perm, mul_inv_rev]
    rw [h, ← ExteriorAlgebra.map_comp_map]; rfl

/-- The standard inner product with `u`. -/
def dot : (W → ℝ) →ₗ[ℝ] Module.Dual ℝ (W → ℝ) where
  toFun u :=
    { toFun := fun m => ∑ a, u a * m a
      map_add' := fun m m' => by simp [mul_add, sum_add_distrib]
      map_smul' := fun c m => by simp [mul_sum, mul_left_comm] }
  map_add' u u' := by ext m; simp [add_mul, sum_add_distrib]
  map_smul' c u := by ext m; simp [mul_sum, mul_assoc]

/-- Left multiplication by `u`. -/
noncomputable def eps : (W → ℝ) →ₗ[ℝ] Module.End ℝ (Ext W) :=
  (LinearMap.mul ℝ (Ext W)).comp (ExteriorAlgebra.ι ℝ)

/-- Contraction with `u`. -/
noncomputable def con : (W → ℝ) →ₗ[ℝ] Module.End ℝ (Ext W) :=
  (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℝ (W → ℝ)))).comp dot

omit [Fintype W] [DecidableEq W] in
theorem eps_apply (u : W → ℝ) (y : Ext W) : eps u y = ExteriorAlgebra.ι ℝ u * y := rfl

theorem con_mul (u m : W → ℝ) (y : Ext W) : con u (ExteriorAlgebra.ι ℝ m * y) =
    dot u m • y - ExteriorAlgebra.ι ℝ m * con u y :=
  CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm ℝ (W → ℝ))) (dot u) m y

theorem con_algebraMap (u : W → ℝ) (r : ℝ) : con u (algebraMap ℝ (Ext W) r) = 0 :=
  CliffordAlgebra.contractLeft_algebraMap (Q := (0 : QuadraticForm ℝ (W → ℝ))) (dot u) r

theorem con_con (u : W → ℝ) (y : Ext W) : con u (con u y) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft (Q := (0 : QuadraticForm ℝ (W → ℝ))) (dot u) y

omit [Fintype W] [DecidableEq W] in
theorem ι_anti (u m : W → ℝ) (y : Ext W) : ExteriorAlgebra.ι ℝ u * (ExteriorAlgebra.ι ℝ m * y) =
    -(ExteriorAlgebra.ι ℝ m * (ExteriorAlgebra.ι ℝ u * y)) := by
  rw [← mul_assoc, ← mul_assoc, ← neg_mul]
  congr 1
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u m)

/-- `e_a - e_b` -/
def e (a b : W) : W → ℝ := Pi.single a 1 - Pi.single b 1

theorem dot_e (a b : W) (m : W → ℝ) : dot (e a b) m = m a - m b := by
  change ∑ c, (Pi.single a 1 - Pi.single b 1 : W → ℝ) c * m c = _
  simp [sub_mul, sum_sub_distrib, Pi.single_apply]

/-- A transposition is a reflection. -/
theorem perm_swap (a b : W) (m : W → ℝ) :
    perm (Equiv.swap a b) m = m - dot (e a b) m • e a b := by
  rw [dot_e]
  funext c
  change m ((Equiv.swap a b)⁻¹ c) = m c - (m a - m b) * ((Pi.single a 1 : W → ℝ) c - (Pi.single b 1 : W → ℝ) c)
  rw [Equiv.swap_inv, Equiv.swap_apply_def, Pi.single_apply, Pi.single_apply]
  split_ifs with h1 h2 h2 <;> simp_all

/-- On the exterior algebra, a transposition acts by `1 - ε_u ι_u` with `u = e_a - e_b`. -/
theorem ext_swap (a b : W) : τ ext a b = 1 - eps (e a b) * con (e a b) := by
  apply LinearMap.ext
  intro y
  change ExteriorAlgebra.map (perm (Equiv.swap a b)) y =
    y - ExteriorAlgebra.ι ℝ (e a b) * con (e a b) y
  induction y using CliffordAlgebra.left_induction with
  | algebraMap r => rw [con_algebraMap, mul_zero, sub_zero]; exact AlgHom.commutes _ r
  | add y z hy hz => rw [map_add, hy, hz, map_add, mul_add]; abel
  | ι_mul y m hy =>
    change ExteriorAlgebra.map _ (ExteriorAlgebra.ι ℝ m * y) =
      ExteriorAlgebra.ι ℝ m * y - ExteriorAlgebra.ι ℝ (e a b) * con (e a b) (ExteriorAlgebra.ι ℝ m * y)
    have h0 : ExteriorAlgebra.ι ℝ (e a b) * (ExteriorAlgebra.ι ℝ (e a b) * con (e a b) y) = 0 := by
      rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
    rw [map_mul, hy, ExteriorAlgebra.map_apply_ι, perm_swap, con_mul, map_sub, map_smul, mul_sub, mul_sub,
      sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, h0, mul_smul_comm, ι_anti (e a b) m]
    simp only [smul_zero, sub_zero]
    abel

/-- `v = ∑ w_i (e_i - e_x)` -/
def vec (x : W) (w : W → ℝ) : W → ℝ := ∑ i ∈ univ.erase x, w i • e i x

theorem d_ext (x i j : W) : d ext x i j =
    eps (e i x) * con (e j x) + eps (e j x) * con (e i x) := by
  have h : e i j = e i x - e j x := by simp only [e]; abel
  rw [d, ext_swap, ext_swap, ext_swap, h, map_sub, map_sub]
  simp only [mul_sub, sub_mul]
  abel

/-- **Hooks.** `D = 2 ε_v ι_v` on the exterior algebra. -/
theorem DR_ext (x : W) (w : W → ℝ) : DR ext x w = (2 : ℝ) • (eps (vec x w) * con (vec x w)) := by
  have h1 : ∑ i ∈ univ.erase x, ∑ j ∈ univ.erase x, (w i * w j) • (eps (e i x) * con (e j x)) =
      eps (vec x w) * con (vec x w) := by
    simp only [vec, map_sum, map_smul, sum_mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (w i)]
  have h2 : ∑ i ∈ univ.erase x, ∑ j ∈ univ.erase x, (w i * w j) • (eps (e j x) * con (e i x)) =
      eps (vec x w) * con (vec x w) := by
    rw [sum_comm, ← h1]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (w j)]
  simp only [DR, d_ext, smul_add, sum_add_distrib]
  rw [h1, h2, two_smul]

/-- `|v|² = K` -/
theorem dot_vec (x : W) (w : W → ℝ) : dot (vec x w) (vec x w) = Kc x w := by
  have h : ∀ i j : W, i ≠ x → j ≠ x → dot (e i x) (e j x) = (cc i j : ℝ) := fun i j hi hj => by
    rw [dot_e]
    change ((Pi.single j 1 : W → ℝ) i - (Pi.single x 1 : W → ℝ) i) -
      ((Pi.single j 1 : W → ℝ) x - (Pi.single x 1 : W → ℝ) x) = _
    simp only [Pi.single_apply, cc]
    rcases eq_or_ne i j with rfl | hij
    · simp [hi, hi.symm]; norm_num
    · simp [hi, hj.symm, hij]
  simp only [vec, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Kc, mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hs : cc j i = cc i j := by simp only [cc, eq_comm]
  rw [h j i (mem_erase.1 hj).1 (mem_erase.1 hi).1, hs]; ring

theorem con_eps_con (x : W) (w : W → ℝ) (y : Ext W) :
    con (vec x w) (eps (vec x w) (con (vec x w) y)) = Kc x w • con (vec x w) y := by
  rw [eps_apply, con_mul, con_con, mul_zero, sub_zero, dot_vec]

/-- On the exterior algebra, `D² = 2 K D`: the only possible eigenvalues are `0` and `2 K`. -/
theorem DR_ext_sq (x : W) (w : W → ℝ) :
    DR ext x w * DR ext x w = (2 * Kc x w) • DR ext x w := by
  rw [DR_ext]
  apply LinearMap.ext
  intro y
  change (2 : ℝ) • eps (vec x w) (con (vec x w) ((2 : ℝ) • eps (vec x w) (con (vec x w) y))) =
    (2 * Kc x w) • (2 : ℝ) • eps (vec x w) (con (vec x w) y)
  rw [map_smul, con_eps_con, map_smul, map_smul]
  module

/-- The kernel of `D` on the exterior algebra is the kernel of the contraction with `v`. -/
theorem DR_ext_eq_zero_iff (x : W) (w : W → ℝ) (hK : Kc x w ≠ 0) (y : Ext W) :
    DR ext x w y = 0 ↔ con (vec x w) y = 0 := by
  have h : DR ext x w y = (2 : ℝ) • eps (vec x w) (con (vec x w) y) := by rw [DR_ext]; rfl
  constructor
  · intro h0
    rw [h] at h0
    have h1 := (smul_eq_zero.1 h0).resolve_left two_ne_zero
    have h2 := con_eps_con x w y
    rw [h1, map_zero] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left hK
  · intro h0; rw [h, h0, map_zero, smul_zero]

/-- **Equality on hooks.** For `y` in the exterior algebra, all functions `σ ↦ ℓ (σ y)` give equality in
the octopus inequality if and only if the contraction of `y` with `v` vanishes. -/
theorem octopus_eq_iff_hook (x : W) (c : W → ℝ) (hc : ∀ y, 0 ≤ c y)
    (hpos : 0 < ∑ y ∈ univ.erase x, c y) (y : Ext W) :
    (∀ l : Module.Dual ℝ (Ext W), defect x c (coef ext l y) = 0) ↔ con (vec x c) y = 0 := by
  rw [← DR_ext_eq_zero_iff x c (Kc_pos x c hc hpos).ne' y]
  have key : ∀ l : Module.Dual ℝ (Ext W),
      defect x c (coef ext l y) = 0 ↔ coef ext l (DR ext x c y) = 0 := fun l => by
    rw [← Dop_coef, ← octopus_eq_iff x c _ hc hpos, defect, sub_eq_zero, eq_comm]
  constructor
  · intro h
    refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun l => ?_
    have h1 := congrFun ((key l).1 (h l)) 1
    change l (ext 1 (DR ext x c y)) = 0 at h1
    rwa [map_one] at h1
  · intro h l
    rw [key, h]
    funext σ
    change l (ext σ 0) = 0
    rw [map_zero, map_zero]

end Octopus.Short
