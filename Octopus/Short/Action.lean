/-
Copyright (c) 2026 Joe P. Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe P. Chen
-/
import Octopus.Short.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The action on functions, symmetry, and relabeling

The operators are endomorphisms of the space of real functions on the permutations of `W`.
-/

namespace Octopus.Short

open Finset

/-- Transposition energy `∑_σ (f(σ * swap y z) - f σ)²`. -/
def transpEnergy {W : Type*} [Fintype W] [DecidableEq W]
    (f : Equiv.Perm W → ℝ) (y z : W) : ℝ :=
  ∑ σ : Equiv.Perm W, (f (σ * Equiv.swap y z) - f σ) ^ 2

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Real functions on the permutations of `W`. -/
abbrev Fn (W : Type*) := Equiv.Perm W → ℝ

/-- Right translation. -/
def rho : Equiv.Perm W →* Module.End ℝ (Fn W) where
  toFun g := { toFun := fun f σ => f (σ * g), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := by ext f σ; simp
  map_mul' g h := by
    apply LinearMap.ext; intro f; funext σ
    change f (σ * (g * h)) = f (σ * g * h)
    rw [mul_assoc]

/-- The inner product for the counting measure. -/
def ip (f g : Fn W) : ℝ := ∑ σ, f σ * g σ

theorem ip_self_nonneg (f : Fn W) : 0 ≤ ip f f := sum_nonneg fun _ _ => mul_self_nonneg _

theorem ip_comm (f g : Fn W) : ip f g = ip g f := sum_congr rfl fun _ _ => mul_comm _ _

theorem ip_add_left (f g h : Fn W) : ip (f + g) h = ip f h + ip g h := by
  simp [ip, add_mul, sum_add_distrib]

theorem ip_add_right (f g h : Fn W) : ip f (g + h) = ip f g + ip f h := by
  simp [ip, mul_add, sum_add_distrib]

theorem ip_smul_left (c : ℝ) (f g : Fn W) : ip (c • f) g = c * ip f g := by
  simp [ip, mul_sum, mul_assoc]

theorem ip_smul_right (c : ℝ) (f g : Fn W) : ip f (c • g) = c * ip f g := by
  simp [ip, mul_sum, mul_left_comm]

theorem ip_sub_left (f g h : Fn W) : ip (f - g) h = ip f h - ip g h := by
  simp [ip, sub_mul, sum_sub_distrib]

theorem ip_sub_right (f g h : Fn W) : ip f (g - h) = ip f g - ip f h := by
  simp [ip, mul_sub, sum_sub_distrib]

theorem ip_sum_left {ι : Type*} (s : Finset ι) (F : ι → Fn W) (g : Fn W) :
    ip (∑ i ∈ s, F i) g = ∑ i ∈ s, ip (F i) g := by
  simp only [ip, Finset.sum_apply, sum_mul]
  exact sum_comm

theorem ip_sum_right {ι : Type*} (s : Finset ι) (f : Fn W) (F : ι → Fn W) :
    ip f (∑ i ∈ s, F i) = ∑ i ∈ s, ip f (F i) := by
  simp only [ip, Finset.sum_apply, mul_sum]
  exact sum_comm

/-- The operator of a transposition. -/
abbrev s (i j : W) : Module.End ℝ (Fn W) := τ rho i j

/-- Symmetry of an operator. -/
def Sym (A : Module.End ℝ (Fn W)) : Prop := ∀ f g : Fn W, ip (A f) g = ip f (A g)

theorem ip_zsmul_right (c : ℤ) (A : Module.End ℝ (Fn W)) (f g : Fn W) :
    ip f ((c • A) g) = c * ip f (A g) := by
  rw [LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul ℝ, ip_smul_right]

theorem ip_zsmul_left (c : ℤ) (A : Module.End ℝ (Fn W)) (f g : Fn W) :
    ip ((c • A) f) g = c * ip (A f) g := by
  rw [ip_comm, ip_zsmul_right, ip_comm]

theorem sym_one : Sym (1 : Module.End ℝ (Fn W)) := fun _ _ => rfl

theorem sym_s (i j : W) : Sym (s i j) := by
  intro f g
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun σ => ?_
  change f (σ * Equiv.swap i j) * g σ = f (σ * Equiv.swap i j) * g (σ * Equiv.swap i j * Equiv.swap i j)
  rw [mul_assoc, Equiv.swap_mul_self, mul_one]

theorem Sym.add {A B : Module.End ℝ (Fn W)} (hA : Sym A) (hB : Sym B) : Sym (A + B) := by
  intro f g
  rw [LinearMap.add_apply, LinearMap.add_apply, ip_add_left, ip_add_right, hA, hB]

theorem Sym.sub {A B : Module.End ℝ (Fn W)} (hA : Sym A) (hB : Sym B) : Sym (A - B) := by
  intro f g
  rw [LinearMap.sub_apply, LinearMap.sub_apply, ip_sub_left, ip_sub_right, hA, hB]

theorem Sym.zsmul {A : Module.End ℝ (Fn W)} (hA : Sym A) (c : ℤ) : Sym (c • A) := by
  intro f g
  rw [ip_zsmul_left, ip_zsmul_right, hA]

theorem Sym.mul {A B : Module.End ℝ (Fn W)} (hA : Sym A) (hB : Sym B) (h : A * B = B * A) :
    Sym (A * B) := by
  intro f g
  change ip (A (B f)) g = _
  rw [hA, hB, h]; rfl

theorem Sym.symm_mul {A B : Module.End ℝ (Fn W)} (hA : Sym A) (hB : Sym B) :
    Sym (A * B + B * A) := by
  intro f g
  change ip (A (B f) + B (A f)) g = ip f (A (B g) + B (A g))
  rw [ip_add_left, ip_add_right, hA, hB, hB, hA, add_comm]

theorem sym_d (x i j : W) : Sym (d rho x i j) :=
  ((sym_one.sub (sym_s i x)).sub (sym_s j x)).add (sym_s i j)

theorem sym_B (x i j k l : W) : Sym (B rho x i j k l) :=
  (((sym_d x k l).zsmul _).add ((sym_d x i j).zsmul _)).sub ((sym_d x i j).symm_mul (sym_d x k l))

theorem sym_Q (x i j k l : W) : Sym (Q rho x i j k l) :=
  ((sym_B x i j k l).add (sym_B x i k j l)).add (sym_B x i l j k)

/-! ### Relabeling the fourfold sum -/

/-- The fourfold weighted sum. -/
noncomputable def S4 (s : Finset W) (w : W → ℝ) (F : W → W → W → W → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, w i * w j * w k * w l * F i j k l

omit [Fintype W] [DecidableEq W] in
theorem S4_swap23 (s : Finset W) (w : W → ℝ) (F : W → W → W → W → ℝ) :
    S4 s w (fun i j k l => F i k j l) = S4 s w F := by
  unfold S4
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

omit [Fintype W] [DecidableEq W] in
theorem S4_swap34 (s : Finset W) (w : W → ℝ) (F : W → W → W → W → ℝ) :
    S4 s w (fun i j k l => F i j l k) = S4 s w F := by
  unfold S4
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

omit [Fintype W] [DecidableEq W] in
theorem S4_add (s : Finset W) (w : W → ℝ) (F G : W → W → W → W → ℝ) :
    S4 s w (fun i j k l => F i j k l + G i j k l) = S4 s w F + S4 s w G := by
  simp only [S4, mul_add, sum_add_distrib]

omit [Fintype W] [DecidableEq W] in
/-- The three pairings have the same weighted sum. -/
theorem S4_three (s : Finset W) (w : W → ℝ) (F : W → W → W → W → ℝ) :
    S4 s w (fun i j k l => F i j k l + F i k j l + F i l j k) = 3 * S4 s w F := by
  have h1 : S4 s w (fun i j k l => F i k j l) = S4 s w F := S4_swap23 s w F
  have h2 : S4 s w (fun i j k l => F i l j k) = S4 s w F :=
    (S4_swap34 s w fun i j k l => F i k j l).trans h1
  rw [S4_add, S4_add, h1, h2]
  ring

end Octopus.Short
