/-
Copyright (c) 2026 Joe P. Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe P. Chen
-/
import Octopus.Short.Basic

/-!
# The value of `Q` for all legs

`Q` vanishes if the legs take at most two values. It is `2 p` on the center and the legs if they take
three values. If they are distinct, it is the sum of `p` over the four-point sets that contain the
center, minus `p` on the legs.
-/

namespace Octopus.Short

section ring

variable {W R : Type*} [DecidableEq W] [Ring R] (φ : Equiv.Perm W →* R)

theorem Q_swap12 (x i j k l : W) : Q φ x j i k l = Q φ x i j k l := by
  have h : ∀ a b, d φ x a b = d φ x b a := fun a b => by rw [d, d, τ_comm φ a b]; abel
  have c : ∀ a b : W, cc a b = cc b a := fun a b => by simp only [cc, eq_comm]
  simp only [Q, B, h j i, c j i]; abel

theorem Q_swap34 (x i j k l : W) : Q φ x i j l k = Q φ x i j k l := by
  have h : ∀ a b, d φ x a b = d φ x b a := fun a b => by rw [d, d, τ_comm φ a b]; abel
  have c : ∀ a b : W, cc a b = cc b a := fun a b => by simp only [cc, eq_comm]
  simp only [Q, B, h l k, c l k]; abel

theorem Q_swap23 (x i j k l : W) : Q φ x i k j l = Q φ x i j k l := by
  have h : ∀ a b, d φ x a b = d φ x b a := fun a b => by rw [d, d, τ_comm φ a b]; abel
  have c : ∀ a b : W, cc a b = cc b a := fun a b => by simp only [cc, eq_comm]
  simp only [Q, B, h k j, c k j]; abel

theorem Q_iiii (x i : W) : Q φ x i i i i = 0 := by
  simp only [Q, B, d, cc, τ_self, ite_true, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, τ_sq]
  abel

theorem Q_iiil {x i l : W} (hi : i ≠ x) (hl : l ≠ x) (h : i ≠ l) : Q φ x i i i l = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := tri φ h hi hl
  simp only [Q, B, d, cc, τ_self, ite_true, ite_eq_right h, mul_add, add_mul, mul_sub, sub_mul, mul_one,
    one_mul, τ_sq, a1, a2, a3, a4]
  abel

theorem Q_iikk {x i k : W} (hi : i ≠ x) (hk : k ≠ x) (h : i ≠ k) : Q φ x i i k k = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := tri φ h hi hk
  simp only [Q, B, d, cc, τ_self, ite_true, ite_eq_right h, mul_add, add_mul, mul_sub, sub_mul, mul_one,
    one_mul, τ_sq, a1, a2, a3, a4]
  abel

theorem Q_iikl {x i k l : W} (hi : i ≠ x) (hk : k ≠ x) (hl : l ≠ x) (h1 : i ≠ k) (h2 : i ≠ l)
    (h3 : k ≠ l) : Q φ x i i k l = (2:ℤ) • p φ i k l x := by
  obtain ⟨a1, a2, a3, a4⟩ := tri φ h1 hi hk
  obtain ⟨b1, b2, b3, b4⟩ := tri φ h2 hi hl
  obtain ⟨c1, -, c3, -⟩ := tri φ h3 hk hl
  obtain ⟨-, e2, -, e4⟩ := tri φ h1 h2 h3
  have f1 := τ_disj φ h1 hi h3.symm hl
  have f2 := τ_disj φ h2 hi h3 hk
  have f3 := τ_disj φ h1.symm hk h2.symm hl
  simp only [Q, B, d, p, N, r, cc, τ_self, ite_true, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, mul_add, add_mul,
    mul_sub, sub_mul, mul_one, one_mul, τ_sq, a1, a2, a3, a4, b1, b2, b3, b4, c1, c3,
    e2, e4, f1, f2, f3]
  abel

theorem Q_distinct {x i j k l : W} (hi : i ≠ x) (hj : j ≠ x) (hk : k ≠ x) (hl : l ≠ x)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Q φ x i j k l = p φ i j k x + p φ i j l x + p φ i k l x + p φ j k l x - p φ i j k l := by
  obtain ⟨a1, -, a3, -⟩ := tri φ hij hi hj
  obtain ⟨b1, -, b3, -⟩ := tri φ hik hi hk
  obtain ⟨c1, -, c3, -⟩ := tri φ hil hi hl
  obtain ⟨e1, -, e3, -⟩ := tri φ hjk hj hk
  obtain ⟨f1, -, f3, -⟩ := tri φ hjl hj hl
  obtain ⟨g1, -, g3, -⟩ := tri φ hkl hk hl
  have m1 := τ_disj φ hik hil hjk hjl
  have m2 := τ_disj φ hij hil hjk.symm hkl
  have m3 := τ_disj φ hij hik hjl.symm hkl.symm
  have n1 := τ_disj φ hik hi hjk hj
  have n2 := τ_disj φ hil hi hjl hj
  have n3 := τ_disj φ hij hi hjk.symm hk
  have n4 := τ_disj φ hil hi hkl hk
  have n5 := τ_disj φ hij hi hjl.symm hl
  have n6 := τ_disj φ hik hi hkl.symm hl
  have n7 := τ_disj φ hij.symm hj hik.symm hk
  have n8 := τ_disj φ hjl hj hkl hk
  have n9 := τ_disj φ hij.symm hj hil.symm hl
  have n10 := τ_disj φ hjk hj hkl.symm hl
  have n11 := τ_disj φ hik.symm hk hil.symm hl
  have n12 := τ_disj φ hjk.symm hk hjl.symm hl
  simp only [Q, B, d, p, N, r, cc, ite_eq_right hij, ite_eq_right hik, ite_eq_right hil, ite_eq_right hjk, ite_eq_right hjl,
    ite_eq_right hkl, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, a1, a3, b1, b3,
    c1, c3, e1, e3, f1, f3, g1, g3, m1, m2, m3, n1, n2, n3, n4, n5,
    n6, n7, n8, n9, n10, n11, n12]
  abel

end ring

end Octopus.Short
