/-
Copyright (c) 2026 Joe P. Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe P. Chen
-/
import Octopus.Short.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.NormNum

/-!
# The Klein four-group and cosets

`p = N (τ_ij - τ_ik)²`, and `Q N = 0`. The second fact holds because `(i j) N = (k l) N`.
-/

namespace Octopus.Short

section ring

variable {W R : Type*} [DecidableEq W] [Ring R] (φ : Equiv.Perm W →* R)

/-- The product of two elements of the Klein four-group is the third. -/
theorem klein {i j k l : W} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) : τ φ i j * τ φ k l * (τ φ i k * τ φ j l) = τ φ i l * τ φ j k := by
  simp only [τ, ← map_mul]
  congr 1
  ext y
  by_cases h1 : y = i
  · subst h1; simp [Equiv.swap_apply_of_ne_of_ne, *, hil.symm, hjl.symm]
  by_cases h2 : y = j
  · subst h2; simp [Equiv.swap_apply_of_ne_of_ne, *, hik.symm, hil.symm, hjk.symm, hkl.symm]
  by_cases h3 : y = k
  · subst h3; simp [Equiv.swap_apply_of_ne_of_ne, *, hij.symm, hjk.symm]
  by_cases h4 : y = l
  · subst h4; simp [Equiv.swap_apply_of_ne_of_ne, *, hij.symm, hjl.symm, hkl.symm]
  simp [Equiv.swap_apply_of_ne_of_ne, *]

theorem N_swap23 {i j k l : W} : N φ i k j l = N φ i j k l := by
  simp only [N, τ_comm φ k j]; abel

theorem N_swap34 {i j k l : W} : N φ i j l k = N φ i j k l := by
  simp only [N, τ_comm φ l k]; abel

section four

variable {i j k l : W} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
  (hkl : k ≠ l)

include hij hik hil hjk hjl hkl

/-- `(i j)(k l) N = N` -/
theorem klein_N : τ φ i j * τ φ k l * N φ i j k l = N φ i j k l := by
  have h1 := klein φ hij hik hil hjk hjl hkl
  have h2 := klein φ hij hil hik hjl hjk hkl.symm
  rw [τ_comm φ l k] at h2
  have h3 : τ φ i j * τ φ k l * (τ φ i j * τ φ k l) = 1 := by
    rw [mul_assoc, ← mul_assoc (τ φ k l), τ_disj φ hik hil hjk hjl, mul_assoc, τ_sq, mul_one, τ_sq]
  simp only [N, mul_add, mul_one, h1, h2, h3]
  abel

/-- `(i j) N = (k l) N`: the two transpositions represent the same coset. -/
theorem coset : τ φ i j * N φ i j k l = τ φ k l * N φ i j k l := by
  conv_lhs => rw [← klein_N φ hij hik hil hjk hjl hkl]
  rw [← mul_assoc, ← mul_assoc, τ_sq, one_mul]

theorem N_sq : N φ i j k l * N φ i j k l = (4 : ℤ) • N φ i j k l := by
  have h1 := klein_N φ hij hik hil hjk hjl hkl
  have h2 := klein_N φ hik hij hil hjk.symm hkl hjl
  have h3 := klein_N φ hil hij hik hjl.symm hkl.symm hjk
  rw [N_swap23] at h2
  rw [show N φ i l j k = N φ i j k l by rw [N_swap23, N_swap34]] at h3
  conv_lhs => enter [1]; rw [N]
  rw [add_mul, add_mul, add_mul, one_mul, h1, h2, h3]
  abel

/-- `N` commutes with the transpositions of its points. -/
theorem N_comm : τ φ i j * N φ i j k l = N φ i j k l * τ φ i j := by
  have h1 : τ φ i j * (τ φ i k * τ φ j l) = τ φ i l * τ φ j k * τ φ i j := by
    rw [← mul_assoc, τ_conj φ hik hjk, mul_assoc, τ_comm φ i j, τ_conj φ hjl hil, ← mul_assoc,
      τ_disj φ hij hik hjl.symm hkl.symm]
  have h2 : τ φ i j * (τ φ i l * τ φ j k) = τ φ i k * τ φ j l * τ φ i j := by
    rw [← mul_assoc, τ_conj φ hil hjl, mul_assoc, τ_comm φ i j, τ_conj φ hjk hik, ← mul_assoc,
      τ_disj φ hij hil hjk.symm hkl]
  have h3 : τ φ i j * (τ φ i j * τ φ k l) = τ φ i j * τ φ k l * τ φ i j := by
    rw [mul_assoc, τ_disj φ hik hil hjk hjl]
  simp only [N, mul_add, add_mul, mul_one, one_mul, h1, h2, h3]
  abel

theorem N_comm' : τ φ i k * N φ i j k l = N φ i j k l * τ φ i k := by
  have := N_comm φ hik hij hil hjk.symm hkl hjl
  rwa [N_swap23] at this

/-- `p = N ((i j) - (i k))²` -/
theorem p_eq : p φ i j k l = N φ i j k l * ((τ φ i j - τ φ i k) * (τ φ i j - τ φ i k)) := by
  obtain ⟨a1, a2, a3, a4⟩ := tri φ hij hik hjk
  obtain ⟨-, b2, -, -⟩ := tri φ hij hil hjl
  obtain ⟨-, c2, -, -⟩ := tri φ hik hil hkl
  obtain ⟨-, e2, -, -⟩ := tri φ hjk hjl hkl
  have m1 := τ_disj φ hik hil hjk hjl
  have m2 := τ_disj φ hij hil hjk.symm hkl
  -- the six products of a double transposition and a 3-cycle
  have h1 : τ φ i j * τ φ k l * (τ φ i j * τ φ i k) = τ φ k l * τ φ i k := by
    rw [← m1, mul_assoc, ← mul_assoc (τ φ i j), τ_sq, one_mul]
  have h2 : τ φ i j * τ φ k l * (τ φ i k * τ φ i j) = τ φ k l * τ φ j k := by
    rw [a2, ← m1, mul_assoc, ← mul_assoc (τ φ i j), τ_sq, one_mul]
  have h3 : τ φ i k * τ φ j l * (τ φ i k * τ φ i j) = τ φ j l * τ φ i j := by
    rw [← m2, mul_assoc, ← mul_assoc (τ φ i k), τ_sq, one_mul]
  have h4 : τ φ i k * τ φ j l * (τ φ i j * τ φ i k) = τ φ j l * τ φ j k := by
    rw [a4, ← a3, ← m2, mul_assoc, ← mul_assoc (τ φ i k), τ_sq, one_mul]
  have h5 : τ φ i l * τ φ j k * (τ φ i j * τ φ i k) = τ φ i l * τ φ i j := by
    rw [a4, mul_assoc, ← mul_assoc (τ φ j k), τ_sq, one_mul]
  have h6 : τ φ i l * τ φ j k * (τ φ i k * τ φ i j) = τ φ i l * τ φ i k := by
    rw [a2, ← a1, mul_assoc, ← mul_assoc (τ φ j k), τ_sq, one_mul]
  have h7 : (τ φ i j - τ φ i k) * (τ φ i j - τ φ i k) =
      (2 : ℤ) • (1 : R) - τ φ i j * τ φ i k - τ φ i k * τ φ i j := by
    simp only [mul_sub, sub_mul, τ_sq]; abel
  rw [h7, mul_sub, mul_sub, mul_smul_comm, mul_one, p]
  have h8 : N φ i j k l * (τ φ i j * τ φ i k) + N φ i j k l * (τ φ i k * τ φ i j) =
      r φ i j k + r φ i j l + r φ i k l + r φ j k l := by
    conv_lhs => simp only [N, add_mul, one_mul, h1, h2, h3, h4, h5, h6]
    simp only [r, a2, a4, b2, c2, e2]
    abel
  rw [← h8]; abel

theorem p_mul_N : p φ i j k l * N φ i j k l = (4 : ℤ) • p φ i j k l := by
  have h1 := N_comm φ hij hik hil hjk hjl hkl
  have h2 := N_comm' φ hij hik hil hjk hjl hkl
  have h3 : (τ φ i j - τ φ i k) * N φ i j k l = N φ i j k l * (τ φ i j - τ φ i k) := by
    rw [sub_mul, mul_sub, h1, h2]
  rw [p_eq φ hij hik hil hjk hjl hkl, mul_assoc, mul_assoc, h3, ← mul_assoc (_ - _), h3, mul_assoc,
    ← mul_assoc, N_sq φ hij hik hil hjk hjl hkl, smul_mul_assoc]

/-- The terms that move the center cancel against `N`, leg by leg. -/
theorem Q_mul_N {x : W} (hi : i ≠ x) (hj : j ≠ x) (hk : k ≠ x) (hl : l ≠ x) :
    (p φ i j k x + p φ i j l x + p φ i k l x + p φ j k l x - p φ i j k l) * N φ i j k l = 0 := by
  have e1 := coset φ hij hik hil hjk hjl hkl
  have e2 := coset φ hik hij hil hjk.symm hkl hjl
  have e3 := coset φ hil hij hik hjl.symm hkl.symm hjk
  rw [N_swap23] at e2
  rw [show N φ i l j k = N φ i j k l by rw [N_swap23, N_swap34]] at e3
  have key : p φ i j k x + p φ i j l x + p φ i k l x + p φ j k l x - p φ i j k l =
      (8 : ℤ) • (1 : R) - (2 : ℤ) • N φ i j k l + (2 : ℤ) • (
        τ φ i x * ((τ φ j k - τ φ i l) + (τ φ j l - τ φ i k) + (τ φ k l - τ φ i j)) +
        τ φ j x * ((τ φ i k - τ φ j l) + (τ φ i l - τ φ j k) + (τ φ k l - τ φ i j)) +
        τ φ k x * ((τ φ i j - τ φ k l) + (τ φ i l - τ φ j k) + (τ φ j l - τ φ i k)) +
        τ φ l x * ((τ φ i j - τ φ k l) + (τ φ i k - τ φ j l) + (τ φ j k - τ φ i l))) := by
    obtain ⟨-, a2, -, -⟩ := tri φ hij hi hj
    obtain ⟨-, b2, -, -⟩ := tri φ hik hi hk
    obtain ⟨-, c2, -, -⟩ := tri φ hil hi hl
    obtain ⟨-, d2, -, -⟩ := tri φ hjk hj hk
    obtain ⟨-, f2, -, -⟩ := tri φ hjl hj hl
    obtain ⟨-, g2, -, -⟩ := tri φ hkl hk hl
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
    simp only [p, N, r, mul_add, mul_sub, a2, b2, c2, d2, f2, g2, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12]
    abel
  rw [key, add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul,
    N_sq φ hij hik hil hjk hjl hkl]
  simp only [add_mul, sub_mul, mul_assoc, e1, e2, e3]
  simp only [sub_self, add_zero, mul_zero, smul_zero, smul_smul]
  norm_num

end four

end ring

end Octopus.Short
