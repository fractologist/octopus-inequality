/-
Copyright (c) 2026 Joe P. Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe P. Chen
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Abel

/-!
# Transpositions in a ring

Definitions for the short proof of the octopus inequality, and the relations between transpositions.
Everything takes place in a ring `R` with a homomorphism `φ` from the permutations of `W`.
-/

namespace Octopus.Short

section ring
variable {W R : Type*} [DecidableEq W] [Ring R] (φ : Equiv.Perm W →* R)

/-- The image of a transposition. -/
def τ (i j : W) : R := φ (Equiv.swap i j)

theorem τ_self (i : W) : τ φ i i = 1 := by
  rw [τ, Equiv.swap_self]; exact map_one φ

theorem τ_comm (i j : W) : τ φ i j = τ φ j i := by rw [τ, τ, Equiv.swap_comm]

theorem τ_sq (i j : W) : τ φ i j * τ φ i j = 1 := by
  rw [τ, ← map_mul, Equiv.swap_mul_self, map_one]

theorem τ_disj {i j k l : W} (h1 : i ≠ k) (h2 : i ≠ l) (h3 : j ≠ k) (h4 : j ≠ l) :
    τ φ k l * τ φ i j = τ φ i j * τ φ k l := by
  rw [τ, τ, ← map_mul, ← map_mul, Equiv.mul_swap_eq_swap_mul,
    Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]

/-- Conjugation of one transposition by another. -/
theorem τ_conj {i j k : W} (h1 : i ≠ k) (h2 : j ≠ k) :
    τ φ i j * τ φ i k = τ φ j k * τ φ i j := by
  rw [τ, τ, τ, ← map_mul, ← map_mul, Equiv.mul_swap_eq_swap_mul, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne h1.symm h2.symm]

/-- The three ways to write each of the two 3-cycles on `i, j, k`. -/
theorem tri {i j k : W} (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) :
    τ φ j k * τ φ i k = τ φ i j * τ φ j k ∧ τ φ i k * τ φ i j = τ φ i j * τ φ j k ∧
    τ φ i k * τ φ j k = τ φ j k * τ φ i j ∧ τ φ i j * τ φ i k = τ φ j k * τ φ i j := by
  refine ⟨?_, ?_, ?_, τ_conj φ h2 h3⟩
  · have := τ_conj φ (i := k) (j := j) (k := i) h2.symm h1.symm
    rwa [τ_comm φ k j, τ_comm φ k i, τ_comm φ j i] at this
  · have := τ_conj φ (i := i) (j := k) (k := j) h1 h3.symm
    rw [this, τ_comm φ k j]
    have := τ_conj φ (i := k) (j := j) (k := i) h2.symm h1.symm
    rwa [τ_comm φ k j, τ_comm φ k i, τ_comm φ j i] at this
  · have := τ_conj φ (i := k) (j := i) (k := j) h3.symm h1
    rw [τ_comm φ k i, τ_comm φ k j] at this
    rw [this]
    have := τ_conj φ (i := i) (j := j) (k := k) h2 h3
    rw [← this]

/-- `2` on the diagonal and `1` off it. -/
def cc (i j : W) : ℤ := if i = j then 2 else 1

/-- `(1 - (i x)) + (1 - (j x)) - (1 - (i j))`; `x` is the center. -/
def d (x i j : W) : R := 1 - τ φ i x - τ φ j x + τ φ i j

/-- `2 c_{ij} d_{kl} + 2 c_{kl} d_{ij} - (d_{ij} d_{kl} + d_{kl} d_{ij})` -/
def B (x i j k l : W) : R :=
  (2 * cc i j) • d φ x k l + (2 * cc k l) • d φ x i j - (d φ x i j * d φ x k l + d φ x k l * d φ x i j)

/-- The sum of `B` over the three pairings of the four legs. -/
def Q (x i j k l : W) : R := B φ x i j k l + B φ x i k j l + B φ x i l j k

/-- The sum of the Klein four-group on `i, j, k, l`. -/
def N (i j k l : W) : R := 1 + τ φ i j * τ φ k l + τ φ i k * τ φ j l + τ φ i l * τ φ j k

/-- The sum of the two 3-cycles on `i, j, k`. -/
def r (i j k : W) : R := τ φ i j * τ φ j k + τ φ j k * τ φ i j

/-- `12 P`, where `P` is the average of the Klein four-group minus that of the alternating group. -/
def p (i j k l : W) : R := (2:ℤ) • N φ i j k l - (r φ i j k + r φ i j l + r φ i k l + r φ j k l)

end ring

end Octopus.Short
