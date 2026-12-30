/-
Copyright (c) 2026 Joe P. Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe P. Chen
-/
import Octopus.Short.Table
import Mathlib.Algebra.Module.LinearMap.End

/-!
# One formula for `Q` that is valid for all legs

Let `P a b c e` be `p` on `{a, b, c, e}` if the four points are distinct, and `0` otherwise. Then
`Q_{ijkl} = P i j k x + P i j l x + P i k l x + P j k l x - P i j k l`, also when some legs coincide.
-/

namespace Octopus.Short

section ring

variable {W R : Type*} [DecidableEq W] [Ring R] (φ : Equiv.Perm W →* R)

/-- `p` on four distinct points, and `0` if two of the points coincide. -/
def P (a b c e : W) : R :=
  if a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e then p φ a b c e else 0

theorem P_of_ne {a b c e : W} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ e) (h4 : b ≠ c) (h5 : b ≠ e)
    (h6 : c ≠ e) : P φ a b c e = p φ a b c e := ite_eq_left ⟨h1, h2, h3, h4, h5, h6⟩

theorem r_swap12 {i j k : W} (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) : r φ j i k = r φ i j k := by
  obtain ⟨a1, a2, a3, a4⟩ := tri φ h1 h2 h3
  simp only [r, τ_comm φ j i, a2, a4]; abel

theorem r_swap23 {i j k : W} (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) : r φ i k j = r φ i j k := by
  obtain ⟨a1, a2, a3, a4⟩ := tri φ h1 h2 h3
  simp only [r, τ_comm φ k j, a1, a3]; abel

theorem P_swap12 (a b c e : W) : P φ b a c e = P φ a b c e := by
  by_cases h : a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    rw [P_of_ne φ h1 h2 h3 h4 h5 h6, P_of_ne φ h1.symm h4 h5 h2 h3 h6]
    have hd := τ_disj φ h2 h3 h4 h5
    have h7 := τ_disj φ h1 h3 h4.symm h6
    have h8 := τ_disj φ h1 h2 h5.symm h6.symm
    simp only [p, N, r_swap12 φ h1 h2 h4, r_swap12 φ h1 h3 h5, τ_comm φ b a, h7, h8]
    abel
  · rw [P, P, ite_eq_right h, ite_eq_right]
    rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact h ⟨h1.symm, h4, h5, h2, h3, h6⟩

theorem P_swap23 (a b c e : W) : P φ a c b e = P φ a b c e := by
  by_cases h : a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    rw [P_of_ne φ h1 h2 h3 h4 h5 h6, P_of_ne φ h2 h1 h3 h4.symm h6 h5]
    simp only [p, N, r_swap23 φ h1 h2 h4, r_swap12 φ h4 h5 h6, τ_comm φ c b]
    abel
  · rw [P, P, ite_eq_right h, ite_eq_right]
    rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact h ⟨h2, h1, h3, h4.symm, h6, h5⟩

theorem P_self12 (a c e : W) : P φ a a c e = 0 := ite_eq_right fun h => h.1 rfl

theorem P_self23 (a b e : W) : P φ a b b e = 0 := ite_eq_right fun h => h.2.2.2.1 rfl

theorem P_self13 (a b e : W) : P φ a b a e = 0 := ite_eq_right fun h => h.2.1 rfl

theorem P_self34 (a b c : W) : P φ a b c c = 0 := ite_eq_right fun h => h.2.2.2.2.2 rfl

theorem P_self14 (a b c : W) : P φ a b c a = 0 := ite_eq_right fun h => h.2.2.1 rfl

theorem P_self24 (a b c : W) : P φ a b c b = 0 := ite_eq_right fun h => h.2.2.2.2.1 rfl

theorem Q_pair {x i k l : W} (hi : i ≠ x) (hk : k ≠ x) (hl : l ≠ x) :
    Q φ x i i k l = (2 : ℤ) • P φ i k l x := by
  rcases eq_or_ne i k with rfl | hik
  · rw [P_self12, smul_zero]
    rcases eq_or_ne i l with rfl | hil
    · exact Q_iiii φ x i
    · exact Q_iiil φ hi hl hil
  rcases eq_or_ne i l with rfl | hil
  · rw [P_self13, smul_zero, Q_swap34]; exact Q_iiil φ hi hk hik
  rcases eq_or_ne k l with rfl | hkl
  · rw [P_self23, smul_zero]; exact Q_iikk φ hi hk hik
  rw [Q_iikl φ hi hk hl hik hil hkl, P_of_ne φ hik hil hi hkl hk hl]

/-- One formula for `Q` that is valid for all legs. -/
theorem Q_eq {x i j k l : W} (hi : i ≠ x) (hj : j ≠ x) (hk : k ≠ x) (hl : l ≠ x) :
    Q φ x i j k l = P φ i j k x + P φ i j l x + P φ i k l x + P φ j k l x - P φ i j k l := by
  rcases eq_or_ne i j with rfl | hij
  · rw [Q_pair φ hi hk hl]; simp only [P_self12]; abel
  rcases eq_or_ne i k with rfl | hik
  · rw [← Q_swap23, Q_pair φ hi hj hl, P_swap12 φ i j l x]; simp only [P_self12, P_self13]; abel
  rcases eq_or_ne i l with rfl | hil
  · rw [← Q_swap34, ← Q_swap23, Q_pair φ hi hj hk, ← P_swap12 φ j k i x, P_swap23 φ k i j x,
      P_swap12 φ i k j x, P_swap23 φ i j k x]
    simp only [P_self13, P_self14]; abel
  rcases eq_or_ne j k with rfl | hjk
  · rw [← Q_swap12, ← Q_swap23, Q_pair φ hj hi hl, P_swap12 φ i j l x]
    simp only [P_self12, P_self23]; abel
  rcases eq_or_ne j l with rfl | hjl
  · rw [← Q_swap12, ← Q_swap34, ← Q_swap23, Q_pair φ hj hi hk, P_swap12 φ i j k x,
      P_swap23 φ i j k x]
    simp only [P_self13, P_self23, P_self24]; abel
  rcases eq_or_ne k l with rfl | hkl
  · rw [← Q_swap23, ← Q_swap12, ← Q_swap34, ← Q_swap23, Q_pair φ hk hi hj, P_swap12 φ i k j x,
      P_swap23 φ i j k x]
    simp only [P_self23, P_self34]; abel
  rw [Q_distinct φ hi hj hk hl hij hik hil hjk hjl hkl, P_of_ne φ hij hik hi hjk hj hk,
    P_of_ne φ hij hil hi hjl hj hl, P_of_ne φ hik hil hi hkl hk hl, P_of_ne φ hjk hjl hj hkl hk hl,
    P_of_ne φ hij hik hil hjk hjl hkl]

end ring

end Octopus.Short
