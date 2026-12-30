/-
Copyright (c) 2026 Joe P. Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe P. Chen
-/
import Octopus.Short.Main

/-!
# Equality in the octopus inequality, and the size of the difference

Let `D = ∑ w_i w_j d_{ij}`, `C = ∑ w_i`, and `K = C² + ∑ w_i²`. The difference of the two sides of the
octopus inequality is `⟨f, D f⟩ / C`.

* Equality holds if and only if `D f = 0`.
* `|D f|² / (2 K) ≤ ⟨f, D f⟩ ≤ 2 K |f|²`.
* If all weights are positive, then `|D f|² = 2 K ⟨f, D f⟩` if and only if `p` on `{i, k, l, x}`
  annihilates `f` for all distinct legs `i, k, l`. In particular, this is necessary for equality.
  In terms of representations, it says that only the hooks contribute to `f`.
-/

namespace Octopus.Short

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The right side minus the left side of the octopus inequality. -/
noncomputable def defect (x : W) (c : W → ℝ) (f : Equiv.Perm W → ℝ) : ℝ :=
  ∑ y ∈ univ.erase x, c y * transpEnergy f x y -
    (1 / 2 : ℝ) * (∑ y ∈ univ.erase x, ∑ z ∈ (univ.erase x).erase y,
        c y * c z * transpEnergy f y z) / (∑ y ∈ univ.erase x, c y)

theorem eq_zero_of_ip_self {f : Fn W} (h : ip f f = 0) : f = 0 := by
  funext σ
  have := (sum_eq_zero_iff_of_nonneg fun τ _ => mul_self_nonneg (f τ)).1 h σ (mem_univ σ)
  exact mul_self_eq_zero.1 this

theorem mul_defect (x : W) (c : W → ℝ) (f : Fn W) (hpos : 0 < ∑ y ∈ univ.erase x, c y) :
    (∑ y ∈ univ.erase x, c y) * defect x c f = ip f (Dop x c f) := by
  rw [ip_Dop_eq, defect, mul_sub, mul_div_cancel₀ _ hpos.ne']

/-- **Equality.** The two sides of the octopus inequality agree if and only if `D f = 0`. -/
theorem octopus_eq_iff (x : W) (c : W → ℝ) (f : Equiv.Perm W → ℝ) (hc : ∀ y, 0 ≤ c y)
    (hpos : 0 < ∑ y ∈ univ.erase x, c y) :
    (1 / 2 : ℝ) * (∑ y ∈ univ.erase x, ∑ z ∈ (univ.erase x).erase y,
        c y * c z * transpEnergy f y z) / (∑ y ∈ univ.erase x, c y) =
      ∑ y ∈ univ.erase x, c y * transpEnergy f x y ↔ Dop x c f = 0 := by
  have h := mul_defect x c f hpos
  constructor
  · intro he
    have h0 : defect x c f = 0 := by rw [defect, he, sub_self]
    rw [h0, mul_zero] at h
    have h1 := normSq_Dop_le x c f hc
    rw [← h, mul_zero, mul_zero] at h1
    exact eq_zero_of_ip_self (le_antisymm h1 (ip_self_nonneg _))
  · intro hD
    have h0 : ip f (0 : Fn W) = 0 := by simp [ip]
    rw [hD, h0] at h
    have h2 := (mul_eq_zero.1 h).resolve_left hpos.ne'
    rw [defect] at h2
    linarith

/-- Lower bound for the difference. -/
theorem defect_ge (x : W) (c : W → ℝ) (f : Fn W) (hc : ∀ y, 0 ≤ c y)
    (hpos : 0 < ∑ y ∈ univ.erase x, c y) :
    ip (Dop x c f) (Dop x c f) / (2 * Kc x c) ≤ (∑ y ∈ univ.erase x, c y) * defect x c f := by
  have hK := Kc_pos x c hc hpos
  rw [mul_defect x c f hpos, div_le_iff₀ (by linarith)]
  linarith [normSq_Dop_le x c f hc]

/-- Upper bound for the difference. -/
theorem defect_le (x : W) (c : W → ℝ) (f : Fn W) (hc : ∀ y, 0 ≤ c y)
    (hpos : 0 < ∑ y ∈ univ.erase x, c y) :
    (∑ y ∈ univ.erase x, c y) * defect x c f ≤ 2 * Kc x c * ip f f := by
  have hK := Kc_pos x c hc hpos
  rw [mul_defect x c f hpos]
  have h1 := normSq_Dop_le x c f hc
  have h2 := ip_self_nonneg ((2 * Kc x c) • f - Dop x c f)
  rw [ip_sub_left, ip_sub_right, ip_sub_right, ip_smul_left, ip_smul_left, ip_smul_right,
    ip_smul_right, ip_comm (Dop x c f) f] at h2
  have h3 : 0 ≤ (2 * Kc x c) * (2 * Kc x c * ip f f - ip f (Dop x c f)) := by nlinarith
  linarith [nonneg_of_mul_nonneg_right h3 (by linarith)]

theorem p_apply_eq_zero {i j k l : W} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) {f : Fn W} (h : ip f (p rho i j k l f) = 0) :
    p rho i j k l f = 0 := by
  have h1 := four_ip_p hij hik hil hjk hjl hkl f
  rw [ip_zsmul_right, h, mul_zero] at h1
  have h2 : N rho i j k l ((s i j - s i k) f) = 0 := eq_zero_of_ip_self h1.symm
  have h3 : ((4 : ℤ) • p rho i j k l) f = 0 := by
    rw [four_p hij hik hil hjk hjl hkl]
    change (s i j - s i k) (N rho i j k l (N rho i j k l ((s i j - s i k) f))) = 0
    rw [h2, map_zero, map_zero]
  rw [LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul ℝ] at h3
  funext σ
  have h4 : ((4 : ℤ) : ℝ) * p rho i j k l f σ = 0 := congrFun h3 σ
  exact (mul_eq_zero.1 h4).resolve_left (by norm_num)

/-- For positive weights, `|D f|² = 2 K ⟨f, D f⟩` if and only if `f` is annihilated by `p` on every
four-point set that contains the center. -/
theorem normSq_Dop_eq_iff (x : W) (c : W → ℝ) (f : Fn W) (hc : ∀ y, 0 < c y) :
    ip (Dop x c f) (Dop x c f) = 2 * (Kc x c * ip f (Dop x c f)) ↔
      ∀ i k l : W, i ≠ x → k ≠ x → l ≠ x → i ≠ k → i ≠ l → k ≠ l → p rho i k l x f = 0 := by
  have hc' : ∀ y, 0 ≤ c y := fun y => (hc y).le
  have hS := S4_Q x c f
  have h0 : ip f (0 : Fn W) = 0 := by simp [ip]
  constructor
  · intro h i k l hi hk hl hik hil hkl
    have hz : S4 (univ.erase x) c (fun i j k l => ip f (Q rho x i j k l f)) = 0 := by
      rw [hS]; linarith
    have mi := mem_erase.2 ⟨hi, mem_univ i⟩
    have mk := mem_erase.2 ⟨hk, mem_univ k⟩
    have ml := mem_erase.2 ⟨hl, mem_univ l⟩
    rw [S4, sum_eq_zero_iff_of_nonneg fun i hi => sum_nonneg fun j hj => sum_nonneg fun k hk =>
      sum_nonneg fun l hl => term_nonneg hc' f hi hj hk hl] at hz
    have hz := hz i mi
    rw [sum_eq_zero_iff_of_nonneg fun j hj => sum_nonneg fun k hk =>
      sum_nonneg fun l hl => term_nonneg hc' f mi hj hk hl] at hz
    have hz := hz i mi
    rw [sum_eq_zero_iff_of_nonneg fun k hk =>
      sum_nonneg fun l hl => term_nonneg hc' f mi mi hk hl] at hz
    have hz := hz k mk
    rw [sum_eq_zero_iff_of_nonneg fun l hl => term_nonneg hc' f mi mi mk hl] at hz
    have hz := hz l ml
    have hw : c i * c i * c k * c l ≠ 0 :=
      (mul_pos (mul_pos (mul_pos (hc i) (hc i)) (hc k)) (hc l)).ne'
    have hq := (mul_eq_zero.1 hz).resolve_left hw
    rw [Q_iikl rho hi hk hl hik hil hkl, ip_zsmul_right] at hq
    exact p_apply_eq_zero hik hil hi hkl hk hl ((mul_eq_zero.1 hq).resolve_left (by norm_num))
  · intro h
    -- every `Q` has value at most zero on `f`
    have pair : ∀ i k l : W, i ≠ x → k ≠ x → l ≠ x → ip f (Q rho x i i k l f) ≤ 0 := by
      intro i k l hi hk hl
      have z : ip f ((0 : Module.End ℝ (Fn W)) f) ≤ 0 := h0.le
      rcases eq_or_ne i k with rfl | hik
      · rcases eq_or_ne i l with rfl | hil
        · rwa [Q_iiii]
        · rwa [Q_iiil rho hi hl hil]
      rcases eq_or_ne i l with rfl | hil
      · rwa [Q_swap34, Q_iiil rho hi hk hik]
      rcases eq_or_ne k l with rfl | hkl
      · rwa [Q_iikk rho hi hk hik]
      rw [Q_iikl rho hi hk hl hik hil hkl, ip_zsmul_right, h i k l hi hk hl hik hil hkl, h0, mul_zero]
    have all : ∀ i j k l : W, i ≠ x → j ≠ x → k ≠ x → l ≠ x → ip f (Q rho x i j k l f) ≤ 0 := by
      intro i j k l hi hj hk hl
      rcases eq_or_ne i j with rfl | hij
      · exact pair _ _ _ hi hk hl
      rcases eq_or_ne i k with rfl | hik
      · rw [← Q_swap23]; exact pair _ _ _ hi hj hl
      rcases eq_or_ne i l with rfl | hil
      · rw [← Q_swap34, ← Q_swap23]; exact pair _ _ _ hi hj hk
      rcases eq_or_ne j k with rfl | hjk
      · rw [← Q_swap12, ← Q_swap23]; exact pair _ _ _ hj hi hl
      rcases eq_or_ne j l with rfl | hjl
      · rw [← Q_swap12, ← Q_swap34, ← Q_swap23]; exact pair _ _ _ hj hi hk
      rcases eq_or_ne k l with rfl | hkl
      · rw [← Q_swap23, ← Q_swap12, ← Q_swap34, ← Q_swap23]; exact pair _ _ _ hk hi hj
      rw [Q_distinct rho hi hj hk hl hij hik hil hjk hjl hkl, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
        h i j k hi hj hk hij hik hjk, h i j l hi hj hl hij hil hjl, h i k l hi hk hl hik hil hkl,
        h j k l hj hk hl hjk hjl hkl, add_zero, add_zero, add_zero, ip_sub_right, h0]
      linarith [p_nonneg hij hik hil hjk hjl hkl f]
    have hle : S4 (univ.erase x) c (fun i j k l => ip f (Q rho x i j k l f)) ≤ 0 :=
      sum_nonpos fun i hi => sum_nonpos fun j hj => sum_nonpos fun k hk => sum_nonpos fun l hl =>
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg (mul_nonneg (hc' _) (hc' _)) (hc' _)) (hc' _))
          (all i j k l (mem_erase.1 hi).1 (mem_erase.1 hj).1 (mem_erase.1 hk).1 (mem_erase.1 hl).1)
    rw [hS] at hle
    linarith [normSq_Dop_le x c f hc']

/-- For positive weights, equality forces `p` on every four-point set with the center to vanish. -/
theorem p_eq_zero_of_octopus_eq (x : W) (c : W → ℝ) (f : Fn W) (hc : ∀ y, 0 < c y)
    (h : Dop x c f = 0) {i k l : W} (hi : i ≠ x) (hk : k ≠ x) (hl : l ≠ x) (hik : i ≠ k)
    (hil : i ≠ l) (hkl : k ≠ l) : p rho i k l x f = 0 := by
  refine (normSq_Dop_eq_iff x c f hc).1 ?_ i k l hi hk hl hik hil hkl
  have h0 : ip f (0 : Fn W) = 0 := by simp [ip]
  have h1 : ip (0 : Fn W) 0 = 0 := by simp [ip]
  rw [h, h0, h1, mul_zero, mul_zero]

end Octopus.Short
