/-
Copyright (c) 2026 Joe P. Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe P. Chen
-/
import Octopus.Short.Table
import Octopus.Short.Klein
import Octopus.Short.Action
import Mathlib.Tactic.LinearCombination

/-!
# The octopus inequality, short proof

`Q` is positive semidefinite for all legs. By the table of `Q` there are two cases. For three
different legs, `Q = 2 p`, and `p = N ((i j) - (i k))²` is positive. For four different legs,
`Q N = 0`, so `Q` may be tested on functions of the form `(4 - N) f`. There `p` on the legs vanishes,
and `Q` is a sum of positive terms.
-/

namespace Octopus.Short

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

section four

variable {i j k l : W} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
  (hkl : k ≠ l)

include hij hik hil hjk hjl hkl

theorem sym_N : Sym (N rho i j k l) :=
  ((sym_one.add ((sym_s i j).mul (sym_s k l) (τ_disj rho hik hil hjk hjl).symm)).add
    ((sym_s i k).mul (sym_s j l) (τ_disj rho hij hil hjk.symm hkl).symm)).add
    ((sym_s i l).mul (sym_s j k) (τ_disj rho hij hik hjl.symm hkl.symm).symm)

omit [Fintype W] in
/-- `4 p = δ N N δ` with `δ = (i j) - (i k)` -/
theorem four_p : (4 : ℤ) • p rho i j k l =
    (s i j - s i k) * (N rho i j k l * (N rho i j k l * (s i j - s i k))) := by
  have hc : (s i j - s i k) * N rho i j k l = N rho i j k l * (s i j - s i k) := by
    rw [sub_mul, mul_sub, N_comm rho hij hik hil hjk hjl hkl, N_comm' rho hij hik hil hjk hjl hkl]
  rw [← mul_assoc, hc, p_eq rho hij hik hil hjk hjl hkl, ← smul_mul_assoc,
    ← N_sq rho hij hik hil hjk hjl hkl, mul_assoc, mul_assoc, ← mul_assoc (s i j - s i k), hc,
    mul_assoc]

/-- `4 ⟨f, p f⟩ = |N ((i j) - (i k)) f|²` -/
theorem four_ip_p (f : Fn W) : ip f (((4 : ℤ) • p rho i j k l) f) =
    ip ((N rho i j k l * (s i j - s i k)) f) ((N rho i j k l * (s i j - s i k)) f) := by
  have hN := sym_N hij hik hil hjk hjl hkl
  have hD : Sym (s i j - s i k) := (sym_s i j).sub (sym_s i k)
  rw [four_p hij hik hil hjk hjl hkl]
  change ip f ((s i j - s i k) (N rho i j k l (N rho i j k l ((s i j - s i k) f)))) =
    ip (N rho i j k l ((s i j - s i k) f)) (N rho i j k l ((s i j - s i k) f))
  rw [hN, hD]

theorem p_nonneg (f : Fn W) : 0 ≤ ip f (p rho i j k l f) := by
  have h3 : 0 ≤ ip f (((4 : ℤ) • p rho i j k l) f) :=
    four_ip_p hij hik hil hjk hjl hkl f ▸ ip_self_nonneg _
  rw [ip_zsmul_right] at h3
  exact nonneg_of_mul_nonneg_right h3 (by norm_num)

theorem Q_nonneg_distinct {x : W} (hi : i ≠ x) (hj : j ≠ x) (hk : k ≠ x) (hl : l ≠ x) (f : Fn W) :
    0 ≤ ip f (Q rho x i j k l f) := by
  have hQ := Q_distinct rho hi hj hk hl hij hik hil hjk hjl hkl
  have hQN := Q_mul_N rho hij hik hil hjk hjl hkl hi hj hk hl
  rw [← hQ] at hQN
  set A := Q rho x i j k l with hA
  set n := N rho i j k l with hn
  have hsA : Sym A := sym_Q x i j k l
  have hAn : A (n f) = 0 := LinearMap.congr_fun hQN f
  set h : Fn W := (4 : ℝ) • f - n f with hh
  have h1 : A h = (4 : ℝ) • A f := by rw [hh, map_sub, map_smul, hAn, sub_zero]
  have h2 : ip h (A h) = 16 * ip f (A f) := by
    rw [h1, ip_smul_right, hh, ip_sub_left, ip_smul_left, ← hsA (n f) f, hAn]
    have : ip (0 : Fn W) f = 0 := by simp [ip]
    rw [this]; ring
  have h3 : p rho i j k l h = 0 := by
    have h4 : p rho i j k l (n f) = (4 : ℤ) • p rho i j k l f :=
      LinearMap.congr_fun (p_mul_N rho hij hik hil hjk hjl hkl) f
    rw [hh, map_sub, map_smul, h4, ← Int.cast_smul_eq_zsmul ℝ]
    norm_num
  have h5 : ip h (A h) = ip h (p rho i j k x h) + ip h (p rho i j l x h) + ip h (p rho i k l x h) +
      ip h (p rho j k l x h) := by
    have h6 : ip h (0 : Fn W) = 0 := by simp [ip]
    rw [hQ, LinearMap.sub_apply, h3, sub_zero, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.add_apply, ip_add_right, ip_add_right, ip_add_right]
  have := p_nonneg hij hik hi hjk hj hk h
  have := p_nonneg hij hil hi hjl hj hl h
  have := p_nonneg hik hil hi hkl hk hl h
  have := p_nonneg hjk hjl hj hkl hk hl h
  linarith

end four

/-- `Q` is positive semidefinite if the first two legs coincide. -/
theorem Q_nonneg_pair {x i k l : W} (hi : i ≠ x) (hk : k ≠ x) (hl : l ≠ x) (f : Fn W) :
    0 ≤ ip f (Q rho x i i k l f) := by
  have h0 : ip f ((0 : Module.End ℝ (Fn W)) f) = 0 := by simp [ip]
  rcases eq_or_ne i k with rfl | hik
  · rcases eq_or_ne i l with rfl | hil
    · rw [Q_iiii, h0]
    · rw [Q_iiil rho hi hl hil, h0]
  rcases eq_or_ne i l with rfl | hil
  · rw [Q_swap34, Q_iiil rho hi hk hik, h0]
  rcases eq_or_ne k l with rfl | hkl
  · rw [Q_iikk rho hi hk hik, h0]
  rw [Q_iikl rho hi hk hl hik hil hkl, ip_zsmul_right]
  exact mul_nonneg (by norm_num) (p_nonneg hik hil hi hkl hk hl f)

/-- `Q` is positive semidefinite for all legs. -/
theorem Q_nonneg {x i j k l : W} (hi : i ≠ x) (hj : j ≠ x) (hk : k ≠ x) (hl : l ≠ x) (f : Fn W) :
    0 ≤ ip f (Q rho x i j k l f) := by
  rcases eq_or_ne i j with rfl | hij
  · exact Q_nonneg_pair hi hk hl f
  rcases eq_or_ne i k with rfl | hik
  · rw [← Q_swap23]; exact Q_nonneg_pair hi hj hl f
  rcases eq_or_ne i l with rfl | hil
  · rw [← Q_swap34, ← Q_swap23]; exact Q_nonneg_pair hi hj hk f
  rcases eq_or_ne j k with rfl | hjk
  · rw [← Q_swap12, ← Q_swap23]; exact Q_nonneg_pair hj hi hl f
  rcases eq_or_ne j l with rfl | hjl
  · rw [← Q_swap12, ← Q_swap34, ← Q_swap23]; exact Q_nonneg_pair hj hi hk f
  rcases eq_or_ne k l with rfl | hkl
  · rw [← Q_swap23, ← Q_swap12, ← Q_swap34, ← Q_swap23]; exact Q_nonneg_pair hk hi hj f
  exact Q_nonneg_distinct hij hik hil hjk hjl hkl hi hj hk hl f

/-! ### Conclusion -/

/-- `⟨f, d_{ij} f⟩` -/
noncomputable def u (x : W) (f : Fn W) (i j : W) : ℝ := ip f (d rho x i j f)

theorem ip_B (x i j k l : W) (f : Fn W) : ip f (B rho x i j k l f) =
    2 * (cc i j : ℝ) * u x f k l + 2 * (cc k l : ℝ) * u x f i j -
      2 * ip (d rho x i j f) (d rho x k l f) := by
  rw [B, LinearMap.sub_apply, LinearMap.add_apply, ip_sub_right, ip_add_right, ip_zsmul_right,
    ip_zsmul_right]
  change _ - ip f (d rho x i j (d rho x k l f) + d rho x k l (d rho x i j f)) = _
  have h1 : ip f (d rho x i j (d rho x k l f)) = ip (d rho x i j f) (d rho x k l f) :=
    (sym_d x i j _ _).symm
  have h2 : ip f (d rho x k l (d rho x i j f)) = ip (d rho x i j f) (d rho x k l f) :=
    (sym_d x k l _ _).symm.trans (ip_comm _ _)
  rw [ip_add_right, h1, h2, u, u]
  push_cast
  ring

theorem ip_s (f : Fn W) (i j : W) : 2 * ip f (s i j f) = 2 * ip f f - transpEnergy f i j := by
  have h : ∑ σ, f (σ * Equiv.swap i j) ^ 2 = ∑ σ, f σ ^ 2 :=
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun _ => rfl
  have h2 : transpEnergy f i j = 2 * ∑ σ, f σ ^ 2 - 2 * ∑ σ, f σ * f (σ * Equiv.swap i j) := by
    calc transpEnergy f i j = ∑ σ, (f (σ * Equiv.swap i j) ^ 2 + f σ ^ 2 -
          2 * (f σ * f (σ * Equiv.swap i j))) := sum_congr rfl fun σ _ => by ring
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib, h, ← mul_sum]; ring
  have h3 : ip f f = ∑ σ, f σ ^ 2 := sum_congr rfl fun σ _ => (sq (f σ)).symm
  have h4 : ip f (s i j f) = ∑ σ, f σ * f (σ * Equiv.swap i j) := rfl
  rw [h2, h3, h4]; ring

theorem two_u (x : W) (f : Fn W) (i j : W) :
    2 * u x f i j = transpEnergy f i x + transpEnergy f j x - transpEnergy f i j := by
  have h : u x f i j = ip f f - ip f (s i x f) - ip f (s j x f) + ip f (s i j f) := by
    rw [u, d, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sub_apply, ip_add_right,
      ip_sub_right, ip_sub_right]
    rfl
  linarith [ip_s f i x, ip_s f j x, ip_s f i j]

/-- `D = ∑ w_i w_j d_{ij}` -/
noncomputable def Dop (x : W) (w : W → ℝ) : Module.End ℝ (Fn W) :=
  ∑ i ∈ univ.erase x, ∑ j ∈ univ.erase x, (w i * w j) • d rho x i j

/-- `K = ∑ w_i w_j c_{ij} = (∑ w_i)² + ∑ w_i²` -/
noncomputable def Kc (x : W) (w : W → ℝ) : ℝ :=
  ∑ i ∈ univ.erase x, ∑ j ∈ univ.erase x, w i * w j * (cc i j : ℝ)

theorem Dop_apply (x : W) (w : W → ℝ) (f : Fn W) :
    Dop x w f = ∑ i ∈ univ.erase x, ∑ j ∈ univ.erase x, (w i * w j) • d rho x i j f := by
  let e : Module.End ℝ (Fn W) →+ Fn W :=
    { toFun := fun A => A f, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change e (Dop x w) = _
  rw [Dop, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum]
  rfl

theorem ip_Dop (x : W) (w : W → ℝ) (f : Fn W) : ip f (Dop x w f) =
    ∑ k ∈ univ.erase x, ∑ l ∈ univ.erase x, w k * w l * u x f k l := by
  simp only [Dop_apply, ip_sum_right, ip_smul_right, u]

/-- `∑ w_i w_j w_k w_l ⟨f, B_{ij|kl} f⟩ = 4 K ⟨f, D f⟩ - 2 |D f|²` -/
theorem S4_B (x : W) (w : W → ℝ) (f : Fn W) :
    S4 (univ.erase x) w (fun i j k l => ip f (B rho x i j k l f)) =
      4 * (Kc x w * ip f (Dop x w f)) - 2 * ip (Dop x w f) (Dop x w f) := by
  rw [ip_Dop, Dop_apply, Kc]
  set s := (univ : Finset W).erase x with hs
  set F : W → W → W → W → ℝ := fun i j k l => ip f (B rho x i j k l f) with hF
  let v : Fn W := ∑ i ∈ s, ∑ j ∈ s, (w i * w j) • d rho x i j f
  have hv : ip v v = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s,
      w i * w j * w k * w l * ip (d rho x i j f) (d rho x k l f) := by
    simp only [v, ip_sum_left, ip_sum_right, ip_smul_left, ip_smul_right]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
      rw [ip_comm (d rho x k l f)]; ring
  set K := ∑ i ∈ s, ∑ j ∈ s, w i * w j * (cc i j : ℝ) with hK
  set U := ∑ k ∈ s, ∑ l ∈ s, w k * w l * u x f k l with hU
  have e1 : K * U = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s,
      w i * w j * (cc i j : ℝ) * (w k * w l * u x f k l) := by
    simp only [hK, hU, sum_mul]; simp only [mul_sum]
  have e2 : U * K = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s,
      w i * w j * u x f i j * (w k * w l * (cc k l : ℝ)) := by
    simp only [hK, hU, sum_mul]; simp only [mul_sum]
  have hT : S4 s w F = 2 * (K * U) + 2 * (U * K) - 2 * ip v v := by
    rw [hv, e1, e2, S4]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => by rw [hF]; simp only [ip_B]; ring
  rw [mul_comm U K] at hT
  rw [hT]; ring

theorem S4_Q (x : W) (w : W → ℝ) (f : Fn W) :
    S4 (univ.erase x) w (fun i j k l => ip f (Q rho x i j k l f)) =
      12 * (Kc x w * ip f (Dop x w f)) - 6 * ip (Dop x w f) (Dop x w f) := by
  have h : (fun i j k l => ip f (Q rho x i j k l f)) = fun i j k l =>
      ip f (B rho x i j k l f) + ip f (B rho x i k j l f) + ip f (B rho x i l j k f) := by
    funext i j k l
    rw [Q, LinearMap.add_apply, LinearMap.add_apply, ip_add_right, ip_add_right]
  rw [h, S4_three (univ.erase x) w fun i j k l => ip f (B rho x i j k l f), S4_B]
  ring

theorem term_nonneg {x : W} {w : W → ℝ} (hw : ∀ y, 0 ≤ w y) (f : Fn W) {i j k l : W}
    (hi : i ∈ univ.erase x) (hj : j ∈ univ.erase x) (hk : k ∈ univ.erase x)
    (hl : l ∈ univ.erase x) : 0 ≤ w i * w j * w k * w l * ip f (Q rho x i j k l f) :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)) (hw _))
    (Q_nonneg (mem_erase.1 hi).1 (mem_erase.1 hj).1 (mem_erase.1 hk).1 (mem_erase.1 hl).1 f)

/-- `|D f|² ≤ 2 K ⟨f, D f⟩` -/
theorem normSq_Dop_le (x : W) (w : W → ℝ) (f : Fn W) (hw : ∀ y, 0 ≤ w y) :
    ip (Dop x w f) (Dop x w f) ≤ 2 * (Kc x w * ip f (Dop x w f)) := by
  have h : 0 ≤ S4 (univ.erase x) w (fun i j k l => ip f (Q rho x i j k l f)) :=
    sum_nonneg fun i hi => sum_nonneg fun j hj => sum_nonneg fun k hk => sum_nonneg fun l hl =>
      term_nonneg hw f hi hj hk hl
  rw [S4_Q] at h
  linarith

/-- The constant is positive. -/
theorem Kc_pos (x : W) (c : W → ℝ) (hc : ∀ y, 0 ≤ c y) (hpos : 0 < ∑ y ∈ univ.erase x, c y) :
    0 < Kc x c := by
  rw [Kc]
  set s := (univ : Finset W).erase x with hs
  set C := ∑ y ∈ s, c y with hC
  have h1 : C * C ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * (cc i j : ℝ) := by
    rw [hC, sum_mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have h2 : (1 : ℝ) ≤ (cc i j : ℝ) := by unfold cc; split_ifs <;> norm_num
    nlinarith [mul_nonneg (hc i) (hc j)]
  exact lt_of_lt_of_le (mul_pos hpos hpos) h1

/-- `⟨f, D f⟩` is the difference of the two sides after multiplication by `∑ c_y`. -/
theorem ip_Dop_eq (x : W) (c : W → ℝ) (f : Fn W) : ip f (Dop x c f) =
    (∑ y ∈ univ.erase x, c y) * ∑ y ∈ univ.erase x, c y * transpEnergy f x y -
      (1 / 2 : ℝ) * ∑ y ∈ univ.erase x, ∑ z ∈ (univ.erase x).erase y,
        c y * c z * transpEnergy f y z := by
  rw [ip_Dop]
  set s := (univ : Finset W).erase x with hs
  set C := ∑ y ∈ s, c y with hC
  have hcomm : ∀ y, transpEnergy f x y = transpEnergy f y x := fun y => by
    simp only [transpEnergy, Equiv.swap_comm x y]
  have hdiag : ∀ y, transpEnergy f y y = 0 := fun y => by
    simp [transpEnergy, Equiv.swap_self, ← Equiv.Perm.one_def]
  -- the diagonal terms vanish
  have hE : ∀ y ∈ s, ∑ z ∈ s.erase y, c y * c z * transpEnergy f y z =
      ∑ z ∈ s, c y * c z * transpEnergy f y z := fun y _ => by
    refine sum_subset (erase_subset _ _) fun z hz hz' => ?_
    have : z = y := by by_contra h; exact hz' (mem_erase.2 ⟨h, hz⟩)
    rw [this, hdiag, mul_zero]
  rw [sum_congr rfl hE]
  have h2U : 2 * ∑ k ∈ s, ∑ l ∈ s, c k * c l * u x f k l =
      2 * (C * ∑ y ∈ s, c y * transpEnergy f x y) - ∑ y ∈ s, ∑ z ∈ s, c y * c z * transpEnergy f y z := by
    have e1 : ∑ k ∈ s, ∑ l ∈ s, c k * c l * transpEnergy f k x =
        C * ∑ y ∈ s, c y * transpEnergy f x y := by
      rw [mul_comm, hC, sum_mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hcomm k]; ring
    have e2 : ∑ k ∈ s, ∑ l ∈ s, c k * c l * transpEnergy f l x =
        C * ∑ y ∈ s, c y * transpEnergy f x y := by
      rw [hC, sum_mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hcomm l]; ring
    have e3 : 2 * ∑ k ∈ s, ∑ l ∈ s, c k * c l * u x f k l =
        ∑ k ∈ s, ∑ l ∈ s, c k * c l * transpEnergy f k x +
        ∑ k ∈ s, ∑ l ∈ s, c k * c l * transpEnergy f l x -
        ∑ k ∈ s, ∑ l ∈ s, c k * c l * transpEnergy f k l := by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      linear_combination (c k * c l) * two_u x f k l
    rw [e3, e1, e2]; ring
  linarith

/-- **The octopus inequality** for a center `x` and nonnegative weights with positive sum. -/
theorem octopus (x : W) (c : W → ℝ) (f : Equiv.Perm W → ℝ) (hc : ∀ y, 0 ≤ c y)
    (hpos : 0 < ∑ y ∈ univ.erase x, c y) :
    (1 / 2 : ℝ) * (∑ y ∈ univ.erase x, ∑ z ∈ (univ.erase x).erase y,
        c y * c z * transpEnergy f y z) / (∑ y ∈ univ.erase x, c y) ≤
      ∑ y ∈ univ.erase x, c y * transpEnergy f x y := by
  have h1 := normSq_Dop_le x c f hc
  have h2 := ip_self_nonneg (Dop x c f)
  have h3 : 0 ≤ ip f (Dop x c f) :=
    nonneg_of_mul_nonneg_right (by linarith) (Kc_pos x c hc hpos)
  rw [ip_Dop_eq] at h3
  rw [div_le_iff₀ hpos]
  linarith

end Octopus.Short
