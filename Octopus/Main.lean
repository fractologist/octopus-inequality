/-
Copyright (c) 2026 Joe P. Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe P. Chen
-/
import Octopus.Algebra
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The octopus inequality

Caputo, Liggett, and Richthammer, *Proof of Aldous' spectral gap conjecture*, J. Amer. Math. Soc. 23
(2010), Theorem 2.3. The proof adapts Cesi, *A few remarks on the octopus inequality and Aldous'
spectral gap conjecture* (arXiv 1310.6156); the exact identity `Q² = 24 Q` replaces his use of
characters.
-/

namespace Octopus

open Finset MonoidAlgebra

section statement

/-- Transposition energy `∑_σ (f(σ * swap y z) - f σ)²`. -/
def transpEnergy {W : Type*} [Fintype W] [DecidableEq W]
    (f : Equiv.Perm W → ℝ) (y z : W) : ℝ :=
  ∑ σ : Equiv.Perm W, (f (σ * Equiv.swap y z) - f σ) ^ 2

end statement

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

/-- The group algebra acts on functions. -/
noncomputable def act : MonoidAlgebra ℤ (Equiv.Perm W) →ₐ[ℤ] Module.End ℝ (Fn W) :=
  MonoidAlgebra.lift ℤ (Module.End ℝ (Fn W)) (Equiv.Perm W) rho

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

omit [Fintype W] [DecidableEq W] in
theorem act_single (g : Equiv.Perm W) (f : Fn W) : act (single g 1) f = rho g f := by
  rw [act, MonoidAlgebra.lift_single, one_smul]

omit [Fintype W] [DecidableEq W] in
theorem act_zsmul (c : ℤ) (A : MonoidAlgebra ℤ (Equiv.Perm W)) (f : Fn W) :
    act (c • A) f = (c : ℝ) • act A f := by
  rw [map_zsmul, LinearMap.smul_apply, Int.cast_smul_eq_zsmul]

/-- Symmetry of the operator of `A`. -/
def Sym (A : MonoidAlgebra ℤ (Equiv.Perm W)) : Prop := ∀ f g : Fn W, ip (act A f) g = ip f (act A g)

theorem sym_a (i j : W) : Sym (a i j) := by
  intro f g
  rw [a, map_sub, map_one, LinearMap.sub_apply, LinearMap.sub_apply, act_single, act_single,
    ip_sub_left, ip_sub_right, one_apply_eq_self, one_apply_eq_self]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun σ => ?_
  change f (σ * Equiv.swap i j) * g σ = f (σ * Equiv.swap i j) * g (σ * Equiv.swap i j * Equiv.swap i j)
  rw [mul_assoc, Equiv.swap_mul_self, mul_one]

theorem Sym.add {A B : MonoidAlgebra ℤ (Equiv.Perm W)} (hA : Sym A) (hB : Sym B) : Sym (A + B) := by
  intro f g
  rw [map_add, LinearMap.add_apply, LinearMap.add_apply, ip_add_left, ip_add_right, hA, hB]

theorem Sym.sub {A B : MonoidAlgebra ℤ (Equiv.Perm W)} (hA : Sym A) (hB : Sym B) : Sym (A - B) := by
  intro f g
  rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, ip_sub_left, ip_sub_right, hA, hB]

theorem Sym.zsmul {A : MonoidAlgebra ℤ (Equiv.Perm W)} (hA : Sym A) (c : ℤ) : Sym (c • A) := by
  intro f g
  rw [act_zsmul, act_zsmul, ip_smul_left, ip_smul_right, hA]

theorem Sym.symm_mul {A B : MonoidAlgebra ℤ (Equiv.Perm W)} (hA : Sym A) (hB : Sym B) :
    Sym (A * B + B * A) := by
  intro f g
  rw [map_add, map_mul, map_mul]
  simp only [LinearMap.add_apply, mul_apply_eq_comp]
  rw [ip_add_left, ip_add_right, hA, hB, hB, hA, add_comm]

theorem sym_d (x i j : W) : Sym (d x i j) := ((sym_a i x).add (sym_a j x)).sub (sym_a i j)

theorem sym_tt (x i j k l : W) : Sym (t x i j k l + t x k l i j) := by
  have h : t x i j k l + t x k l i j = ((2 * cc i j) • d x k l + (2 * cc k l) • d x i j) -
      (d x i j * d x k l + d x k l * d x i j) := by rw [t, t]; abel
  rw [h]
  exact (((sym_d x k l).zsmul _).add ((sym_d x i j).zsmul _)).sub ((sym_d x i j).symm_mul (sym_d x k l))

theorem sym_Q (x i j k l : W) : Sym (Q x i j k l) := by
  have h : Q x i j k l = (t x i j k l + t x k l i j) + (t x i k j l + t x j l i k) +
      (t x i l j k + t x j k i l) := by rw [Q]; abel
  rw [h]
  exact ((sym_tt x i j k l).add (sym_tt x i k j l)).add (sym_tt x i l j k)

/-- `Q` is positive semidefinite, because it is symmetric and `Q² = 24 Q`. -/
theorem Q_nonneg (x i j k l : W) (hi : i ≠ x) (hj : j ≠ x) (hk : k ≠ x) (hl : l ≠ x) (f : Fn W) :
    0 ≤ ip f (act (Q x i j k l) f) := by
  have h : ip (act (Q x i j k l) f) (act (Q x i j k l) f) = 24 * ip f (act (Q x i j k l) f) := by
    rw [sym_Q, ← mul_apply_eq_comp, ← map_mul, Q_sq x i j k l hi hj hk hl, act_zsmul,
      ip_smul_right]
    norm_num
  have := ip_self_nonneg (act (Q x i j k l) f)
  linarith

/-- `⟨f, d_{ij} f⟩` -/
noncomputable def u (x : W) (f : Fn W) (i j : W) : ℝ := ip f (act (d x i j) f)

/-- The scalar form of `t`. -/
noncomputable def T (x : W) (f : Fn W) (i j k l : W) : ℝ :=
  2 * (cc i j : ℝ) * u x f k l - ip (act (d x i j) f) (act (d x k l) f)

theorem ip_t (x i j k l : W) (f : Fn W) : ip f (act (t x i j k l) f) = T x f i j k l := by
  rw [t, map_sub, LinearMap.sub_apply, ip_sub_right, act_zsmul, ip_smul_right, map_mul,
    mul_apply_eq_comp, ← sym_d x i j f, T, u]
  push_cast
  ring

theorem T_nonneg (x i j k l : W) (hi : i ≠ x) (hj : j ≠ x) (hk : k ≠ x) (hl : l ≠ x) (f : Fn W) :
    0 ≤ T x f i j k l + (T x f k l i j + (T x f i k j l + (T x f j l i k + (T x f i l j k +
      T x f j k i l)))) := by
  have h := Q_nonneg x i j k l hi hj hk hl f
  simpa only [Q, map_add, LinearMap.add_apply, ip_add_right, ip_t] using h

/-! ### Relabeling the fourfold sum -/

/-- The fourfold weighted sum. -/
noncomputable def S4 (s : Finset W) (w : W → ℝ) (F : W → W → W → W → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, w i * w j * w k * w l * F i j k l

omit [Fintype W] [DecidableEq W] in
theorem S4_swap12 (s : Finset W) (w : W → ℝ) (F : W → W → W → W → ℝ) :
    S4 s w (fun i j k l => F j i k l) = S4 s w F := by
  unfold S4; rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => by ring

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
/-- The six pairings have the same weighted sum. -/
theorem S4_six (s : Finset W) (w : W → ℝ) (F : W → W → W → W → ℝ) :
    S4 s w (fun i j k l => F i j k l + (F k l i j + (F i k j l + (F j l i k + (F i l j k +
      F j k i l))))) = 6 * S4 s w F := by
  have h1 : S4 s w (fun i j k l => F i k j l) = S4 s w F := S4_swap23 s w F
  have h2 : S4 s w (fun i j k l => F i l j k) = S4 s w F :=
    (S4_swap34 s w fun i j k l => F i k j l).trans h1
  have h3 : S4 s w (fun i j k l => F j k i l) = S4 s w F :=
    (S4_swap12 s w fun i j k l => F i k j l).trans h1
  have h4 : S4 s w (fun i j k l => F j l i k) = S4 s w F :=
    (S4_swap34 s w fun i j k l => F j k i l).trans h3
  have h5 : S4 s w (fun i j k l => F k l i j) = S4 s w F :=
    (S4_swap23 s w fun i j k l => F j l i k).trans h4
  rw [S4_add, S4_add, S4_add, S4_add, S4_add, h1, h2, h3, h4, h5]
  ring

/-! ### Conclusion -/

theorem ip_a (f : Fn W) (i j : W) : 2 * ip f (act (a i j) f) = transpEnergy f i j := by
  have h : ∑ σ, f (σ * Equiv.swap i j) ^ 2 = ∑ σ, f σ ^ 2 :=
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun _ => rfl
  have h2 : transpEnergy f i j = 2 * ∑ σ, f σ ^ 2 - 2 * ∑ σ, f σ * f (σ * Equiv.swap i j) := by
    calc transpEnergy f i j = ∑ σ, (f (σ * Equiv.swap i j) ^ 2 + f σ ^ 2 -
          2 * (f σ * f (σ * Equiv.swap i j))) := sum_congr rfl fun σ _ => by ring
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib, h, ← mul_sum]; ring
  rw [h2, a, map_sub, map_one, LinearMap.sub_apply, act_single, ip_sub_right, one_apply_eq_self,
    mul_sub]
  congr 2
  exact sum_congr rfl fun σ _ => by ring

theorem two_u (x : W) (f : Fn W) (i j : W) :
    2 * u x f i j = transpEnergy f i x + transpEnergy f j x - transpEnergy f i j := by
  rw [u, d, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, ip_sub_right, ip_add_right,
    ← ip_a, ← ip_a, ← ip_a]
  ring

/-- `(∑ w_i w_j c_{ij}) (∑ w_k w_l ⟨f, d_{kl} f⟩) ≥ 0` -/
theorem weighted_nonneg (x : W) (w : W → ℝ) (f : Fn W) (hw : ∀ y, 0 ≤ w y) :
    0 ≤ (∑ i ∈ univ.erase x, ∑ j ∈ univ.erase x, w i * w j * (cc i j : ℝ)) *
      ∑ k ∈ univ.erase x, ∑ l ∈ univ.erase x, w k * w l * u x f k l := by
  set s := (univ : Finset W).erase x with hs
  have hx : ∀ {y}, y ∈ s → y ≠ x := fun h => (mem_erase.1 h).1
  have h6 : 0 ≤ 6 * S4 s w (T x f) := by
    rw [← S4_six]
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => sum_nonneg fun k hk =>
      sum_nonneg fun l hl => ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)) (hw _))
      (T_nonneg x i j k l (hx hi) (hx hj) (hx hk) (hx hl) f)
  let v : Fn W := ∑ i ∈ s, ∑ j ∈ s, (w i * w j) • act (d x i j) f
  have hv : ip v v = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s,
      w i * w j * w k * w l * ip (act (d x i j) f) (act (d x k l) f) := by
    simp only [v, ip_sum_left, ip_sum_right, ip_smul_left, ip_smul_right]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
      rw [ip_comm (act (d x k l) f)]; ring
  have hT : S4 s w (T x f) = 2 * ((∑ i ∈ s, ∑ j ∈ s, w i * w j * (cc i j : ℝ)) *
      ∑ k ∈ s, ∑ l ∈ s, w k * w l * u x f k l) - ip v v := by
    rw [hv, S4]
    simp only [sum_mul]
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
      sum_congr rfl fun l _ => by rw [T]; ring
  have := ip_self_nonneg v
  linarith

/-- **The octopus inequality** for a center `x` and nonnegative weights with positive sum. -/
theorem octopus (x : W) (c : W → ℝ) (f : Equiv.Perm W → ℝ) (hc : ∀ y, 0 ≤ c y)
    (hpos : 0 < ∑ y ∈ univ.erase x, c y) :
    (1 / 2 : ℝ) * (∑ y ∈ univ.erase x, ∑ z ∈ (univ.erase x).erase y,
        c y * c z * transpEnergy f y z) / (∑ y ∈ univ.erase x, c y) ≤
      ∑ y ∈ univ.erase x, c y * transpEnergy f x y := by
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
  -- the constant is positive
  have hK : 0 < ∑ i ∈ s, ∑ j ∈ s, c i * c j * (cc i j : ℝ) := by
    have h1 : C * C ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * (cc i j : ℝ) := by
      rw [hC, sum_mul_sum]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have h2 : (1 : ℝ) ≤ (cc i j : ℝ) := by unfold cc; split_ifs <;> norm_num
      nlinarith [mul_nonneg (hc i) (hc j)]
    exact lt_of_lt_of_le (mul_pos hpos hpos) h1
  have hU := nonneg_of_mul_nonneg_right (weighted_nonneg x c f hc) hK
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
  rw [div_le_iff₀ hpos]
  linarith

/-- The octopus inequality of Caputo, Liggett, and Richthammer (Theorem 2.3), as one proposition. -/
def OctopusInequality : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (x : W) (c : W → ℝ) (f : Equiv.Perm W → ℝ),
    (∀ y, 0 ≤ c y) → 0 < ∑ y ∈ Finset.univ.erase x, c y →
      (1 / 2 : ℝ) * (∑ y ∈ Finset.univ.erase x, ∑ z ∈ (Finset.univ.erase x).erase y,
          c y * c z * transpEnergy f y z) / (∑ y ∈ Finset.univ.erase x, c y) ≤
        ∑ y ∈ Finset.univ.erase x, c y * transpEnergy f x y

theorem octopusInequality : OctopusInequality := fun _ _ _ x c f hc hpos => octopus x c f hc hpos

end Octopus
