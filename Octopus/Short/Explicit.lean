/-
Copyright (c) 2026 Joe P. Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe P. Chen
-/
import Octopus.Short.Cases
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The cases of equality in terms of antisymmetric functions

`equality_cases_explicit`: for positive weights, equality holds in the octopus inequality for `f` if and only if `f` is a
linear combination of functions `σ ↦ G (σ⁻¹ a₁, …, σ⁻¹ a_r)`, `r < |W|`, where `G` is antisymmetric, and harmonic at the center in
each variable.
-/

namespace Octopus.Short

open Finset Module

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- `G` changes its sign when two of its arguments are exchanged. -/
def Antisymmetric {r : ℕ} (G : (Fin r → W) → ℝ) : Prop :=
  ∀ (i j : Fin r) (q : Fin r → W), i ≠ j → G (q ∘ Equiv.swap i j) = -G q

/-- As a function of each variable, the value of `G` at `x` is the weighted average of the values at the legs. -/
def HarmonicAt (x : W) (c : W → ℝ) {r : ℕ} (G : (Fin r → W) → ℝ) : Prop :=
  ∀ (k : Fin r) (q : Fin r → W), G (Function.update q k x) =
    (∑ i ∈ univ.erase x, c i * G (Function.update q k i)) / ∑ i ∈ univ.erase x, c i

omit [Fintype W] [DecidableEq W] in
theorem Antisymmetric.sign {r : ℕ} {G : (Fin r → W) → ℝ} (h : Antisymmetric G) (π : Equiv.Perm (Fin r)) :
    ∀ q, G (q ∘ π) = (Equiv.Perm.sign π : ℝ) * G q := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => intro q; simp
  | swap_mul π i j hij ih =>
    intro q
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ih, h i j q hij, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
    push_cast; ring

/-- The pairing with `v`. -/
theorem sum_vec (x : W) (c : W → ℝ) (g : W → ℝ) :
    dot (vec x c) g = ∑ i ∈ univ.erase x, c i * g i - (∑ i ∈ univ.erase x, c i) * g x := by
  simp only [vec, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, dot_e, smul_eq_mul, mul_sub,
    sum_sub_distrib, sum_mul]

theorem harmonicAt_iff (x : W) (c : W → ℝ) (hC : ∑ i ∈ univ.erase x, c i ≠ 0) {r : ℕ} (G : (Fin r → W) → ℝ) :
    HarmonicAt x c G ↔ ∀ (k : Fin r) (q : Fin r → W), dot (vec x c) (fun a => G (Function.update q k a)) = 0 := by
  refine forall_congr' fun k => forall_congr' fun q => ?_
  rw [sum_vec, eq_div_iff hC, sub_eq_zero, mul_comm, eq_comm]

/-- The product of the basis vectors `e_{q 1}, …, e_{q r}`. -/
noncomputable def eM {r : ℕ} (q : Fin r → W) : Ext W :=
  ExteriorAlgebra.ιMulti ℝ r fun k => (Pi.single (q k) 1 : W → ℝ)

/-- The contraction of a harmonic function vanishes. -/
theorem con_sum_eM (v : W → ℝ) : ∀ {r : ℕ} (G : (Fin r → W) → ℝ),
    (∀ (k : Fin r) (q : Fin r → W), dot v (fun a => G (Function.update q k a)) = 0) →
    con v (∑ q, G q • eM q) = 0
  | 0, G, _ => by
    rw [map_sum]
    refine sum_eq_zero fun q _ => ?_
    rw [map_smul, eM, ExteriorAlgebra.ιMulti_zero_apply]
    rw [show con v (1 : Ext W) = 0 from
      CliffordAlgebra.contractLeft_one (Q := (0 : QuadraticForm ℝ (W → ℝ))) (dot v), smul_zero]
  | r + 1, G, h => by
    have h1 : ∑ q, G q • eM q = ∑ a : W, ExteriorAlgebra.ι ℝ (Pi.single a 1 : W → ℝ) *
        ∑ q : Fin r → W, G (Fin.cons a q) • eM q := by
      rw [← (Fin.consEquiv fun _ : Fin (r + 1) => W).sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun q _ => ?_
      rw [mul_smul_comm, eM, ExteriorAlgebra.ιMulti_succ_apply]
      rfl
    have h2 : ∀ a : W, con v (∑ q : Fin r → W, G (Fin.cons a q) • eM q) = 0 := fun a => by
      refine con_sum_eM v (fun q => G (Fin.cons a q)) fun k q => ?_
      have := h k.succ (Fin.cons a q)
      simpa only [Fin.cons_update] using this
    have h3 : ∀ a : W, dot v (Pi.single a 1 : W → ℝ) = v a := fun a => by
      change ∑ b, v b * (Pi.single a 1 : W → ℝ) b = v a
      simp [Pi.single_apply]
    rw [h1, map_sum]
    simp only [con_mul, h2, mul_zero, sub_zero, h3, smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_eq_zero fun q _ => ?_
    rw [← sum_smul]
    obtain ⟨b⟩ | hW := isEmpty_or_nonempty W
    · simp
    · obtain ⟨b⟩ := hW
      have h4 := h 0 (Fin.cons b q)
      simp only [Fin.update_cons_zero] at h4
      have h5 : ∑ a, v a * G (Fin.cons a q) = 0 := h4
      rw [h5, zero_smul]

/-- The functional that evaluates an antisymmetric function at `a`. -/
noncomputable def evA {r : ℕ} (a : Fin r → W) : Module.Dual ℝ (Ext W) :=
  ExteriorAlgebra.liftAlternating (Function.update 0 r
    ((Matrix.detRowAlternating (R := ℝ) (n := Fin r)).compLinearMap (LinearMap.funLeft ℝ ℝ a)))

omit [Fintype W] [DecidableEq W] in
theorem evA_ιMulti {r : ℕ} (a : Fin r → W) (m : Fin r → W → ℝ) :
    evA a (ExteriorAlgebra.ιMulti ℝ r m) = Matrix.det (Matrix.of fun k j => m k (a j)) := by
  rw [evA, ExteriorAlgebra.liftAlternating_apply_ιMulti, Function.update_self]; rfl

theorem ext_ιMulti {r : ℕ} (σ : Equiv.Perm W) (m : Fin r → W → ℝ) :
    ext σ (ExteriorAlgebra.ιMulti ℝ r m) = ExteriorAlgebra.ιMulti ℝ r fun k a => m k (σ⁻¹ a) := by
  change ExteriorAlgebra.map (perm σ) _ = _
  rw [ExteriorAlgebra.map_apply_ιMulti]; rfl

/-- An antisymmetric function of `r` positions gives a matrix coefficient. -/
theorem anti_eq_coef {r : ℕ} {G : (Fin r → W) → ℝ} (hG : Antisymmetric G) (a : Fin r → W) :
    (fun σ : Equiv.Perm W => G fun k => σ⁻¹ (a k)) =
      coef ext (evA a) (((r.factorial : ℝ)⁻¹) • ∑ q, G q • eM q) := by
  funext σ
  set b : Fin r → W := fun k => σ⁻¹ (a k) with hb
  change G b = evA a (ext σ _)
  have h1 : ∀ q : Fin r → W, evA a (ext σ (eM q)) =
      ∑ π : Equiv.Perm (Fin r), (Equiv.Perm.sign π : ℝ) * if q = b ∘ ⇑π⁻¹ then 1 else 0 := fun q => by
    rw [eM, ext_ιMulti, evA_ιMulti, Matrix.det_apply']
    refine sum_congr rfl fun π _ => ?_
    congr 1
    simp only [Matrix.of_apply, Pi.single_apply]
    have hiff : (∀ k, σ⁻¹ (a k) = q (π k)) ↔ q = b ∘ ⇑π⁻¹ := by
      constructor
      · intro h; funext k
        have := h (π⁻¹ k)
        rw [show π (π⁻¹ k) = k from π.apply_symm_apply k] at this
        exact this.symm
      · rintro rfl k
        simp [hb]
    rw [Fintype.prod_boole]
    simp only [hiff]
  rw [map_smul, map_smul, map_sum, map_sum]
  simp only [map_smul, h1, smul_eq_mul, mul_sum]
  rw [sum_comm]
  have h2 : ∀ π : Equiv.Perm (Fin r), ∑ q : Fin r → W, (r.factorial : ℝ)⁻¹ * (G q * ((Equiv.Perm.sign π : ℝ) *
      if q = b ∘ ⇑π⁻¹ then 1 else 0)) = (r.factorial : ℝ)⁻¹ * G b := fun π => by
    rw [Fintype.sum_eq_single (b ∘ ⇑π⁻¹) fun q hq => by rw [ite_eq_right hq]; ring, ite_eq_left rfl, hG.sign,
      Equiv.Perm.sign_inv]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;> push_cast <;> ring
  simp only [h2, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 r.factorial_ne_zero), one_mul]

/-- The functions that occur in the cases of equality. -/
def explicitFns (x : W) (c : W → ℝ) : Set (Fn W) :=
  {f | ∃ r < Fintype.card W, ∃ (G : (Fin r → W) → ℝ) (a : Fin r → W), Antisymmetric G ∧ HarmonicAt x c G ∧
    f = fun σ => G fun k => σ⁻¹ (a k)}

omit [Fintype W] [DecidableEq W] in
/-- A determinant of functions that are orthogonal to `v` is antisymmetric and harmonic. -/
theorem det_anti {r : ℕ} (m : Fin r → W → ℝ) :
    Antisymmetric fun q : Fin r → W => Matrix.det (Matrix.of fun i j => m i (q j)) := fun i j q hij => by
  have h := Matrix.det_permute' (Equiv.swap i j) (Matrix.of fun i j => m i (q j))
  rw [Equiv.Perm.sign_swap hij] at h
  push_cast at h
  rw [neg_one_mul] at h
  exact h

theorem det_harm {v : W → ℝ} {r : ℕ} (m : Fin r → W → ℝ) (hm : ∀ i, dot v (m i) = 0) (k : Fin r) (q : Fin r → W) :
    dot v (fun a => Matrix.det (Matrix.of fun i j => m i (Function.update q k a j))) = 0 := by
  have h : ∀ a, Matrix.det (Matrix.of fun i j => m i (Function.update q k a j)) =
      Matrix.cramer (Matrix.of fun i j => m i (q j)) (fun i => m i a) k := fun a => by
    rw [Matrix.cramer_apply]
    congr 1
    ext i j
    rcases eq_or_ne j k with rfl | hj
    · simp
    · simp [hj]
  change ∑ a, v a * _ = 0
  simp only [h]
  have h2 : ∑ a, v a • (fun i => m i a : Fin r → ℝ) = 0 := by
    funext i
    rw [Finset.sum_apply]
    exact hm i
  have h3 := congrFun (congrArg (Matrix.cramer (Matrix.of fun i j => m i (q j))) h2) k
  rw [map_sum, Finset.sum_apply, map_zero] at h3
  simpa only [map_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h3

/-- A matrix coefficient of a product of vectors orthogonal to `v` is a combination of explicit functions. -/
theorem coef_mem_explicit (x : W) (c : W → ℝ) (hC : ∑ i ∈ univ.erase x, c i ≠ 0) {r : ℕ}
    (hr : r < Fintype.card W) (m : Fin r → W → ℝ) (hm : ∀ i, dot (vec x c) (m i) = 0) (l : Module.Dual ℝ (Ext W)) :
    coef ext l (ExteriorAlgebra.ιMulti ℝ r m) ∈ Submodule.span ℝ (explicitFns x c) := by
  let A : (W → ℝ) [⋀^Fin r]→ₗ[ℝ] ℝ := l.compAlternatingMap (ExteriorAlgebra.ιMulti ℝ r)
  -- expansion in the standard basis
  have h1 : ∀ m' : Fin r → W → ℝ, A m' = ∑ a : Fin r → W, (∏ k, m' k (a k)) * l (eM a) := fun m' => by
    have h : m' = fun k => ∑ b : W, m' k b • (Pi.single b 1 : W → ℝ) := by
      funext k b
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    conv_lhs => rw [h]
    change A.toMultilinearMap _ = _
    rw [MultilinearMap.map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [MultilinearMap.map_smul_univ]; rfl
  have h2 : ∀ m' : Fin r → W → ℝ, (r.factorial : ℝ) * A m' =
      ∑ a : Fin r → W, l (eM a) * Matrix.det (Matrix.of fun i j => m' i (a j)) := fun m' => by
    have h3 : ∀ π : Equiv.Perm (Fin r), A m' = (Equiv.Perm.sign π : ℝ) * A (m' ∘ π) := fun π => by
      rw [A.map_perm]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;> simp
    calc (r.factorial : ℝ) * A m' = ∑ _π : Equiv.Perm (Fin r), A m' := by
          rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ π : Equiv.Perm (Fin r), (Equiv.Perm.sign π : ℝ) * A (m' ∘ π) := sum_congr rfl fun π _ => h3 π
      _ = _ := by
        simp only [h1, mul_sum, Matrix.det_apply']
        rw [sum_comm]
        refine sum_congr rfl fun a _ => sum_congr rfl fun π _ => ?_
        simp only [Function.comp_apply, Matrix.of_apply]; ring
  have h4 : coef ext l (ExteriorAlgebra.ιMulti ℝ r m) = ∑ a : Fin r → W, ((r.factorial : ℝ)⁻¹ * l (eM a)) •
      fun σ : Equiv.Perm W => Matrix.det (Matrix.of fun i j => m i (σ⁻¹ (a j))) := by
    funext σ
    change l (ext σ _) = _
    rw [ext_ιMulti, Finset.sum_apply]
    have h5 := h2 fun k b => m k (σ⁻¹ b)
    have h6 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.factorial_ne_zero
    change A (fun k b => m k (σ⁻¹ b)) = _
    rw [← inv_mul_cancel_left₀ h6 (A _), h5, mul_sum]
    exact sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
  rw [h4]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨r, hr, fun q => Matrix.det (Matrix.of fun i j => m i (q j)), a, det_anti m,
    (harmonicAt_iff x c hC _).2 (det_harm m hm), rfl⟩

/-- **All cases of equality, explicitly.** For positive weights, equality holds in the octopus inequality for `f` if and
only if `f` is a linear combination of functions `σ ↦ G (σ⁻¹ a₁, …, σ⁻¹ a_r)`, `r < |W|`, where `G` is antisymmetric, and
harmonic at the center `x` in each variable. -/
theorem equality_cases_explicit (x : W) (c : W → ℝ) (f : Equiv.Perm W → ℝ) (hc : ∀ y, 0 < c y)
    (hn : 2 ≤ Fintype.card W) :
    (1 / 2 : ℝ) * (∑ y ∈ univ.erase x, ∑ z ∈ (univ.erase x).erase y,
        c y * c z * transpEnergy f y z) / (∑ y ∈ univ.erase x, c y) =
      ∑ y ∈ univ.erase x, c y * transpEnergy f x y ↔ f ∈ Submodule.span ℝ (explicitFns x c) := by
  have hC : 0 < ∑ y ∈ univ.erase x, c y := by
    refine sum_pos (fun y _ => hc y) ?_
    rw [← card_pos, card_erase_of_mem (mem_univ x), card_univ]; omega
  have : Nonempty W := ⟨x⟩
  have hK := Kc_ne_zero x c hc hn
  rw [octopus_eq_iff x c f (fun y => (hc y).le) hC]
  constructor
  · intro hf
    obtain ⟨u, ho, hU, t, ht⟩ := exists_family (vec_mem x c) (by rwa [dot_vec]) (finrank_U0_of_ne x c hK)
    have hI : Fintype.card (Fin (Fintype.card W - 2 + 1)) + 1 = Fintype.card W := by
      rw [Fintype.card_fin]; omega
    have h1 : f ∈ LinearMap.ker (Dop x c) := hf
    rw [ker_Dop_eq ho hU hI x c hc hK ht] at h1
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨⟨q, hq⟩, rfl⟩
    have h2 : uF u q.1.2 = ExteriorAlgebra.ιMulti ℝ q.1.2.toList.length fun k => u (q.1.2.toList.get k) := by
      rw [ExteriorAlgebra.ιMulti_apply, uF, wd]
      congr 1
      conv_lhs => rw [← List.ofFn_get q.1.2.toList, List.map_ofFn]
      rfl
    change coef ext _ (uF u q.1.2) ∈ _
    rw [h2]
    refine coef_mem_explicit x c hC.ne' ?_ _ (fun i => ?_) _
    · rw [length_toList]
      exact lt_of_lt_of_eq (Nat.lt_succ_of_le (card_le_univ _)) hI
    · rw [ht, map_smul, LinearMap.smul_apply, ho, ite_eq_right, smul_zero]
      rintro h
      exact hq (h ▸ mem_toList.1 (List.get_mem _ i))
  · intro hf
    have h1 : f ∈ LinearMap.ker (Dop x c) := by
      refine Submodule.span_le.2 ?_ hf
      rintro _ ⟨r, -, G, a, hG, hH, rfl⟩
      change Dop x c _ = 0
      rw [anti_eq_coef hG a, Dop_coef, (DR_ext_eq_zero_iff x c hK _).2]
      · funext σ
        change evA a (ext σ 0) = 0
        rw [map_zero, map_zero]
      · rw [map_smul, con_sum_eM _ G ((harmonicAt_iff x c hC.ne' G).1 hH), smul_zero]
    exact h1

end Octopus.Short
