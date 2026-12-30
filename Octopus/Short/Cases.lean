/-
Copyright (c) 2026 Joe P. Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe P. Chen
-/
import Octopus.Short.Fock
import Octopus.Short.Straighten
import Octopus.Short.Closed
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# All cases of equality

Let `HH` be the space of the functions with `p f = 0` for all four-point sets, and let `n = |W|`.

* `finrank_HH`: the dimension of `HH` is `(2 (n - 1)).choose (n - 1)`.
* `HH_eq_span`: `HH` is spanned by the functions `σ ↦ ℓ (σ y)`, where `y` is in some exterior power `Λ^r U`. In terms
  of representations: exactly the hooks contribute to `HH`.
* `equality_cases`: for positive weights, equality holds in the octopus inequality for `f` if and only if `f` is a
  linear combination of functions `σ ↦ ℓ (σ y)`, where `y` is in some `Λ^r U` and its contraction with
  `v = ∑ w_i (e_i - e_x)` is `0`.
* `finrank_equality`: the space of these functions has dimension `(2 n - 3).choose (n - 2)`.

The proof does not use the classification of the irreducible representations of the symmetric group. Straightening gives
an upper bound for the dimension of `HH`. The matrix coefficients `fAB` of the exterior algebra with respect to an
orthonormal basis of `U` that starts with `v / |v|` belong to `HH`, are linearly independent, and are eigenvectors of `D`.
Their number is equal to the upper bound.
-/

namespace Octopus.Short

open Finset Module

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem Dop_eq_DR (x : W) (w : W → ℝ) : Dop x w = DR rho x w := rfl

theorem sym_Dop (x : W) (w : W → ℝ) : Sym (Dop x w) := by
  intro f g
  rw [Dop_apply, Dop_apply]
  simp only [ip_sum_left, ip_sum_right, ip_smul_left, ip_smul_right]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym_d x i j f g]

theorem coef_smul (l : Module.Dual ℝ (Ext W)) (c : ℝ) (y : Ext W) :
    coef ext l (c • y) = c • coef ext l y := by
  funext σ; change l (ext σ (c • y)) = c * l (ext σ y); rw [map_smul, map_smul, smul_eq_mul]

/-- The matrix coefficients of the exterior algebra belong to `HH`. -/
theorem coef_mem_HH (l : Module.Dual ℝ (Ext W)) (y : Ext W) : coef ext l y ∈ HH W := by
  intro i j k m hij hik him hjk hjm hkm
  refine (normSq_Dop_eq_iff m (fun _ => 1) _ fun _ => one_pos).1 ?_ i j k him hjm hkm hij hik hjk
  have h : Dop m (fun _ => 1) (Dop m (fun _ => 1) (coef ext l y)) =
      (2 * Kc m (fun _ => 1)) • Dop m (fun _ => 1) (coef ext l y) := by
    rw [Dop_coef, Dop_coef, ← coef_smul]
    congr 1
    exact LinearMap.congr_fun (DR_ext_sq m _) y
  rw [sym_Dop, h, ip_smul_right, mul_assoc]

section perm
variable {R : Type*} [Ring R] (φ : Equiv.Perm W →* R) {i j k l : W} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
  (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
include hij hik hil hjk hjl hkl

omit [Fintype W] hij in
theorem p_swap34 : p φ i j k l = p φ i j l k := by
  simp only [p, N, r_swap23 φ hik hil hkl, r_swap23 φ hjk hjl hkl, τ_comm φ l k]
  abel

omit [Fintype W] in
theorem p_swap23 : p φ i j k l = p φ i k j l := by
  rw [← P_of_ne φ hij hik hil hjk hjl hkl, ← P_of_ne φ hik hij hil hjk.symm hkl hjl, P_swap23]

omit [Fintype W] in
theorem p_swap12 : p φ i j k l = p φ j i k l := by
  rw [← P_of_ne φ hij hik hil hjk hjl hkl, ← P_of_ne φ hij.symm hjk hjl hik hil hkl, P_swap12]

end perm

/-- For positive weights, `|D f|² = 2 K ⟨f, D f⟩` implies `f ∈ HH`. -/
theorem mem_HH_of (x : W) (w : W → ℝ) (f : Fn W) (hw : ∀ y, 0 < w y)
    (h : ip (Dop x w f) (Dop x w f) = 2 * (Kc x w * ip f (Dop x w f))) : f ∈ HH W := by
  have h1 := (normSq_Dop_eq_iff x w f hw).1 h
  intro i j k l hij hik hil hjk hjl hkl
  rcases eq_or_ne l x with rfl | hl
  · exact h1 i j k hil hjl hkl hij hik hjk
  rcases eq_or_ne k x with rfl | hk
  · rw [p_swap34 rho hik hil hjk hjl hkl]; exact h1 i j l hik hjk hl hij hil hjl
  rcases eq_or_ne j x with rfl | hj
  · rw [p_swap23 rho hij hik hil hjk hjl hkl, p_swap34 rho hij hil hjk.symm hkl hjl]; exact h1 i k l hij hk hl hik hil hkl
  rcases eq_or_ne i x with rfl | hi
  · rw [p_swap12 rho hij hik hil hjk hjl hkl, p_swap23 rho hij.symm hjk hjl hik hil hkl,
      p_swap34 rho hij.symm hjl hik.symm hkl hil]; exact h1 j k l hj hk hl hjk hjl hkl
  exact p_legs_eq_zero x w f hw h hi hj hk hl hij hik hil hjk hjl hkl

section basis

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- The pairs of subsets with the same number of elements. -/
abbrev Pairs (I : Type*) := {q : Finset I × Finset I // q.1.card = q.2.card}

variable [Nonempty W] {u : I → W → ℝ} (ho : ∀ i j, dot (u i) (u j) = if i = j then 1 else 0)
  (hU : ∀ k, u k ∈ U0 W)

/-- The functional dual to `uF A`. -/
noncomputable def du (A : Finset I) : Module.Dual ℝ (Ext W) := (exists_dual ho hU A).choose

theorem du_apply (A C : Finset I) : du ho hU A (uF u C) = if C = A then 1 else 0 :=
  (exists_dual ho hU A).choose_spec C

/-- The matrix coefficients `σ ↦ ⟨u_A, σ u_B⟩`. -/
noncomputable def fAB (q : Pairs I) : Fn W := coef ext (du ho hU q.1.1) (uF u q.1.2)

theorem fAB_linearIndependent : LinearIndependent ℝ (fAB ho hU) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  -- the relation extends to the span of the permutations
  have key : ∀ X ∈ BB W, ∑ r : Pairs I, c r * du ho hU r.1.1 (X (uF u r.1.2)) = 0 := by
    intro X hX
    induction hX using Submodule.span_induction with
    | mem X h =>
      obtain ⟨σ, rfl⟩ := h
      have h := congrFun hc σ
      rw [Finset.sum_apply] at h
      exact h
    | zero => simp
    | add X Y _ _ h1 h2 =>
      simp only [LinearMap.add_apply, map_add, mul_add, sum_add_distrib, h1, h2, add_zero]
    | smul a X _ h =>
      simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, mul_left_comm _ a, ← mul_sum, h, mul_zero]
  obtain ⟨X, hX, a, ha, h⟩ := exists_unit ho hU q.2
  have h1 := key X hX
  rw [Fintype.sum_eq_single q] at h1
  · rw [h, ite_eq_left rfl, map_smul, du_apply, ite_eq_left rfl, smul_eq_mul, mul_one] at h1
    exact (mul_eq_zero.1 h1).resolve_right ha
  · intro r hr
    rw [h]
    by_cases h2 : r.1.2 = q.1.2
    · rw [ite_eq_left h2, map_smul, du_apply, ite_eq_right, smul_zero, mul_zero]
      exact fun h3 => hr (Subtype.ext (Prod.ext h3.symm h2))
    · rw [ite_eq_right h2, map_zero, mul_zero]

omit [Fintype W] [DecidableEq W] [Nonempty W] in
theorem vandermonde (m k : ℕ) : ∑ i ∈ range (k + 1), k.choose i * m.choose i = (m + k).choose k := by
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ fun i j => m.choose i * k.choose j]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.choose_symm (Nat.lt_succ_iff.1 (mem_range.1 hi)), mul_comm]

/-- The number of pairs with the second set contained in `S`. -/
theorem card_pairs_filter (S : Finset I) : (univ.filter fun q : Pairs I => q.1.2 ⊆ S).card =
    (Fintype.card I + S.card).choose S.card := by
  have h1 : (univ.filter fun q : Pairs I => q.1.2 ⊆ S).card =
      (S.powerset.sigma fun B => powersetCard B.card (univ : Finset I)).card := by
    refine card_bij (fun q _ => ⟨q.1.2, q.1.1⟩) ?_ ?_ ?_
    · intro q hq
      exact mem_sigma.2 ⟨mem_powerset.2 (mem_filter.1 hq).2, mem_powersetCard.2 ⟨subset_univ _, q.2⟩⟩
    · intro q _ r _ h
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      exact Subtype.ext (Prod.ext h.2 h.1)
    · rintro ⟨B, A⟩ h
      obtain ⟨h1, h2⟩ := mem_sigma.1 h
      exact ⟨⟨(A, B), (mem_powersetCard.1 h2).2⟩, mem_filter.2 ⟨mem_univ _, mem_powerset.1 h1⟩, rfl⟩
  rw [h1, card_sigma]
  simp only [card_powersetCard, card_univ]
  rw [sum_powerset_apply_card fun j => (Fintype.card I).choose j]
  simp only [smul_eq_mul]
  exact vandermonde _ _

theorem card_pairs : Fintype.card (Pairs I) = (2 * Fintype.card I).choose (Fintype.card I) := by
  have h := card_pairs_filter (univ : Finset I)
  simp only [subset_univ, filter_true] at h
  rw [card_univ, card_univ, ← two_mul] at h
  exact h

variable (hI : Fintype.card I + 1 = Fintype.card W)

include hI

theorem HH_eq_aux : HH W = Submodule.span ℝ (Set.range (fAB ho hU)) ∧
    finrank ℝ (HH W) = (2 * Fintype.card I).choose (Fintype.card I) := by
  have h1 : Submodule.span ℝ (Set.range (fAB ho hU)) ≤ HH W := by
    rw [Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    exact coef_mem_HH _ _
  have h2 := finrank_span_eq_card (fAB_linearIndependent ho hU)
  rw [card_pairs] at h2
  have h3 := finrank_HH_le (W := W)
  rw [← hI, Nat.add_sub_cancel] at h3
  have h4 := Submodule.eq_of_le_of_finrank_le h1 (by rw [h2]; exact h3)
  exact ⟨h4.symm, by rw [← h4, h2]⟩

omit hI in
/-- If `u o` is proportional to `v`, then the `fAB` are eigenvectors of `D`. -/
theorem Dop_fAB (x : W) (w : W → ℝ) {o : I} {t : ℝ} (ht : vec x w = t • u o) (q : Pairs I) :
    Dop x w (fAB ho hU q) = if o ∈ q.1.2 then (2 * Kc x w) • fAB ho hU q else 0 := by
  have hK : Kc x w = t * t := by
    rw [← dot_vec, ht, map_smul, map_smul, LinearMap.smul_apply, ho, ite_eq_left rfl]; simp
  rw [fAB, Dop_coef]
  have h : DR ext x w (uF u q.1.2) = (2 * Kc x w) • if o ∈ q.1.2 then uF u q.1.2 else 0 := by
    rw [DR_ext, ht, ← T_uF ho, hK]
    simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, LinearMap.smul_apply]
    rfl
  rw [h, coef_smul]
  by_cases hq : o ∈ q.1.2
  · rw [ite_eq_left hq, ite_eq_left hq]
  · rw [ite_eq_right hq, ite_eq_right hq]
    funext σ
    change _ * du ho hU q.1.1 (ext σ 0) = 0
    rw [map_zero, map_zero, mul_zero]

/-- The kernel of `D` is spanned by the `fAB` such that `B` does not contain `o`. -/
theorem ker_Dop_eq (x : W) (w : W → ℝ) (hw : ∀ y, 0 < w y) (hK : Kc x w ≠ 0) {o : I} {t : ℝ}
    (ht : vec x w = t • u o) : LinearMap.ker (Dop x w) =
      Submodule.span ℝ (Set.range fun q : {q : Pairs I // o ∉ q.1.2} => fAB ho hU q.1) := by
  apply le_antisymm
  · intro f hf
    have hf0 : Dop x w f = 0 := hf
    have hH : f ∈ HH W := by
      have h0 : ip f (0 : Fn W) = 0 := by simp [ip]
      have h1 : ip (0 : Fn W) 0 = 0 := by simp [ip]
      have h2 : ip (Dop x w f) (Dop x w f) = 2 * (Kc x w * ip f (Dop x w f)) := by
        rw [hf0, h0, h1, mul_zero, mul_zero]
      exact mem_HH_of x w f hw h2
    rw [(HH_eq_aux ho hU hI).1, Submodule.mem_span_range_iff_exists_fun] at hH
    obtain ⟨c, rfl⟩ := hH
    have h3 : ∑ q, (if o ∈ q.1.2 then 2 * Kc x w * c q else 0) • fAB ho hU q = 0 := by
      rw [← hf0, map_sum]
      refine sum_congr rfl fun q _ => ?_
      rw [map_smul, Dop_fAB ho hU x w ht]
      by_cases hq : o ∈ q.1.2
      · rw [ite_eq_left hq, ite_eq_left hq, smul_smul, mul_comm]
      · rw [ite_eq_right hq, ite_eq_right hq, zero_smul, smul_zero]
    have h4 := Fintype.linearIndependent_iff.1 (fAB_linearIndependent ho hU) _ h3
    refine Submodule.sum_mem _ fun q _ => ?_
    by_cases hq : o ∈ q.1.2
    · have h5 := h4 q
      rw [ite_eq_left hq] at h5
      rw [(mul_eq_zero.1 h5).resolve_left (mul_ne_zero two_ne_zero hK), zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨q, hq⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨q, hq⟩, rfl⟩
    change Dop x w (fAB ho hU q) = 0
    rw [Dop_fAB ho hU x w ht, ite_eq_right hq]

include ho hU in
theorem finrank_ker_Dop (x : W) (w : W → ℝ) (hw : ∀ y, 0 < w y) (hK : Kc x w ≠ 0) {o : I} {t : ℝ}
    (ht : vec x w = t • u o) : finrank ℝ (LinearMap.ker (Dop x w)) =
      (2 * Fintype.card I - 1).choose (Fintype.card I - 1) := by
  have hli : LinearIndependent ℝ fun q : {q : Pairs I // o ∉ q.1.2} => fAB ho hU q.1 :=
    (fAB_linearIndependent ho hU).comp _ Subtype.val_injective
  rw [ker_Dop_eq ho hU hI x w hw hK ht, finrank_span_eq_card hli, Fintype.card_subtype]
  have h := card_pairs_filter ((univ : Finset I).erase o)
  have h1 : ∀ q : Pairs I, q.1.2 ⊆ univ.erase o ↔ o ∉ q.1.2 := fun q =>
    ⟨fun h ho => (mem_erase.1 (h ho)).1 rfl, fun h y hy => mem_erase.2 ⟨fun e => h (e ▸ hy), mem_univ y⟩⟩
  simp only [h1] at h
  rw [h, card_erase_of_mem (mem_univ o), card_univ]
  have : 0 < Fintype.card I := Fintype.card_pos_iff.2 ⟨o⟩
  congr 1; omega

end basis

/-- There is an orthonormal basis of `U` whose first element is proportional to a given vector. -/
theorem exists_family {v : W → ℝ} (hv : v ∈ U0 W) (h : dot v v ≠ 0) {d : ℕ} (hd : finrank ℝ (U0 W) = d + 1) :
    ∃ u : Fin (d + 1) → W → ℝ, (∀ i j, dot (u i) (u j) = if i = j then 1 else 0) ∧ (∀ k, u k ∈ U0 W) ∧
      ∃ t : ℝ, v = t • u 0 := by
  let e := WithLp.linearEquiv 2 ℝ (W → ℝ)
  let E : Submodule ℝ (EuclideanSpace ℝ W) := (U0 W).comap e.toLinearMap
  have hin : ∀ a b : EuclideanSpace ℝ W, inner ℝ a b = dot (e a) (e b) := fun a b => by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun i _ => by simp [e, mul_comm]
  have hE : finrank ℝ E = Fintype.card (Fin (d + 1)) := by
    rw [Fintype.card_fin, ← hd]
    change finrank ℝ ((U0 W).comap (e : EuclideanSpace ℝ W →ₗ[ℝ] (W → ℝ))) = _
    rw [Submodule.comap_equiv_eq_map_symm]
    exact LinearEquiv.finrank_map_eq e.symm (U0 W)
  let y : E := ⟨e.symm v, by change e (e.symm v) ∈ U0 W; rwa [e.apply_symm_apply]⟩
  have hy : y ≠ 0 := fun h0 => h (by
    have h1 : e.symm v = 0 := congrArg Subtype.val h0
    rw [e.symm.map_eq_zero_iff.1 h1, map_zero])
  have hn : ‖(‖y‖⁻¹ : ℝ) • y‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
  have hon : Orthonormal ℝ (({0} : Set (Fin (d + 1))).domRestrict fun _ => (‖y‖⁻¹ : ℝ) • y) := by
    refine ⟨fun _ => hn, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq hE
  refine ⟨fun k => e (b k).1, fun i j => ?_, fun k => (b k).2, ‖y‖, ?_⟩
  · rw [← hin]; exact orthonormal_iff_ite.1 b.orthonormal i j
  · have h1 : b 0 = (‖y‖⁻¹ : ℝ) • y := hb 0 rfl
    have h2 : (‖y‖ : ℝ) • b 0 = y := by
      rw [h1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]
    have h3 : ‖y‖ • (b 0).1 = e.symm v := congrArg Subtype.val h2
    rw [← map_smul, h3, e.apply_symm_apply]

/-- The functions `σ ↦ ℓ (σ y)` with `y` in some `Λ^r U` such that the contraction of `y` with `v` is `0`. -/
def eqFns (v : W → ℝ) : Set (Fn W) :=
  {f | ∃ (l : Module.Dual ℝ (Ext W)) (r : ℕ), ∃ y ∈ La (U0 W) r, con v y = 0 ∧ f = coef ext l y}

theorem Kc_ne_zero (x : W) (w : W → ℝ) (hw : ∀ y, 0 < w y) (hn : 2 ≤ Fintype.card W) : Kc x w ≠ 0 := by
  refine (Kc_pos x w (fun y => (hw y).le) (sum_pos (fun y _ => hw y) ?_)).ne'
  rw [← card_pos, card_erase_of_mem (mem_univ x), card_univ]; omega

/-- For positive weights, the kernel of `D` is the span of `eqFns v`. -/
theorem ker_Dop_eq_span (x : W) (w : W → ℝ) (hw : ∀ y, 0 < w y) (hn : 2 ≤ Fintype.card W) :
    LinearMap.ker (Dop x w) = Submodule.span ℝ (eqFns (vec x w)) := by
  have : Nonempty W := ⟨x⟩
  have hK := Kc_ne_zero x w hw hn
  have hd := finrank_U0_of_ne x w hK
  obtain ⟨u, ho, hU, t, ht⟩ := exists_family (vec_mem x w) (by rwa [dot_vec]) hd
  have hI : Fintype.card (Fin (Fintype.card W - 2 + 1)) + 1 = Fintype.card W := by
    rw [Fintype.card_fin]; omega
  apply le_antisymm
  · rw [ker_Dop_eq ho hU hI x w hw hK ht, Submodule.span_le]
    rintro _ ⟨⟨q, hq⟩, rfl⟩
    refine Submodule.subset_span ⟨_, _, _, uF_mem hU q.1.2, ?_, rfl⟩
    rw [ht, map_smul, LinearMap.smul_apply, uF, con_wd_of_notMem ho (by rwa [mem_toList]), smul_zero]
  · rw [Submodule.span_le]
    rintro _ ⟨l, r, y, -, hy, rfl⟩
    change Dop x w (coef ext l y) = 0
    rw [Dop_coef, (DR_ext_eq_zero_iff x w hK y).2 hy]
    funext σ
    change l (ext σ 0) = 0
    rw [map_zero, map_zero]

/-- **All cases of equality.** For positive weights, equality holds in the octopus inequality if and only if `f` is a
linear combination of functions `σ ↦ ℓ (σ y)`, where `y` is in an exterior power `Λ^r U`, and the contraction of `y` with
`v` is `0`. -/
theorem equality_cases (x : W) (c : W → ℝ) (f : Equiv.Perm W → ℝ) (hc : ∀ y, 0 < c y)
    (hn : 2 ≤ Fintype.card W) :
    (1 / 2 : ℝ) * (∑ y ∈ univ.erase x, ∑ z ∈ (univ.erase x).erase y,
        c y * c z * transpEnergy f y z) / (∑ y ∈ univ.erase x, c y) =
      ∑ y ∈ univ.erase x, c y * transpEnergy f x y ↔ f ∈ Submodule.span ℝ (eqFns (vec x c)) := by
  rw [octopus_eq_iff x c f (fun y => (hc y).le), ← ker_Dop_eq_span x c hc hn, LinearMap.mem_ker]
  refine sum_pos (fun y _ => hc y) ?_
  rw [← card_pos, card_erase_of_mem (mem_univ x), card_univ]; omega

/-- **The dimension of the space of the functions with equality** is `(2 n - 3).choose (n - 2)`. -/
theorem finrank_equality (x : W) (c : W → ℝ) (hc : ∀ y, 0 < c y) (hn : 2 ≤ Fintype.card W) :
    finrank ℝ (LinearMap.ker (Dop x c)) = (2 * Fintype.card W - 3).choose (Fintype.card W - 2) := by
  have : Nonempty W := ⟨x⟩
  have hK := Kc_ne_zero x c hc hn
  have hd := finrank_U0_of_ne x c hK
  obtain ⟨u, ho, hU, t, ht⟩ := exists_family (vec_mem x c) (by rwa [dot_vec]) hd
  have hI : Fintype.card (Fin (Fintype.card W - 2 + 1)) + 1 = Fintype.card W := by
    rw [Fintype.card_fin]; omega
  rw [finrank_ker_Dop ho hU hI x c hc hK ht, Fintype.card_fin]
  congr 1; omega

/-- **Only hooks.** The functions that are annihilated by `p` on all four-point sets are the linear combinations of the
matrix coefficients of the exterior powers `Λ^r U`. -/
theorem HH_eq_span (hn : 2 ≤ Fintype.card W) : HH W = Submodule.span ℝ
    {f | ∃ (l : Module.Dual ℝ (Ext W)) (r : ℕ), ∃ y ∈ La (U0 W) r, f = coef ext l y} := by
  obtain ⟨x⟩ : Nonempty W := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty W := ⟨x⟩
  have hK := Kc_ne_zero x (fun _ => 1) (fun _ => one_pos) hn
  obtain ⟨u, ho, hU, -⟩ := exists_family (vec_mem x _) (by rwa [dot_vec]) (finrank_U0_of_ne x _ hK)
  have hI : Fintype.card (Fin (Fintype.card W - 2 + 1)) + 1 = Fintype.card W := by
    rw [Fintype.card_fin]; omega
  apply le_antisymm
  · rw [(HH_eq_aux ho hU hI).1, Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    exact Submodule.subset_span ⟨_, _, _, uF_mem hU q.1.2, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨l, r, y, -, rfl⟩
    exact coef_mem_HH l y

theorem finrank_HH (hn : 2 ≤ Fintype.card W) :
    finrank ℝ (HH W) = (2 * Fintype.card W - 2).choose (Fintype.card W - 1) := by
  obtain ⟨x⟩ : Nonempty W := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty W := ⟨x⟩
  have hK := Kc_ne_zero x (fun _ => 1) (fun _ => one_pos) hn
  obtain ⟨u, ho, hU, -⟩ := exists_family (vec_mem x _) (by rwa [dot_vec]) (finrank_U0_of_ne x _ hK)
  have hI : Fintype.card (Fin (Fintype.card W - 2 + 1)) + 1 = Fintype.card W := by
    rw [Fintype.card_fin]; omega
  rw [(HH_eq_aux ho hU hI).2, Fintype.card_fin]
  congr 1 <;> omega

end Octopus.Short
