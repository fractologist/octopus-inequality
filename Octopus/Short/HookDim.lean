/-
Copyright (c) 2026 Joe P. Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe P. Chen
-/
import Octopus.Short.Hook
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Hooks: the kernel, the image, and the multiplicities

Let `U` be the space of vectors with coordinate sum `0`, and let `n = |W|`. Its exterior power
`La U0 r` is the representation of the hook `(n - r, 1^r)`. On this space, the kernel of `D` is the
exterior power of the orthogonal complement of `v` in `U`, and has dimension `(n - 2).choose r`. The
eigenspace of `2 K` is `v ∧ Λ^(r-1) U`, and has dimension `(n - 2).choose (r - 1)`.

The proof uses `ι_v ε_v + ε_v ι_v = K`: the contraction maps `Λ^(r+1) U` onto its kernel in `Λ^r U`, so the
dimensions follow from Pascal's rule.
-/

namespace Octopus.Short

open Finset Module

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The vectors with coordinate sum `0`. -/
def U0 (W : Type*) [Fintype W] [DecidableEq W] : Submodule ℝ (W → ℝ) := LinearMap.ker (dot (fun _ => (1 : ℝ)))

/-- The `r`-th exterior power of a subspace `U` of `ℝ^W`, inside the exterior algebra of `ℝ^W`. -/
noncomputable def La (U : Submodule ℝ (W → ℝ)) (r : ℕ) : Submodule ℝ (Ext W) :=
  (U.map (ExteriorAlgebra.ι ℝ)) ^ r

theorem dot_comm (u m : W → ℝ) : dot u m = dot m u :=
  sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype W] [DecidableEq W] in
theorem La_eq_map (U : Submodule ℝ (W → ℝ)) (r : ℕ) :
    La U r = (⋀[ℝ]^r U).map (ExteriorAlgebra.map U.subtype).toLinearMap := by
  change _ = Submodule.map _ ((LinearMap.range (ExteriorAlgebra.ι ℝ)) ^ r)
  rw [Submodule.map_pow, La]
  congr 1
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨_, ⟨⟨m, hm⟩, rfl⟩, ExteriorAlgebra.map_apply_ι _ _⟩
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨m, m.2, (ExteriorAlgebra.map_apply_ι U.subtype m).symm⟩

instance (U : Submodule ℝ (W → ℝ)) (r : ℕ) : FiniteDimensional ℝ (La U r) := by
  rw [La_eq_map]; infer_instance

omit [DecidableEq W] in
theorem finrank_La (U : Submodule ℝ (W → ℝ)) (r : ℕ) : finrank ℝ (La U r) = (finrank ℝ U).choose r := by
  have inj : Function.Injective (ExteriorAlgebra.map U.subtype).toLinearMap :=
    ExteriorAlgebra.map_injective_field (Submodule.ker_subtype U)
  rw [La_eq_map, ← (Submodule.equivMapOfInjective _ inj _).finrank_eq, exteriorPower.finrank_eq]

/-- Rank and nullity on a subspace. -/
theorem finrank_map_add {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    (f : V →ₗ[ℝ] V') (p : Submodule ℝ V) [FiniteDimensional ℝ p] :
    finrank ℝ (p.map f) + finrank ℝ (p ⊓ LinearMap.ker f : Submodule ℝ V) = finrank ℝ p := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict p)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact h

theorem con_La_zero (U : Submodule ℝ (W → ℝ)) (u : W → ℝ) {y : Ext W} (hy : y ∈ La U 0) : con u y = 0 := by
  rw [La, pow_zero, Submodule.mem_one] at hy
  obtain ⟨r, rfl⟩ := hy
  exact con_algebraMap u r

theorem con_La (U : Submodule ℝ (W → ℝ)) (u : W → ℝ) (r : ℕ) :
    ∀ y ∈ La U (r + 1), con u y ∈ La U r := by
  induction r with
  | zero =>
    intro y hy
    rw [La, pow_succ'] at hy
    refine Submodule.mul_induction_on hy ?_ fun a b ha hb => by rw [map_add]; exact add_mem ha hb
    rintro _ ⟨m, -, rfl⟩ z hz
    rw [con_mul, con_La_zero U u hz, mul_zero, sub_zero]
    exact Submodule.smul_mem _ _ hz
  | succ r ih =>
    intro y hy
    rw [La, pow_succ'] at hy
    refine Submodule.mul_induction_on hy ?_ fun a b ha hb => by rw [map_add]; exact add_mem ha hb
    rintro _ ⟨m, hm, rfl⟩ z hz
    rw [con_mul]
    refine sub_mem (Submodule.smul_mem _ _ hz) ?_
    rw [La, pow_succ']
    exact Submodule.mul_mem_mul ⟨m, hm, rfl⟩ (ih z hz)

omit [Fintype W] [DecidableEq W] in
theorem eps_La {U : Submodule ℝ (W → ℝ)} {u : W → ℝ} (hu : u ∈ U) {r : ℕ} {y : Ext W} (hy : y ∈ La U r) :
    eps u y ∈ La U (r + 1) := by
  rw [La, pow_succ']
  exact Submodule.mul_mem_mul ⟨u, hu, rfl⟩ hy

/-- The contraction maps `Λ^(r+1) U` onto its kernel in `Λ^r U`. -/
theorem map_con {U : Submodule ℝ (W → ℝ)} {v : W → ℝ} (hv : v ∈ U) (h : dot v v ≠ 0) (r : ℕ) :
    (La U (r + 1)).map (con v) = La U r ⊓ LinearMap.ker (con v) := by
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨con_La U v r y hy, con_con v y⟩
  · rintro y ⟨hy, h0⟩
    refine ⟨(dot v v)⁻¹ • eps v y, Submodule.smul_mem _ _ (eps_La hv hy), ?_⟩
    rw [map_smul, eps_apply, con_mul, LinearMap.mem_ker.1 h0, mul_zero, sub_zero, smul_smul,
      inv_mul_cancel₀ h, one_smul]

theorem finrank_ker_con {U : Submodule ℝ (W → ℝ)} {v : W → ℝ} (hv : v ∈ U) (h : dot v v ≠ 0) {d : ℕ}
    (hd : finrank ℝ U = d + 1) (r : ℕ) :
    finrank ℝ (La U r ⊓ LinearMap.ker (con v) : Submodule ℝ (Ext W)) = d.choose r := by
  induction r with
  | zero =>
    have : La U 0 ⊓ LinearMap.ker (con v) = La U 0 := inf_eq_left.2 fun y hy => con_La_zero U v hy
    rw [this, finrank_La, Nat.choose_zero_right, Nat.choose_zero_right]
  | succ r ih =>
    have h1 := finrank_map_add (con v) (La U (r + 1))
    rw [map_con hv h, ih, finrank_La, hd, Nat.choose_succ_succ, Nat.succ_eq_add_one] at h1
    omega

theorem finrank_perp {U : Submodule ℝ (W → ℝ)} {v : W → ℝ} (hv : v ∈ U) (h : dot v v ≠ 0) {d : ℕ}
    (hd : finrank ℝ U = d + 1) : finrank ℝ (U ⊓ LinearMap.ker (dot v) : Submodule ℝ (W → ℝ)) = d := by
  have h1 := finrank_map_add (dot v) U
  have h2 : U.map (dot v) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    exact ⟨(a / dot v v) • v, U.smul_mem _ hv, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h]⟩
  rw [h2, finrank_top, finrank_self, hd] at h1
  omega

/-- The kernel of the contraction is the exterior power of the orthogonal complement of `v`. -/
theorem ker_con_eq {U : Submodule ℝ (W → ℝ)} {v : W → ℝ} (hv : v ∈ U) (h : dot v v ≠ 0) {d : ℕ}
    (hd : finrank ℝ U = d + 1) (r : ℕ) :
    La U r ⊓ LinearMap.ker (con v) = La (U ⊓ LinearMap.ker (dot v)) r := by
  symm
  have hle : La (U ⊓ LinearMap.ker (dot v)) r ≤ La U r ⊓ LinearMap.ker (con v) := by
    refine le_inf (pow_le_pow_left' (Submodule.map_mono inf_le_left) r) ?_
    induction r with
    | zero => exact fun y hy => con_La_zero _ v hy
    | succ r ih =>
      intro y hy
      rw [La, pow_succ'] at hy
      refine Submodule.mul_induction_on hy ?_ fun a b ha hb => add_mem ha hb
      rintro _ ⟨m, hm, rfl⟩ z hz
      have h1 : con v z = 0 := ih hz
      have h2 : dot v m = 0 := hm.2
      rw [LinearMap.mem_ker, con_mul, h1, h2, mul_zero, zero_smul, sub_zero]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_La, finrank_perp hv h hd, finrank_ker_con hv h hd]

theorem finrank_U0 [Nonempty W] : finrank ℝ (U0 W) + 1 = Fintype.card W := by
  have h := LinearMap.finrank_range_add_finrank_ker (dot (fun _ : W => (1 : ℝ)))
  have h2 : LinearMap.range (dot (fun _ : W => (1 : ℝ))) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    obtain ⟨i⟩ := ‹Nonempty W›
    refine ⟨Pi.single i a, ?_⟩
    change ∑ b, (1 : ℝ) * (Pi.single i a : W → ℝ) b = a
    simp
  rw [h2, finrank_top, finrank_self, finrank_fintype_fun_eq_card] at h
  rw [U0]; omega

theorem vec_mem (x : W) (w : W → ℝ) : vec x w ∈ U0 W := by
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  rw [U0, LinearMap.mem_ker, dot_comm, dot_e, sub_self]

theorem finrank_U0_of_ne (x : W) (w : W → ℝ) (hK : Kc x w ≠ 0) :
    finrank ℝ (U0 W) = (Fintype.card W - 2) + 1 := by
  have : Nonempty W := ⟨x⟩
  have h1 := finrank_U0 (W := W)
  have h2 : 0 < finrank ℝ (U0 W) := by
    rw [finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨vec x w, vec_mem x w⟩, fun h => hK ?_⟩
    have h3 : vec x w = 0 := congrArg Subtype.val h
    rw [← dot_vec, h3, map_zero]
  omega

theorem ker_DR (x : W) (w : W → ℝ) (hK : Kc x w ≠ 0) :
    LinearMap.ker (DR ext x w) = LinearMap.ker (con (vec x w)) := by
  ext y; exact DR_ext_eq_zero_iff x w hK y

/-- The kernel of `D` on `Λ^r U` is the `r`-th exterior power of the orthogonal complement of `v`. -/
theorem hook_ker_eq (x : W) (w : W → ℝ) (hK : Kc x w ≠ 0) (r : ℕ) :
    La (U0 W) r ⊓ LinearMap.ker (DR ext x w) = La (U0 W ⊓ LinearMap.ker (dot (vec x w))) r := by
  rw [ker_DR x w hK]
  exact ker_con_eq (vec_mem x w) (by rwa [dot_vec]) (finrank_U0_of_ne x w hK) r

/-- **Multiplicity of `0`** on the hook `(n - r, 1^r)`. -/
theorem hook_mult_zero (x : W) (w : W → ℝ) (hK : Kc x w ≠ 0) (r : ℕ) :
    finrank ℝ (La (U0 W) r ⊓ LinearMap.ker (DR ext x w) : Submodule ℝ (Ext W)) =
      (Fintype.card W - 2).choose r := by
  rw [ker_DR x w hK]
  exact finrank_ker_con (vec_mem x w) (by rwa [dot_vec]) (finrank_U0_of_ne x w hK) r

/-- The eigenspace of `2 K` on `Λ^(r+1) U` is `v ∧ Λ^r U`. -/
theorem hook_top_eq (x : W) (w : W → ℝ) (hK : Kc x w ≠ 0) (r : ℕ) :
    La (U0 W) (r + 1) ⊓ LinearMap.ker (DR ext x w - (2 * Kc x w) • 1) =
      (La (U0 W) r).map (eps (vec x w)) := by
  have hD : ∀ y, DR ext x w y = (2 : ℝ) • eps (vec x w) (con (vec x w) y) := fun y => by rw [DR_ext]; rfl
  ext y
  constructor
  · rintro ⟨hy, h0⟩
    have h1 : DR ext x w y - (2 * Kc x w) • y = 0 := h0
    rw [hD, mul_smul, ← smul_sub] at h1
    have h2 := sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left two_ne_zero)
    refine ⟨(Kc x w)⁻¹ • con (vec x w) y, Submodule.smul_mem _ _ (con_La _ _ r y hy), ?_⟩
    rw [map_smul, h2, smul_smul, inv_mul_cancel₀ hK, one_smul]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨eps_La (vec_mem x w) hz, ?_⟩
    change DR ext x w (eps (vec x w) z) - (2 * Kc x w) • eps (vec x w) z = 0
    have h3 : eps (vec x w) (eps (vec x w) (con (vec x w) z)) = 0 := by
      rw [eps_apply, eps_apply, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
    have h4 : con (vec x w) (eps (vec x w) z) = Kc x w • z - eps (vec x w) (con (vec x w) z) := by
      rw [eps_apply, con_mul, dot_vec]; rfl
    rw [hD, h4, map_sub, h3, sub_zero, map_smul, smul_smul, sub_self]

/-- **Multiplicity of `2 K`** on the hook `(n - r - 1, 1^(r+1))`. -/
theorem hook_mult_top (x : W) (w : W → ℝ) (hK : Kc x w ≠ 0) (r : ℕ) :
    finrank ℝ (La (U0 W) (r + 1) ⊓ LinearMap.ker (DR ext x w - (2 * Kc x w) • 1) : Submodule ℝ (Ext W)) =
      (Fintype.card W - 2).choose r := by
  have h1 := finrank_map_add (DR ext x w) (La (U0 W) (r + 1))
  have h2 : (La (U0 W) (r + 1)).map (DR ext x w) = (La (U0 W) r).map (eps (vec x w)) := by
    have hD : ∀ y, DR ext x w y = (2 : ℝ) • eps (vec x w) (con (vec x w) y) := fun y => by rw [DR_ext]; rfl
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨(2 : ℝ) • con (vec x w) y, Submodule.smul_mem _ _ (con_La _ _ r y hy), by rw [map_smul, hD]⟩
    · rw [← hook_top_eq x w hK r]
      rintro y ⟨hy, h0⟩
      have h1 : DR ext x w y = (2 * Kc x w) • y := sub_eq_zero.1 h0
      refine ⟨(2 * Kc x w)⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩
      rw [map_smul, h1, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hK), one_smul]
  rw [h2, hook_mult_zero x w hK, finrank_La, finrank_U0_of_ne x w hK, Nat.choose_succ_succ,
    Nat.succ_eq_add_one] at h1
  rw [hook_top_eq x w hK]
  omega

end Octopus.Short
