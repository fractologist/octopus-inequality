/-
Copyright (c) 2026 Joe P. Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe P. Chen
-/
import Octopus.Short.Equality
import Octopus.Short.Count
import Mathlib.Order.PiLex
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Straightening

Let `HH` be the space of the functions `f` with `p f = 0` for all four-point sets. We show that its dimension is at
most `(2 (n - 1)).choose (n - 1)`, where `n = |W|`.

For `f` in `HH`, the sum of `f` over a coset of the Klein four-group on `{i, j, k, l}` does not change when the
coset is multiplied by a 3-cycle (`rel`). Choose a linear order on `W`. If `σ` contains one of the patterns 4213, 4231,
4312, and 4321, then this relation expresses `f σ` by the values of `f` at permutations that are smaller in the
lexicographic order. So `f` is determined by its values at the permutations that avoid these patterns.
No representation theory is needed.
-/

namespace Octopus.Short

open Finset Module

/-- The functions that are annihilated by `p` on every four-point set. -/
def HH (W : Type*) [Fintype W] [DecidableEq W] : Submodule ℝ (Fn W) where
  carrier := {f | ∀ i j k l : W, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → p rho i j k l f = 0}
  add_mem' hf hg i j k l h1 h2 h3 h4 h5 h6 := by
    rw [map_add, hf i j k l h1 h2 h3 h4 h5 h6, hg i j k l h1 h2 h3 h4 h5 h6, add_zero]
  zero_mem' _ _ _ _ _ _ _ _ _ _ := map_zero _
  smul_mem' c f hf i j k l h1 h2 h3 h4 h5 h6 := by
    rw [map_smul, hf i j k l h1 h2 h3 h4 h5 h6, smul_zero]

section relation

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] in
theorem N_apply (i j k l : W) (f : Fn W) (σ : Equiv.Perm W) : N rho i j k l f σ =
    f σ + f (σ * Equiv.swap i j * Equiv.swap k l) + f (σ * Equiv.swap i k * Equiv.swap j l) +
      f (σ * Equiv.swap i l * Equiv.swap j k) := rfl

/-- The sum over a coset of the Klein four-group does not change when we multiply by a 3-cycle. -/
theorem N_cycle {f : Fn W} (hf : f ∈ HH W) {k j l i : W} (hkj : k ≠ j) (hkl : k ≠ l) (hki : k ≠ i)
    (hjl : j ≠ l) (hji : j ≠ i) (hli : l ≠ i) :
    N rho k j l i (s k j (s k l f)) = N rho k j l i f := by
  have h0 : ip f (0 : Fn W) = 0 := by simp [ip]
  have h1 := four_ip_p hkj hkl hki hjl hji hli f
  rw [ip_zsmul_right, hf k j l i hkj hkl hki hjl hji hli, h0, mul_zero] at h1
  have h2 : N rho k j l i ((s k j - s k l) f) = 0 := eq_zero_of_ip_self h1.symm
  have h3 : N rho k j l i (s k l f) = N rho k j l i (s k j f) := by
    rw [LinearMap.sub_apply, map_sub] at h2
    exact (sub_eq_zero.1 h2).symm
  have hc : ∀ g, s k j (N rho k j l i g) = N rho k j l i (s k j g) :=
    fun g => LinearMap.congr_fun (N_comm rho hkj hkl hki hjl hji hli) g
  have hq : s k j (s k j f) = f := LinearMap.congr_fun (τ_sq rho k j) f
  rw [← hc, h3, hc, hq]

theorem rel {f : Fn W} (hf : f ∈ HH W) {i j k l : W} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) (σ : Equiv.Perm W) :
    f σ + f (σ * Equiv.swap k j * Equiv.swap l i) + f (σ * Equiv.swap k l * Equiv.swap j i) +
        f (σ * Equiv.swap k i * Equiv.swap j l) =
      f (σ * Equiv.swap k j * Equiv.swap k l) +
        f (σ * Equiv.swap k j * Equiv.swap l i * Equiv.swap k j * Equiv.swap k l) +
        f (σ * Equiv.swap k l * Equiv.swap j i * Equiv.swap k j * Equiv.swap k l) +
        f (σ * Equiv.swap k i * Equiv.swap j l * Equiv.swap k j * Equiv.swap k l) :=
  (congrFun (N_cycle hf hjk.symm hkl hik.symm hjl hij.symm hil.symm) σ).symm

end relation

section order

variable {W : Type*} [Fintype W] [LinearOrder W] [DecidableEq W]

/-- `σ` avoids the patterns 4213, 4231, 4312, and 4321. -/
def Avoid (σ : Equiv.Perm W) : Prop := ∀ i j k l : W, i < j → j < k → j < l → k ≠ l →
  σ j < σ i → σ k < σ i → σ l < σ i → σ j < σ k

omit [Fintype W] [DecidableEq W] in
theorem lex_lt {σ π : Equiv.Perm W} (i : W) (h1 : ∀ m, m < i → π m = σ m) (h2 : π i < σ i) :
    toLex (π : W → W) < toLex (σ : W → W) := ⟨i, h1, h2⟩

/-- **Straightening.** A function in `HH` that vanishes at the permutations that avoid the patterns is zero. -/
theorem eq_zero_of_avoid {f : Fn W} (hf : f ∈ HH W) (h : ∀ σ, Avoid σ → f σ = 0) : f = 0 := by
  have key : ∀ (t : Lex (W → W)) (σ : Equiv.Perm W), toLex (σ : W → W) = t → f σ = 0 := by
    intro t
    induction t using WellFoundedLT.induction with
    | _ t ih =>
    rintro σ rfl
    by_cases hA : Avoid σ
    · exact h σ hA
    simp only [Avoid, not_forall, not_lt] at hA
    obtain ⟨i, j, k, l, hij, hjk, hjl, hkl, h1, h2, h3, h4⟩ := hA
    have h5 : σ k < σ j := lt_of_le_of_ne h4 fun h => hjk.ne (σ.injective h).symm
    have hik := hij.trans hjk
    have hil := hij.trans hjl
    have small : ∀ π : Equiv.Perm W, toLex (π : W → W) < toLex (σ : W → W) → f π = 0 :=
      fun π hπ => ih _ hπ π rfl
    have fix : ∀ {a b m : W}, i ≤ a → i ≤ b → m < i → Equiv.swap a b m = m := fun ha hb hm =>
      Equiv.swap_apply_of_ne_of_ne (hm.trans_le ha).ne (hm.trans_le hb).ne
    have e1 := rel hf hij.ne hik.ne hil.ne hjk.ne hjl.ne hkl σ
    have z1 : f (σ * Equiv.swap k j * Equiv.swap l i) = 0 := small _ <| lex_lt i
      (fun m hm => by simp [fix hik.le hij.le hm, fix hil.le le_rfl hm])
      (by simpa [Equiv.swap_apply_of_ne_of_ne hkl.symm hjl.ne'] using h3)
    have z2 : f (σ * Equiv.swap k l * Equiv.swap j i) = 0 := small _ <| lex_lt i
      (fun m hm => by simp [fix hik.le hil.le hm, fix hij.le le_rfl hm])
      (by simpa [Equiv.swap_apply_of_ne_of_ne hjk.ne hjl.ne] using h1)
    have z3 : f (σ * Equiv.swap k i * Equiv.swap j l) = 0 := small _ <| lex_lt i
      (fun m hm => by simp [fix hik.le le_rfl hm, fix hij.le hil.le hm])
      (by simpa [Equiv.swap_apply_of_ne_of_ne hij.ne hil.ne] using h2)
    have z4 : f (σ * Equiv.swap k j * Equiv.swap k l) = 0 := small _ <| lex_lt j
      (fun m hm => by
        simp [Equiv.swap_apply_of_ne_of_ne (hm.trans hjk).ne (hm.trans hjl).ne,
          Equiv.swap_apply_of_ne_of_ne (hm.trans hjk).ne hm.ne])
      (by simpa [Equiv.swap_apply_of_ne_of_ne hjk.ne hjl.ne] using h5)
    have ci : Equiv.swap k j (Equiv.swap k l i) = i := by
      rw [Equiv.swap_apply_of_ne_of_ne hik.ne hil.ne, Equiv.swap_apply_of_ne_of_ne hik.ne hij.ne]
    have z5 : f (σ * Equiv.swap k j * Equiv.swap l i * Equiv.swap k j * Equiv.swap k l) = 0 :=
      small _ <| lex_lt i
      (fun m hm => by simp [fix hik.le hij.le hm, fix hil.le le_rfl hm, fix hik.le hil.le hm])
      (by simpa [ci, Equiv.swap_apply_of_ne_of_ne hkl.symm hjl.ne'] using h3)
    have z6 : f (σ * Equiv.swap k l * Equiv.swap j i * Equiv.swap k j * Equiv.swap k l) = 0 :=
      small _ <| lex_lt i
      (fun m hm => by simp [fix hik.le hij.le hm, fix hij.le le_rfl hm, fix hik.le hil.le hm])
      (by simpa [ci, Equiv.swap_apply_of_ne_of_ne hjk.ne hjl.ne] using h1)
    have z7 : f (σ * Equiv.swap k i * Equiv.swap j l * Equiv.swap k j * Equiv.swap k l) = 0 :=
      small _ <| lex_lt i
      (fun m hm => by
        simp [fix hik.le hij.le hm, fix hik.le le_rfl hm, fix hik.le hil.le hm, fix hij.le hil.le hm])
      (by simpa [ci, Equiv.swap_apply_of_ne_of_ne hij.ne hil.ne] using h2)
    rw [z1, z2, z3, z4, z5, z6, z7] at e1
    linarith
  funext σ
  exact key _ σ rfl

omit [DecidableEq W] in
/-- The number of permutations that avoid the patterns. -/
theorem card_avoid : Nat.card {σ : Equiv.Perm W // Avoid σ} ≤
    (2 * (Fintype.card W - 1)).choose (Fintype.card W - 1) := by
  let g : W ≃o Fin (Fintype.card W) := (Fintype.orderIsoFinOfCardEq W rfl).symm
  let L : List W := (univ : Finset W).sort (· ≤ ·)
  have hL : ∀ a, a ∈ L := fun a => (mem_sort _).2 (mem_univ a)
  let wd : Equiv.Perm W → List ℕ := fun σ => L.map fun a => (g (σ a) : ℕ)
  have hg : ∀ {a b : W}, (g a : ℕ) < g b ↔ a < b := fun {a b} => by
    rw [← Fin.lt_def, g.lt_iff_lt]
  have ginj : Function.Injective fun a => (g a : ℕ) := fun a b h => g.injective (Fin.ext h)
  have winj : Function.Injective wd := fun σ π h => Equiv.ext fun a =>
    ginj (List.map_inj_left.1 h a (hL a))
  let T : Finset ℕ := univ.image fun a => (g a : ℕ)
  have hT : T.card = Fintype.card W := card_image_of_injective _ ginj
  have hsub : wd '' {σ | Avoid σ} ⊆ {l : List ℕ | l.Nodup ∧ l.toFinset = T ∧ Count.Av l} := by
    rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨(sort_nodup _ _).map fun a b h => σ.injective (ginj h), ?_, ?_⟩
    · ext y
      simp only [wd, T, List.mem_toFinset, List.mem_map, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨a, _, h⟩ => ⟨σ a, h⟩, fun ⟨a, h⟩ => ⟨σ.symm a, hL _, by rwa [σ.apply_symm_apply]⟩⟩
    · intro a b c d hs h1 h2 h3
      obtain ⟨M, hM, he⟩ := List.sublist_map_iff.1 hs
      match M, he with
      | [i, j, k, l], he =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        have hp : [i, j, k, l].Pairwise (· < ·) := (sortedLT_sort _).pairwise.sublist hM
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hp
        obtain ⟨p1, p2, p3, -⟩ := hp
        have ij := p1 j (by simp)
        have jk := p2 k (by simp)
        have jl := p2 l (by simp)
        have kl := p3 l (by simp)
        rw [hg] at h1 h2 h3
        exact ⟨hg.2 (hσ i j k l ij jk jl kl.ne h1 h2 h3), hg.2 (hσ i j l k ij jl jk kl.ne' h1 h3 h2)⟩
  have h1 := (Set.encard_le_encard hsub).trans (Count.encard_avoid T)
  rw [winj.encard_image, hT] at h1
  have h2 : Nat.card {σ : Equiv.Perm W // Avoid σ} = ({σ | Avoid σ} : Set (Equiv.Perm W)).ncard := rfl
  rw [h2, ← Nat.cast_le (α := ℕ∞), Set.Finite.cast_ncard_eq (Set.toFinite _)]
  exact h1

theorem finrank_HH_le_aux : finrank ℝ (HH W) ≤ (2 * (Fintype.card W - 1)).choose (Fintype.card W - 1) := by
  classical
  let r : HH W →ₗ[ℝ] ({σ : Equiv.Perm W // Avoid σ} → ℝ) :=
    { toFun := fun f σ => f.1 σ.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hr : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun f hf => Subtype.ext (eq_zero_of_avoid f.2 fun σ hσ => congrFun hf ⟨σ, hσ⟩)
  refine (LinearMap.finrank_le_finrank_of_injective hr).trans ?_
  rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]
  exact card_avoid

end order

/-- The dimension of `HH` is at most `(2 (n - 1)).choose (n - 1)`. -/
theorem finrank_HH_le {W : Type*} [Fintype W] [inst : DecidableEq W] :
    finrank ℝ (HH W) ≤ (2 * (Fintype.card W - 1)).choose (Fintype.card W - 1) := by
  let o : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  exact @finrank_HH_le_aux W _ o inst

end Octopus.Short
