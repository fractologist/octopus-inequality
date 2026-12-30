/-
Copyright (c) 2026 Joe P. Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe P. Chen
-/
import Octopus.Short.HookDim
import Mathlib.Algebra.Algebra.Operations

/-!
# Products of an orthonormal family in the exterior algebra

Let `u` be an orthonormal family in `U` (vectors with coordinate sum `0`). The operators `T k = ε_k ι_k` and
`ε_a ι_b + ε_b ι_a` belong to the linear span `BB` of the permutations, because `D = 2 ε_v ι_v` for all real weights.
On the products `uF A` of the `u k`, `k ∈ A`, the operator `T k` is `1` if `k ∈ A` and `0` otherwise, and
the other operators exchange one factor. So `BB` contains an operator that maps `uF B` to a multiple of `uF A` and all other
products to `0`, if `|A| = |B|`.
-/

namespace Octopus.Short

open Finset Module

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The span of the permutations in the endomorphisms of the exterior algebra. -/
noncomputable def BB (W : Type*) [Fintype W] [DecidableEq W] : Submodule ℝ (Module.End ℝ (Ext W)) :=
  Submodule.span ℝ (Set.range (ext : Equiv.Perm W →* Module.End ℝ (Ext W)))

theorem ext_mem (σ : Equiv.Perm W) : ext σ ∈ BB W := Submodule.subset_span ⟨σ, rfl⟩

theorem one_mem_BB : (1 : Module.End ℝ (Ext W)) ∈ BB W := by
  rw [← map_one (ext : Equiv.Perm W →* Module.End ℝ (Ext W))]; exact ext_mem 1

theorem mul_mem_BB {X Y : Module.End ℝ (Ext W)} (hX : X ∈ BB W) (hY : Y ∈ BB W) : X * Y ∈ BB W := by
  have h := Submodule.mul_mem_mul hX hY
  rw [BB, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨σ, rfl⟩, _, ⟨π, rfl⟩, rfl⟩
  exact ⟨σ * π, map_mul _ _ _⟩

theorem list_prod_mem {l : List (Module.End ℝ (Ext W))} (h : ∀ X ∈ l, X ∈ BB W) : l.prod ∈ BB W := by
  induction l with
  | nil => exact one_mem_BB
  | cons X l ih =>
    rw [List.prod_cons]
    exact mul_mem_BB (h X List.mem_cons_self) (ih fun Y hY => h Y (List.mem_cons_of_mem _ hY))

theorem DR_mem (x : W) (w : W → ℝ) : DR ext x w ∈ BB W :=
  Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ <|
    add_mem (sub_mem (sub_mem one_mem_BB (ext_mem _)) (ext_mem _)) (ext_mem _)

/-- Every vector with coordinate sum `0` is the vector of its own weights. -/
theorem vec_self (x : W) {u : W → ℝ} (hu : u ∈ U0 W) : vec x u = u := by
  have h0 : ∑ i, u i = 0 := by
    have h : ∑ i, (1 : ℝ) * u i = 0 := hu
    simpa using h
  rw [← add_sum_erase univ _ (mem_univ x)] at h0
  funext a
  have h1 : vec x u a = ∑ i ∈ univ.erase x, u i * ((Pi.single i 1 : W → ℝ) a - (Pi.single x 1 : W → ℝ) a) := by
    rw [vec, Finset.sum_apply]; rfl
  rw [h1]
  simp only [Pi.single_apply, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rcases eq_or_ne a x with rfl | hax
  · have h2 : ∑ i ∈ univ.erase a, (if a = i then u i else 0) = 0 :=
      sum_eq_zero fun i hi => ite_eq_right (mem_erase.1 hi).1.symm
    simp only [h2, ite_true]
    linarith
  · rw [sum_ite_eq, ite_eq_left (mem_erase.2 ⟨hax, mem_univ a⟩)]
    simp [hax]

/-- `ε_u ι_u` is in the span of the permutations. -/
theorem T_mem [Nonempty W] {u : W → ℝ} (hu : u ∈ U0 W) : eps u * con u ∈ BB W := by
  obtain ⟨x⟩ := ‹Nonempty W›
  have h := DR_ext x u
  rw [vec_self x hu] at h
  have h1 : eps u * con u = (2⁻¹ : ℝ) • DR ext x u := by
    rw [h, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [h1]
  exact Submodule.smul_mem _ _ (DR_mem x u)

theorem R_mem [Nonempty W] {a b : W → ℝ} (ha : a ∈ U0 W) (hb : b ∈ U0 W) :
    eps a * con b + eps b * con a ∈ BB W := by
  have h : eps a * con b + eps b * con a =
      eps (a + b) * con (a + b) - eps a * con a - eps b * con b := by
    simp only [map_add, mul_add, add_mul]; abel
  rw [h]
  exact sub_mem (sub_mem (T_mem (add_mem ha hb)) (T_mem ha)) (T_mem hb)

section family

variable {I : Type*} [DecidableEq I] (u : I → W → ℝ)

/-- The product of the `u k`, `k ∈ l`. -/
noncomputable def wd (l : List I) : Ext W := (l.map fun k => ExteriorAlgebra.ι ℝ (u k)).prod

omit [Fintype W] [DecidableEq W] [DecidableEq I] in
theorem wd_cons (k : I) (l : List I) : wd u (k :: l) = ExteriorAlgebra.ι ℝ (u k) * wd u l := by
  rw [wd, List.map_cons, List.prod_cons]; rfl

omit [Fintype W] [DecidableEq W] [DecidableEq I] in
theorem wd_perm {l l' : List I} (h : l.Perm l') : wd u l = wd u l' ∨ wd u l = -wd u l' := by
  induction h with
  | nil => exact Or.inl rfl
  | cons k _ ih =>
    rw [wd_cons, wd_cons]
    rcases ih with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h, mul_neg])
  | swap a b l =>
    simp only [wd_cons]
    exact Or.inr (ι_anti _ _ _)
  | trans _ _ h1 h2 =>
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> simp

omit [Fintype W] [DecidableEq W] [DecidableEq I] in
theorem wd_mem [Fintype W] [DecidableEq W] (hU : ∀ k, u k ∈ U0 W) (l : List I) : wd u l ∈ La (U0 W) l.length := by
  induction l with
  | nil => exact Submodule.one_le.1 le_rfl
  | cons k l ih => rw [wd_cons]; exact eps_La (hU k) ih

variable {u} (ho : ∀ i j, dot (u i) (u j) = if i = j then 1 else 0)

include ho

theorem con_wd_of_notMem {b : I} {l : List I} (h : b ∉ l) : con (u b) (wd u l) = 0 := by
  induction l with
  | nil => exact CliffordAlgebra.contractLeft_one (Q := (0 : QuadraticForm ℝ (W → ℝ))) (dot (u b))
  | cons k l ih =>
    rw [List.mem_cons, not_or] at h
    rw [wd_cons, con_mul, ih h.2, ho, ite_eq_right h.1, zero_smul, mul_zero, sub_zero]

theorem con_wd_cons {b : I} {l : List I} (h : b ∉ l) : con (u b) (wd u (b :: l)) = wd u l := by
  rw [wd_cons, con_mul, con_wd_of_notMem ho h, ho, ite_eq_left rfl, one_smul, mul_zero, sub_zero]

theorem wd_ne_zero {l : List I} (h : l.Nodup) : wd u l ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    intro h0
    apply ih h2
    rw [← con_wd_cons ho h1, h0, map_zero]

/-- `T k` counts the factor `u k`. -/
theorem T_wd (k : I) {l : List I} (h : l.Nodup) :
    eps (u k) (con (u k) (wd u l)) = if k ∈ l then wd u l else 0 := by
  induction l with
  | nil => rw [con_wd_of_notMem ho List.not_mem_nil, map_zero, ite_eq_right List.not_mem_nil]
  | cons j l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rcases eq_or_ne k j with rfl | hkj
    · rw [con_wd_cons ho h1, ite_eq_left List.mem_cons_self, wd_cons]; rfl
    · rw [wd_cons, con_mul, ho, ite_eq_right hkj, zero_smul, zero_sub, map_neg, eps_apply, ι_anti, neg_neg,
        ← eps_apply (u k), ih h2]
      by_cases hk : k ∈ l <;> simp [hk, hkj]

/-- `ε_a ι_b` replaces the factor `u b` by `u a`. -/
theorem swap_wd (a : I) {b : I} : ∀ {l₁ l₂ : List I}, (l₁ ++ b :: l₂).Nodup →
    eps (u a) (con (u b) (wd u (l₁ ++ b :: l₂))) = wd u (l₁ ++ a :: l₂)
  | [], l₂, h => by
    rw [List.nil_append, con_wd_cons ho (List.nodup_cons.1 h).1, List.nil_append, wd_cons]; rfl
  | j :: l₁, l₂, h => by
    rw [List.cons_append] at h ⊢
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    have hbj : b ≠ j := fun h => h1 (h ▸ by simp)
    rw [wd_cons, con_mul, ho, ite_eq_right hbj, zero_smul, zero_sub, map_neg, eps_apply, ι_anti, neg_neg,
      ← eps_apply (u a), swap_wd a h2, List.cons_append, wd_cons]

variable (u) in
/-- The product over a finite set. -/
noncomputable def uF (A : Finset I) : Ext W := wd u A.toList

omit [DecidableEq I] ho in
theorem uF_mem (hU : ∀ k, u k ∈ U0 W) (A : Finset I) : uF u A ∈ La (U0 W) A.card := by
  rw [← A.length_toList]; exact wd_mem u hU _

theorem uF_ne_zero (A : Finset I) : uF u A ≠ 0 := wd_ne_zero ho A.nodup_toList

theorem T_uF (k : I) (A : Finset I) : eps (u k) (con (u k) (uF u A)) = if k ∈ A then uF u A else 0 := by
  rw [uF, T_wd ho k A.nodup_toList]; simp only [mem_toList]

omit [Fintype W] [DecidableEq W] [DecidableEq I] ho in
theorem wd_eq_uF {l : List I} [DecidableEq I] {A : Finset I} (hl : l.Nodup) (h : l.toFinset = A) :
    ∃ c : ℝ, c ≠ 0 ∧ wd u l = c • uF u A := by
  have hp : l.Perm A.toList := by
    rw [List.perm_ext_iff_of_nodup hl A.nodup_toList]
    intro a; rw [mem_toList, ← h, List.mem_toFinset]
  rcases wd_perm u hp with h1 | h1
  · exact ⟨1, one_ne_zero, by rw [one_smul]; exact h1⟩
  · exact ⟨-1, by norm_num, by rw [neg_one_smul]; exact h1⟩

variable [Nonempty W] (hU : ∀ k, u k ∈ U0 W)

include hU

/-- Any product can be changed into any other product with the same number of factors. -/
theorem exists_map (m : ℕ) : ∀ A B : Finset I, A.card = B.card → (B \ A).card = m →
    ∃ Y ∈ BB W, ∃ c : ℝ, c ≠ 0 ∧ Y (uF u B) = c • uF u A := by
  induction m with
  | zero =>
    intro A B hc h0
    have hs : B ⊆ A := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h0)
    obtain rfl := eq_of_subset_of_card_le hs hc.le
    exact ⟨1, one_mem_BB, 1, one_ne_zero, by rw [one_smul]; rfl⟩
  | succ m ih =>
    intro A B hc hm
    obtain ⟨b, hb⟩ := card_pos.1 (by omega : 0 < (B \ A).card)
    have hAB : 0 < (A \ B).card := by rw [card_sdiff_comm hc]; omega
    obtain ⟨a, ha⟩ := card_pos.1 hAB
    obtain ⟨hbB, hbA⟩ := mem_sdiff.1 hb
    obtain ⟨haA, haB⟩ := mem_sdiff.1 ha
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (mem_toList.2 hbB)
    have hn : (l₁ ++ b :: l₂).Nodup := hl ▸ B.nodup_toList
    have hnot : a ∉ l₁ ++ b :: l₂ := by rw [← hl, mem_toList]; exact haB
    have hn' : (l₁ ++ a :: l₂).Nodup := by
      rw [List.nodup_middle, List.nodup_cons] at hn ⊢
      refine ⟨fun h => hnot ?_, hn.2⟩
      simp only [List.mem_append, List.mem_cons] at h ⊢
      tauto
    have hB : B = (l₁ ++ b :: l₂).toFinset := by rw [← hl, toList_toFinset]
    have hset : (l₁ ++ a :: l₂).toFinset = insert a (B.erase b) := by
      rw [List.nodup_middle, List.nodup_cons] at hn
      ext y
      rw [hB]
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons, mem_insert, mem_erase]
      have : y ∈ l₁ ++ l₂ → y ≠ b := fun h h' => hn.1 (h' ▸ h)
      rw [List.mem_append] at this
      tauto
    obtain ⟨c, hc0, hcw⟩ := wd_eq_uF (u := u) hn' hset
    have hX : (eps (u a) * con (u b) + eps (u b) * con (u a)) (uF u B) = c • uF u (insert a (B.erase b)) := by
      change eps (u a) (con (u b) (wd u B.toList)) + eps (u b) (con (u a) (wd u B.toList)) = _
      rw [hl, swap_wd ho a hn, con_wd_of_notMem ho hnot, map_zero, add_zero, hcw]
    have hab : a ≠ b := fun h => haB (h ▸ hbB)
    have hca : (insert a (B.erase b)).card = B.card := by
      rw [card_insert_of_notMem fun h => haB (mem_of_mem_erase h), card_erase_of_mem hbB]
      have := card_pos.2 ⟨b, hbB⟩
      omega
    have hsd : insert a (B.erase b) \ A = (B \ A).erase b := by
      ext y
      simp only [mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨h1, h2⟩, h3⟩
        · exact absurd haA h3
        · exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
    obtain ⟨Y, hY, c', hc', hY'⟩ := ih A (insert a (B.erase b)) (hc.trans hca.symm)
      (by rw [hsd, card_erase_of_mem hb, hm]; rfl)
    refine ⟨Y * (eps (u a) * con (u b) + eps (u b) * con (u a)), mul_mem_BB hY (R_mem (hU a) (hU b)),
      c * c', mul_ne_zero hc0 hc', ?_⟩
    change Y ((eps (u a) * con (u b) + eps (u b) * con (u a)) (uF u B)) = _
    rw [hX, map_smul, hY', smul_smul]

/-- The projection onto one product. -/
theorem exists_proj [Fintype I] (A : Finset I) :
    ∃ E ∈ BB W, ∀ C : Finset I, E (uF u C) = if C = A then uF u C else 0 := by
  let F : I → Module.End ℝ (Ext W) := fun k =>
    if k ∈ A then eps (u k) * con (u k) else 1 - eps (u k) * con (u k)
  have hF : ∀ k, F k ∈ BB W := fun k => by
    by_cases hk : k ∈ A
    · simp only [F, hk, ite_true]; exact T_mem (hU k)
    · simp only [F, hk, ite_false]; exact sub_mem one_mem_BB (T_mem (hU k))
  have hFu : ∀ k C, F k (uF u C) = if (k ∈ C ↔ k ∈ A) then uF u C else 0 := fun k C => by
    have h1 : (eps (u k) * con (u k)) (uF u C) = if k ∈ C then uF u C else 0 := T_uF ho k C
    by_cases hk : k ∈ A
    · simp only [F, hk, ite_true, h1, iff_true]
    · simp only [F, hk, ite_false, iff_false, LinearMap.sub_apply, h1, one_apply_eq_self]
      by_cases hC : k ∈ C <;> simp [hC]
  have hl : ∀ (l : List I) C, (l.map F).prod (uF u C) =
      if (∀ k ∈ l, (k ∈ C ↔ k ∈ A)) then uF u C else 0 := by
    intro l C
    induction l with
    | nil => simp
    | cons k l ih =>
      have hc : (∀ j ∈ k :: l, (j ∈ C ↔ j ∈ A)) ↔ ((k ∈ C ↔ k ∈ A) ∧ ∀ j ∈ l, (j ∈ C ↔ j ∈ A)) :=
        List.forall_mem_cons
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih]
      by_cases h : ∀ k ∈ l, (k ∈ C ↔ k ∈ A)
      · rw [ite_eq_left h, hFu]
        by_cases hk : k ∈ C ↔ k ∈ A
        · rw [ite_eq_left hk, ite_eq_left (hc.2 ⟨hk, h⟩)]
        · rw [ite_eq_right hk, ite_eq_right fun h' => hk (hc.1 h').1]
      · rw [ite_eq_right h, map_zero, ite_eq_right fun h' => h (hc.1 h').2]
  refine ⟨((univ : Finset I).toList.map F).prod, list_prod_mem ?_, fun C => ?_⟩
  · intro X hX
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hX
    exact hF k
  · rw [hl]
    have : (∀ k ∈ (univ : Finset I).toList, (k ∈ C ↔ k ∈ A)) ↔ C = A :=
      ⟨fun h => Finset.ext fun k => h k (mem_toList.2 (mem_univ k)), fun h k _ => by rw [h]⟩
    simp only [this]

/-- A linear functional that is `1` at `uF A` and `0` at the other products. -/
theorem exists_dual [Fintype I] (A : Finset I) :
    ∃ l : Module.Dual ℝ (Ext W), ∀ C : Finset I, l (uF u C) = if C = A then 1 else 0 := by
  obtain ⟨E, -, hE⟩ := exists_proj ho hU A
  obtain ⟨l, hl⟩ : ∃ l : Module.Dual ℝ (Ext W), l (uF u A) ≠ 0 := by
    by_contra h
    exact uF_ne_zero ho A ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 (by simpa using h))
  refine ⟨(l (uF u A))⁻¹ • l.comp E, fun C => ?_⟩
  rw [LinearMap.smul_apply, LinearMap.comp_apply, hE]
  by_cases h : C = A
  · subst h; simp [hl]
  · simp [h]

/-- The operator that maps `uF B` to a multiple of `uF A`, and the other products to `0`. -/
theorem exists_unit [Fintype I] {A B : Finset I} (h : A.card = B.card) :
    ∃ X ∈ BB W, ∃ c : ℝ, c ≠ 0 ∧ ∀ C : Finset I, X (uF u C) = if C = B then c • uF u A else 0 := by
  obtain ⟨Y, hY, c, hc, hYB⟩ := exists_map ho hU _ A B h rfl
  obtain ⟨E, hE, hEB⟩ := exists_proj ho hU B
  refine ⟨Y * E, mul_mem_BB hY hE, c, hc, fun C => ?_⟩
  rw [mul_apply_eq_comp, hEB]
  by_cases h : C = B
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, hYB]
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

end family

end Octopus.Short
