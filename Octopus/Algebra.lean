/-
Copyright (c) 2026 Joe P. Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe P. Chen
-/
import Octopus.Finite
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin

/-!
# The identity `Q² = 24 Q` in the group algebra of every symmetric group

The identity is transported from maps of five points to the permutations of `W ⊕ ℕ`, and from there
to the permutations of `W`. The infinite set `ℕ` provides new points when some of the legs coincide.
-/

namespace Octopus

open MonoidAlgebra

section defs

variable {W : Type*} [DecidableEq W]

/-- `1 - (i j)` in the group algebra. -/
noncomputable def a (i j : W) : MonoidAlgebra ℤ (Equiv.Perm W) := 1 - single (Equiv.swap i j) 1

/-- `(1 - (i x)) + (1 - (j x)) - (1 - (i j))`; `x` is the center. -/
noncomputable def d (x i j : W) : MonoidAlgebra ℤ (Equiv.Perm W) := a i x + a j x - a i j

/-- `2 c_{ij} d_{kl} - d_{ij} d_{kl}` -/
noncomputable def t (x i j k l : W) : MonoidAlgebra ℤ (Equiv.Perm W) :=
  (2 * cc i j) • d x k l - d x i j * d x k l

/-- The sum of `t` over the six ordered pairings of the four legs. -/
noncomputable def Q (x i j k l : W) : MonoidAlgebra ℤ (Equiv.Perm W) :=
  t x i j k l + (t x k l i j + (t x i k j l + (t x j l i k + (t x i l j k + t x j k i l))))

end defs

/-! ### Transport along embeddings -/

section transport

variable {W W' : Type*} [DecidableEq W] [DecidableEq W']

theorem viaEmbedding_swap (e : W ↪ W') (i j : W) :
    (Equiv.swap i j).viaEmbedding e = Equiv.swap (e i) (e j) := by
  ext y
  by_cases hy : y ∈ Set.range e
  · obtain ⟨z, rfl⟩ := hy
    rw [Equiv.Perm.viaEmbedding_apply]
    simp only [Equiv.swap_apply_def, e.injective.eq_iff]
    split_ifs <;> rfl
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hy, Equiv.swap_apply_of_ne_of_ne]
    · rintro rfl; exact hy ⟨i, rfl⟩
    · rintro rfl; exact hy ⟨j, rfl⟩

/-- The homomorphism of group algebras induced by an embedding. -/
noncomputable def lift (e : W ↪ W') :
    MonoidAlgebra ℤ (Equiv.Perm W) →+* MonoidAlgebra ℤ (Equiv.Perm W') :=
  mapDomainRingHom ℤ (Equiv.Perm.viaEmbeddingHom e)

theorem lift_a (e : W ↪ W') (i j : W) : lift e (a i j) = a (e i) (e j) := by
  rw [a, a, map_sub, map_one, lift, mapDomainRingHom_apply, mapDomain_single,
    Equiv.Perm.viaEmbeddingHom_apply, viaEmbedding_swap]

theorem lift_d (e : W ↪ W') (x i j : W) : lift e (d x i j) = d (e x) (e i) (e j) := by
  simp only [d, map_add, map_sub, lift_a]

theorem cc_map (e : W ↪ W') (i j : W) : cc (e i) (e j) = cc i j := by
  simp only [cc, e.injective.eq_iff]

theorem lift_t (e : W ↪ W') (x i j k l : W) :
    lift e (t x i j k l) = t (e x) (e i) (e j) (e k) (e l) := by
  simp only [t, map_sub, map_mul, map_zsmul, lift_d, cc_map]

theorem lift_Q (e : W ↪ W') (x i j k l : W) :
    lift e (Q x i j k l) = Q (e x) (e i) (e j) (e k) (e l) := by
  simp only [Q, map_add, lift_t]

omit [DecidableEq W] [DecidableEq W'] in
theorem lift_injective (e : W ↪ W') : Function.Injective (lift e) :=
  mapDomain_injective (Equiv.Perm.viaEmbeddingHom_injective e)

end transport

/-! ### Five points -/

/-- A permutation of five points as a map. -/
def toMap : Equiv.Perm (Fin 5) →* Map5 where
  toFun g := ⇑g
  map_one' := rfl
  map_mul' _ _ := rfl

theorem toMap_injective : Function.Injective toMap := fun _ _ h => Equiv.ext (congrFun h)

/-- The homomorphism of the group algebra into the monoid algebra. -/
noncomputable def five : MonoidAlgebra ℤ (Equiv.Perm (Fin 5)) →+* MonoidAlgebra ℤ Map5 :=
  mapDomainRingHom ℤ toMap

theorem five_a (i j : Fin 5) : five (a i j) = ev (aL i j) := by
  have h1 : dec (enc id) = 1 := dec_enc _
  have h2 : dec (swc i j) = toMap (Equiv.swap i j) := by
    rw [swc, dec_enc]; funext z; exact (Equiv.swap_apply_def i j z).symm
  rw [a, map_sub, map_one, five, mapDomainRingHom_apply, mapDomain_single, aL, ev_cons, ev_cons,
    ev_nil, add_zero, h1, h2, single_neg, ← sub_eq_add_neg]
  rfl

theorem five_d (i j : Fin 5) : five (d 4 i j) = ev (dL i j) := by
  rw [d, dL, ev_norm, ev_append, ev_append, ev_scale, ← five_a, ← five_a, ← five_a, map_sub,
    map_add, neg_one_zsmul]
  rw [sub_eq_add_neg, add_assoc]

theorem five_t (i j k l : Fin 5) : five (t 4 i j k l) = ev (tL i j k l) := by
  rw [t, tL, ev_append, ev_scale, ev_scale, ev_mulL, ← five_d, ← five_d, map_sub, map_zsmul,
    map_mul, neg_one_zsmul, sub_eq_add_neg]

theorem five_Q (i j k l : Fin 5) : five (Q 4 i j k l) = ev (qL i j k l) := by
  simp only [Q, qL, ev_norm, ev_append, map_add, five_t]

theorem five_injective : Function.Injective five := mapDomain_injective toMap_injective

theorem Q_sq_five (b : Fin 2) (c : Fin 3) (e : Fin 4) :
    Q (4 : Fin 5) 0 (b.castLE (by decide)) (c.castLE (by decide)) (e.castLE (by decide)) *
      Q (4 : Fin 5) 0 (b.castLE (by decide)) (c.castLE (by decide)) (e.castLE (by decide)) =
    (24 : ℤ) •
      Q (4 : Fin 5) 0 (b.castLE (by decide)) (c.castLE (by decide)) (e.castLE (by decide)) := by
  apply five_injective
  rw [map_mul, map_zsmul, five_Q, ev_qL_sq]

/-! ### All symmetric groups -/

/-- Four legs in an infinite set are the images of a tuple in the order of first occurrence. -/
theorem exists_embedding {V : Type*} [Infinite V] (x i j k l : V)
    (hi : i ≠ x) (hj : j ≠ x) (hk : k ≠ x) (hl : l ≠ x) :
    ∃ (e : Fin 5 ↪ V) (b : Fin 2) (c : Fin 3) (m : Fin 4), e 4 = x ∧ e 0 = i ∧
      e (b.castLE (by decide)) = j ∧ e (c.castLE (by decide)) = k ∧
      e (m.castLE (by decide)) = l := by
  classical
  -- a new point, equal to `y` if `y` is not yet used
  have new : ∀ (s : Finset V) (y : V), ∃ z, z ∉ s ∧ (y ∈ s ∨ y = z) := by
    intro s y
    by_cases hy : y ∈ s
    · obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset s
      exact ⟨z, hz, Or.inl hy⟩
    · exact ⟨y, hy, Or.inr rfl⟩
  obtain ⟨p, hp, hjp⟩ := new {x, i} j
  obtain ⟨q, hq, hkq⟩ := new {x, i, p} k
  obtain ⟨r, hr, hlr⟩ := new {x, i, p, q} l
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp hq hr hjp hkq hlr
  have hinj : Function.Injective ![i, p, q, r, x] := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [eq_comm]
  refine ⟨⟨![i, p, q, r, x], hinj⟩, if j = i then 0 else 1,
    if k = i then 0 else if k = p then 1 else 2,
    if l = i then 0 else if l = p then 1 else if l = q then 2 else 3, rfl, rfl, ?_, ?_, ?_⟩
  · rcases hjp with (h | h) | h
    · exact absurd h hj
    · simp [h]
    · have : j ≠ i := h ▸ hp.2
      rw [ite_eq_right this]; exact h.symm
  · rcases hkq with (h | h | h) | h
    · exact absurd h hk
    · simp [h]
    · have : k ≠ i := h ▸ hp.2
      rw [ite_eq_right this, ite_eq_left h]; exact h.symm
    · have h1 : k ≠ i := h ▸ hq.2.1
      have h2 : k ≠ p := h ▸ hq.2.2
      rw [ite_eq_right h1, ite_eq_right h2]; exact h.symm
  · rcases hlr with (h | h | h | h) | h
    · exact absurd h hl
    · simp [h]
    · have : l ≠ i := h ▸ hp.2
      rw [ite_eq_right this, ite_eq_left h]; exact h.symm
    · have h1 : l ≠ i := h ▸ hq.2.1
      have h2 : l ≠ p := h ▸ hq.2.2
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h]; exact h.symm
    · have h1 : l ≠ i := h ▸ hr.2.1
      have h2 : l ≠ p := h ▸ hr.2.2.1
      have h3 : l ≠ q := h ▸ hr.2.2.2
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; exact h.symm

/-- `Q² = 24 Q` for every center and all legs, also when some legs coincide. -/
theorem Q_sq {W : Type*} [DecidableEq W] (x i j k l : W)
    (hi : i ≠ x) (hj : j ≠ x) (hk : k ≠ x) (hl : l ≠ x) :
    Q x i j k l * Q x i j k l = (24 : ℤ) • Q x i j k l := by
  let u : W ↪ W ⊕ ℕ := Function.Embedding.inl
  have hu : ∀ {y : W}, y ≠ x → u y ≠ u x := fun h h' => h (u.injective h')
  obtain ⟨e, b, c, m, hx, h1, h2, h3, h4⟩ :=
    exists_embedding (u x) (u i) (u j) (u k) (u l) (hu hi) (hu hj) (hu hk) (hu hl)
  apply lift_injective u
  rw [map_mul, map_zsmul, lift_Q, ← hx, ← h1, ← h2, ← h3, ← h4, ← lift_Q, ← map_mul, ← map_zsmul,
    Q_sq_five]

end Octopus
