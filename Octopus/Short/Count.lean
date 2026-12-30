/-
Copyright (c) 2026 Joe P. Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe P. Chen
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Counting the words that avoid the patterns 4213, 4231, 4312, and 4321

A word avoids these patterns if and only if, for all letters `a, b, c, d` in this order with
`b, c, d < a`, the letter `b` is the smallest of the four. We show that there are at most
`(2 (n - 1)).choose (n - 1)` such permutations of `n` letters.

The recursion reads the word from the left. Let `S` be the set of the unused letters that are smaller than some
letter already used, and let `T` be the set of the other unused letters. Then the count is bounded by a
function `ca` of the two cardinalities.
-/

namespace Octopus.Short.Count

open Finset

/-- The word avoids the four patterns. -/
def Av (l : List ℕ) : Prop :=
  ∀ a b c d, [a, b, c, d].Sublist l → b < a → c < a → d < a → b < c ∧ b < d

/-- For all three letters in this order, the first one is the smallest. -/
def Good (l : List ℕ) : Prop := ∀ b c d, [b, c, d].Sublist l → b < c ∧ b < d

/-- The words that remain to be read. -/
def WS (S T : Finset ℕ) : Set (List ℕ) :=
  {l | l.Nodup ∧ l.toFinset = S ∪ T ∧ Good (l.filter (· ∈ S)) ∧ Av l}

/-- The words whose first letter is in `T`. -/
def WA (S T : Finset ℕ) : Set (List ℕ) :=
  {l | l.Nodup ∧ l.toFinset = S ∪ T ∧ Av l ∧ ∃ x ∈ T, ∃ l', l = x :: l'}

/-- The bound for `WS`. -/
def ca : ℕ → ℕ → ℕ
  | 0, t => (2 * (t - 1)).choose (t - 1)
  | 1, t => (2 * t).choose t
  | s + 2, t => 2 * (s + 2 * t + 1).choose t

/-- The bound for `WA`. -/
def cA : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, t + 1 => (2 * t).choose t
  | 1, t + 1 => (2 * t + 2).choose (t + 1) - (2 * t).choose t
  | s + 2, t + 1 => 2 * (s + 2 + 2 * t).choose t

theorem central_le (t : ℕ) : (2 * t).choose t ≤ (2 * t + 2).choose (t + 1) := by
  rw [Nat.choose_succ_succ, Nat.choose_succ_succ]; omega

theorem recA (s t : ℕ) : ca s t + cA (s + 1) t = cA s (t + 1) := by
  match s, t with
  | 0, 0 => rfl
  | 0, t + 1 =>
    have := central_le t
    change (2 * t).choose t + ((2 * t + 2).choose (t + 1) - (2 * t).choose t) = (2 * (t + 1)).choose (t + 1)
    rw [Nat.mul_succ]; omega
  | 1, 0 => rfl
  | 1, t + 1 =>
    change (2 * t + 2).choose (t + 1) + 2 * (0 + 2 + 2 * t).choose t =
      (2 * t + 2 + 2).choose (t + 1 + 1) - (2 * t + 2).choose (t + 1)
    have h1 : (2 * t + 2).choose (t + 2) = (2 * t + 2).choose t :=
      Nat.choose_symm_of_eq_add (by omega)
    have h2 : (2 * t + 2 + 2).choose (t + 1 + 1) = (2 * t + 2).choose t + (2 * t + 2).choose (t + 1) +
        ((2 * t + 2).choose (t + 1) + (2 * t + 2).choose (t + 2)) := by
      rw [Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_succ_succ (2 * t + 2) (t + 1)]
    rw [show 0 + 2 + 2 * t = 2 * t + 2 by omega]; omega
  | s + 2, 0 => simp [ca, cA]
  | s + 2, t + 1 =>
    change 2 * (s + 2 * (t + 1) + 1).choose (t + 1) + 2 * (s + 1 + 2 + 2 * t).choose t =
      2 * (s + 2 + 2 * (t + 1)).choose (t + 1)
    have := Nat.choose_succ_succ' (s + 2 * t + 3) t
    rw [show s + 2 + 2 * (t + 1) = (s + 2 * t + 3) + 1 by omega,
      show s + 2 * (t + 1) + 1 = s + 2 * t + 3 by omega, show s + 1 + 2 + 2 * t = s + 2 * t + 3 by omega]
    omega

theorem recS (s t : ℕ) : (if s = 1 then 2 else 1) * ca s t + cA (s + 1) t = ca (s + 1) t := by
  match s, t with
  | 0, 0 => rfl
  | 0, t + 1 =>
    have := central_le t
    change 1 * (2 * t).choose t + ((2 * t + 2).choose (t + 1) - (2 * t).choose t) = (2 * t + 2).choose (t + 1)
    omega
  | 1, 0 => rfl
  | 1, t + 1 =>
    change 2 * (2 * t + 2).choose (t + 1) + 2 * (0 + 2 + 2 * t).choose t =
      2 * (0 + 2 * (t + 1) + 1).choose (t + 1)
    have := Nat.choose_succ_succ' (2 * t + 2) t
    rw [show 0 + 2 * (t + 1) + 1 = (2 * t + 2) + 1 by omega,
      show 0 + 2 + 2 * t = 2 * t + 2 by omega]
    omega
  | s + 2, 0 => simp [ca, cA]
  | s + 2, t + 1 =>
    rw [ite_eq_right (by omega)]
    change 1 * (2 * (s + 2 * (t + 1) + 1).choose (t + 1)) + 2 * (s + 1 + 2 + 2 * t).choose t =
      2 * (s + 1 + 2 * (t + 1) + 1).choose (t + 1)
    have := Nat.choose_succ_succ' (s + 2 * t + 3) t
    rw [show s + 1 + 2 * (t + 1) + 1 = (s + 2 * t + 3) + 1 by omega,
      show s + 2 * (t + 1) + 1 = s + 2 * t + 3 by omega, show s + 1 + 2 + 2 * t = s + 2 * t + 3 by omega]
    omega

theorem Av.tail {x : ℕ} {l : List ℕ} (h : Av (x :: l)) : Av l :=
  fun a b c d hs => h a b c d (hs.cons x)

theorem pair_sublist {y z : ℕ} (hyz : y ≠ z) : ∀ {l : List ℕ}, y ∈ l → z ∈ l →
    [y, z].Sublist l ∨ [z, y].Sublist l
  | [], hy, _ => absurd hy List.not_mem_nil
  | a :: l, hy, hz => by
    rcases List.mem_cons.1 hy with rfl | hy'
    · have hz' := (List.mem_cons.1 hz).resolve_left hyz.symm
      exact Or.inl ((List.singleton_sublist.2 hz').cons_cons _)
    rcases List.mem_cons.1 hz with rfl | hz'
    · exact Or.inr ((List.singleton_sublist.2 hy').cons_cons _)
    · exact (pair_sublist hyz hy' hz').imp (·.cons a) (·.cons a)

/-- Removal of a first letter in `S`. -/
theorem cons_S {S T : Finset ℕ} (hST : ∀ s ∈ S, ∀ t ∈ T, s < t) {x : ℕ} {l : List ℕ}
    (h : x :: l ∈ WS S T) (hx : x ∈ S) : l ∈ WS (S.erase x) T := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨hxl, h1⟩ := List.nodup_cons.1 h1
  have hxT : x ∉ T := fun ht => lt_irrefl _ (hST x hx x ht)
  refine ⟨h1, ?_, ?_, h4.tail⟩
  · ext y
    have := Finset.ext_iff.1 h2 y
    simp only [List.toFinset_cons, mem_insert, List.mem_toFinset, mem_union, mem_erase] at this ⊢
    by_cases hy : y = x
    · subst hy; simp [hxl, hxT]
    · simpa [hy] using this
  · have : l.filter (· ∈ S.erase x) = l.filter (· ∈ S) := by
      refine List.filter_congr fun y hy => ?_
      have hyx : y ≠ x := fun h => hxl (h ▸ hy)
      simp [hyx]
    rw [this]
    intro b c d hs
    refine h3 b c d ?_
    rw [List.filter_cons_of_pos (by simpa using hx)]
    exact hs.cons x

/-- If `S` has at least three letters, then a first letter in `S` is the smallest one. -/
theorem first_min {S T : Finset ℕ} {x : ℕ} {l : List ℕ} (h : x :: l ∈ WS S T) (hx : x ∈ S)
    (hS : 3 ≤ S.card) : ∀ y ∈ S, x ≤ y := by
  obtain ⟨h1, h2, h3, -⟩ := h
  intro y hy
  rcases eq_or_ne y x with rfl | hyx
  · exact le_rfl
  have hc : 0 < ((S.erase x).erase y).card := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hyx, hy⟩), card_erase_of_mem hx]; omega
  obtain ⟨z, hz⟩ := card_pos.1 hc
  obtain ⟨hzy, hz⟩ := mem_erase.1 hz
  obtain ⟨hzx, hz⟩ := mem_erase.1 hz
  have mem : ∀ a ∈ S, a ≠ x → a ∈ l.filter (· ∈ S) := fun a ha hax => by
    have := (Finset.ext_iff.1 h2 a).2 (mem_union_left _ ha)
    rw [List.mem_toFinset, List.mem_cons] at this
    exact List.mem_filter.2 ⟨this.resolve_left hax, by simpa using ha⟩
  rw [List.filter_cons_of_pos (by simpa using hx)] at h3
  rcases pair_sublist hzy.symm (mem y hy hyx) (mem z hz hzx) with hs | hs
  · exact (h3 _ _ _ (hs.cons_cons x)).1.le
  · exact (h3 _ _ _ (hs.cons_cons x)).2.le

/-- Removal of the smallest letter of `T`. -/
theorem WA_subset {S T : Finset ℕ} (hST : ∀ s ∈ S, ∀ t ∈ T, s < t) {t : ℕ} (ht : t ∈ T)
    (hmin : ∀ y ∈ T, t ≤ y) :
    WA S T ⊆ (t :: ·) '' WS S (T.erase t) ∪ WA (insert t S) (T.erase t) := by
  rintro _ ⟨h1, h2, h3, x, hx, l, rfl⟩
  rcases eq_or_ne x t with rfl | hxt
  · refine Or.inl ⟨l, ?_, rfl⟩
    obtain ⟨hxl, h1⟩ := List.nodup_cons.1 h1
    have hxS : x ∉ S := fun hs => lt_irrefl _ (hST x hs x hx)
    refine ⟨h1, ?_, ?_, h3.tail⟩
    · ext y
      have := Finset.ext_iff.1 h2 y
      simp only [List.toFinset_cons, mem_insert, List.mem_toFinset, mem_union, mem_erase] at this ⊢
      by_cases hy : y = x
      · subst hy; simp [hxl, hxS]
      · simpa [hy] using this
    · intro b c d hs
      have hlt : ∀ y ∈ [b, c, d], y < x := fun y hy => by
        have := (List.mem_filter.1 (hs.subset hy)).2
        exact hST y (by simpa using this) x hx
      exact h3 x b c d ((hs.trans List.filter_sublist).cons_cons x)
        (hlt b (by simp)) (hlt c (by simp)) (hlt d (by simp))
  · refine Or.inr ⟨h1, ?_, h3, x, mem_erase.2 ⟨hxt, hx⟩, l, rfl⟩
    rw [h2, insert_union, ← union_insert, insert_erase ht]

theorem encard_cons_image (x : ℕ) (A : Set (List ℕ)) : ((x :: ·) '' A).encard ≤ A.encard :=
  Set.encard_image_le _ _

theorem bound (m : ℕ) : ∀ S T : Finset ℕ, S.card + T.card = m → (∀ s ∈ S, ∀ t ∈ T, s < t) →
    (WS S T).encard ≤ (ca S.card T.card : ℕ∞) ∧ (WA S T).encard ≤ (cA S.card T.card : ℕ∞) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have hA : ∀ k, ∀ S T : Finset ℕ, T.card = k → S.card + T.card = m → (∀ s ∈ S, ∀ t ∈ T, s < t) →
      (WA S T).encard ≤ (cA S.card T.card : ℕ∞) := by
    intro k
    induction k with
    | zero =>
      intro S T hk _ _
      have : WA S T = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro l ⟨-, -, -, x, hx, -⟩
        rw [card_eq_zero.1 hk] at hx
        exact notMem_empty x hx
      rw [this, Set.encard_empty]; exact bot_le
    | succ k ihk =>
      intro S T hk hm hST
      have hne : T.Nonempty := card_pos.1 (by omega)
      have ht := T.min'_mem hne
      set t := T.min' hne
      have hmin : ∀ y ∈ T, t ≤ y := fun y hy => T.min'_le y hy
      have htS : t ∉ S := fun hs => lt_irrefl _ (hST t hs t ht)
      have hc : (T.erase t).card = k := by rw [card_erase_of_mem ht]; omega
      have hci : (insert t S).card = S.card + 1 := card_insert_of_notMem htS
      have b1 := (ih (S.card + (T.erase t).card) (by omega) S (T.erase t) rfl
        fun s hs y hy => hST s hs y (mem_of_mem_erase hy)).1
      have b2 := ihk (insert t S) (T.erase t) hc (by omega) fun s hs y hy => by
        obtain ⟨hyt, hy⟩ := mem_erase.1 hy
        rcases mem_insert.1 hs with rfl | hs
        · exact lt_of_le_of_ne (hmin y hy) hyt.symm
        · exact hST s hs y hy
      rw [hc] at b1 b2
      rw [hci] at b2
      calc (WA S T).encard ≤ _ := Set.encard_le_encard (WA_subset hST ht hmin)
        _ ≤ _ := Set.encard_union_le _ _
        _ ≤ (ca S.card k : ℕ∞) + (cA (S.card + 1) k : ℕ∞) := add_le_add ((encard_cons_image _ _).trans b1) b2
        _ = _ := by rw [hk, ← recA]; push_cast; rfl
  intro S T hm hST
  refine ⟨?_, hA _ S T rfl hm hST⟩
  have bA := hA _ S T rfl hm hST
  -- the first letter
  have first : ∀ l ∈ WS S T, l = [] ∨ l ∈ WA S T ∨ ∃ x ∈ S, ∃ l', l = x :: l' := by
    rintro l ⟨h1, h2, h3, h4⟩
    match l with
    | [] => exact Or.inl rfl
    | x :: l' =>
      have hx : x ∈ S ∪ T := by rw [← h2]; simp
      rcases mem_union.1 hx with hx | hx
      · exact Or.inr (Or.inr ⟨x, hx, l', rfl⟩)
      · exact Or.inr (Or.inl ⟨h1, h2, h4, x, hx, l', rfl⟩)
  have nil : ∀ x ∈ S ∪ T, [] ∉ WS S T := by
    rintro x hx ⟨-, h2, -⟩
    rw [← h2] at hx; simp at hx
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rcases T.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · have : WS ∅ ∅ ⊆ {[]} := by
        intro l hl
        rcases first l hl with h | ⟨-, -, -, x, hx, -⟩ | ⟨x, hx, -⟩
        · exact h
        · exact absurd hx (notMem_empty x)
        · exact absurd hx (notMem_empty x)
      refine (Set.encard_le_encard this).trans ?_
      rw [Set.encard_singleton]; exact le_rfl
    · have h1 : WS ∅ T ⊆ WA ∅ T := by
        intro l hl
        rcases first l hl with h | h | ⟨x, hx, -⟩
        · exact absurd (h ▸ hl) (nil t (mem_union_right _ ht))
        · exact h
        · exact absurd hx (notMem_empty x)
      refine (Set.encard_le_encard h1).trans (bA.trans (le_of_eq ?_))
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.2 ⟨t, ht⟩).ne'
      rw [hk]; rfl
  obtain ⟨s, hs⟩ : ∃ s, S.card = s + 1 := Nat.exists_eq_succ_of_ne_zero (card_pos.2 hne).ne'
  have hrec : ∀ x ∈ S, (WS (S.erase x) T).encard ≤ (ca s T.card : ℕ∞) := fun x hx => by
    have hc : (S.erase x).card = s := by rw [card_erase_of_mem hx]; omega
    have := (ih _ (by omega) (S.erase x) T rfl fun y hy t ht => hST y (mem_of_mem_erase hy) t ht).1
    rwa [hc] at this
  rcases eq_or_ne s 1 with hs1 | hs1
  · -- two letters
    obtain ⟨a, b, -, hab⟩ := card_eq_two.1 (show S.card = 2 by omega)
    have ha : a ∈ S := by rw [hab]; simp
    have hb : b ∈ S := by rw [hab]; simp
    have h1 : WS S T ⊆ ((a :: ·) '' WS (S.erase a) T ∪ (b :: ·) '' WS (S.erase b) T) ∪ WA S T := by
      intro l hl
      rcases first l hl with h | h | ⟨x, hx, l', rfl⟩
      · exact absurd (h ▸ hl) (nil a (mem_union_left _ ha))
      · exact Or.inr h
      · have hl' := cons_S hST hl hx
        have hx' := hx
        rw [hab, mem_insert, mem_singleton] at hx'
        rcases hx' with rfl | rfl
        · exact Or.inl (Or.inl ⟨l', hl', rfl⟩)
        · exact Or.inl (Or.inr ⟨l', hl', rfl⟩)
    calc (WS S T).encard ≤ _ := Set.encard_le_encard h1
      _ ≤ _ := Set.encard_union_le _ _
      _ ≤ ((ca s T.card : ℕ∞) + (ca s T.card : ℕ∞)) + (cA S.card T.card : ℕ∞) :=
        add_le_add ((Set.encard_union_le _ _).trans (add_le_add ((encard_cons_image _ _).trans (hrec a ha))
          ((encard_cons_image _ _).trans (hrec b hb)))) bA
      _ = _ := by rw [hs, ← recS, ite_eq_left hs1]; push_cast; ring
  · -- the first letter is the smallest one
    have ha := S.min'_mem hne
    set a := S.min' hne
    have h1 : WS S T ⊆ (a :: ·) '' WS (S.erase a) T ∪ WA S T := by
      intro l hl
      rcases first l hl with h | h | ⟨x, hx, l', rfl⟩
      · exact absurd (h ▸ hl) (nil a (mem_union_left _ ha))
      · exact Or.inr h
      · have hxa : x = a := by
          rcases Nat.eq_zero_or_pos s with h0 | h0
          · obtain ⟨c, hc⟩ := card_eq_one.1 (show S.card = 1 by omega)
            have h2 := ha
            rw [hc, mem_singleton] at hx h2
            rw [hx, h2]
          · exact le_antisymm (first_min hl hx (by omega) a ha) (S.min'_le x hx)
        subst hxa
        exact Or.inl ⟨l', cons_S hST hl hx, rfl⟩
    calc (WS S T).encard ≤ _ := Set.encard_le_encard h1
      _ ≤ _ := Set.encard_union_le _ _
      _ ≤ (ca s T.card : ℕ∞) + (cA S.card T.card : ℕ∞) :=
        add_le_add ((encard_cons_image _ _).trans (hrec a ha)) bA
      _ = _ := by rw [hs, ← recS, ite_eq_right hs1, one_mul]; push_cast; rfl

/-- There are at most `(2 (n - 1)).choose (n - 1)` words with the letters `T`, `|T| = n`, that avoid the
patterns. -/
theorem encard_avoid (T : Finset ℕ) : {l : List ℕ | l.Nodup ∧ l.toFinset = T ∧ Av l}.encard ≤
    ((2 * (T.card - 1)).choose (T.card - 1) : ℕ∞) := by
  refine le_trans (Set.encard_le_encard ?_) (bound _ ∅ T rfl fun s hs => absurd hs (notMem_empty s)).1
  rintro l ⟨h1, h2, h3⟩
  refine ⟨h1, by rw [h2, empty_union], ?_, h3⟩
  intro b c d hs
  simp at hs

end Octopus.Short.Count
