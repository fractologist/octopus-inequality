/-
Copyright (c) 2026 Joe P. Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe P. Chen
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Exact computation with maps of five points

A map `Fin 5 → Fin 5` is stored as a natural number with five digits in base 8, and an element of
the monoid algebra `ℤ[Fin 5 → Fin 5]` as a list of pairs (coefficient, map). `norm` sorts such a
list and collects equal maps. The kernel can evaluate these operations quickly, and `ev_eq_of_norm`
turns an equality of normal forms into an equality in the monoid algebra.
-/

namespace Octopus

/-- Maps of five points, a monoid under composition. -/
abbrev Map5 := Function.End (Fin 5)

/-- The digit `i` in base 8, reduced modulo 5. -/
def digit (n : ℕ) (i : Fin 5) : Fin 5 := ⟨n / 8 ^ i.val % 8 % 5, Nat.mod_lt _ (by decide)⟩

/-- The map with the given digits. -/
def dec (n : ℕ) : Map5 := digit n

/-- The code of a map. -/
def enc (f : Fin 5 → Fin 5) : ℕ :=
  (f 0).val + 8 * (f 1).val + 64 * (f 2).val + 512 * (f 3).val + 4096 * (f 4).val

theorem dec_enc (f : Fin 5 → Fin 5) : dec (enc f) = f := by
  funext i
  have h0 := (f 0).isLt
  have h1 := (f 1).isLt
  have h2 := (f 2).isLt
  have h3 := (f 3).isLt
  have h4 := (f 4).isLt
  apply Fin.ext
  fin_cases i <;> simp [dec, digit, enc] <;> omega

/-- The code of a composition. -/
def mulc (a b : ℕ) : ℕ := enc fun i => digit a (digit b i)

theorem dec_mulc (a b : ℕ) : dec (mulc a b) = dec a * dec b := dec_enc _

/-- Formal integer combinations of codes. -/
abbrev Comb := List (ℤ × ℕ)

/-- The element of the monoid algebra that a list describes. -/
noncomputable def ev (l : Comb) : MonoidAlgebra ℤ Map5 :=
  (l.map fun p => MonoidAlgebra.single (dec p.2) p.1).sum

@[simp] theorem ev_nil : ev [] = 0 := rfl

@[simp] theorem ev_cons (p : ℤ × ℕ) (l : Comb) :
    ev (p :: l) = MonoidAlgebra.single (dec p.2) p.1 + ev l := by simp [ev]

theorem ev_append (a b : Comb) : ev (a ++ b) = ev a + ev b := by simp [ev]

/-- Multiplication by an integer. -/
def scale (c : ℤ) (l : Comb) : Comb := l.map fun p => (c * p.1, p.2)

theorem ev_scale (c : ℤ) (l : Comb) : ev (scale c l) = c • ev l := by
  induction l with
  | nil => simp [scale]
  | cons p l ih =>
    have : scale c (p :: l) = (c * p.1, p.2) :: scale c l := rfl
    rw [this, ev_cons, ev_cons, ih, smul_add]
    simp

/-- Left multiplication by one term. -/
def mulTerm (p : ℤ × ℕ) (l : Comb) : Comb := l.map fun q => (p.1 * q.1, mulc p.2 q.2)

theorem ev_mulTerm (p : ℤ × ℕ) (l : Comb) :
    ev (mulTerm p l) = MonoidAlgebra.single (dec p.2) p.1 * ev l := by
  induction l with
  | nil => simp [mulTerm]
  | cons q l ih =>
    have : mulTerm p (q :: l) = (p.1 * q.1, mulc p.2 q.2) :: mulTerm p l := rfl
    rw [this, ev_cons, ev_cons, ih, mul_add, MonoidAlgebra.single_mul_single, dec_mulc]

/-- The product of two lists. -/
def mulL : Comb → Comb → Comb
  | [], _ => []
  | p :: a, b => mulTerm p b ++ mulL a b

theorem ev_mulL (a b : Comb) : ev (mulL a b) = ev a * ev b := by
  induction a with
  | nil => simp [mulL]
  | cons p a ih => rw [mulL, ev_append, ev_mulTerm, ih, ev_cons, add_mul]

/-- Insert a term into a sorted list; equal codes are collected. -/
def ins (p : ℤ × ℕ) : Comb → Comb
  | [] => [p]
  | q :: l => if p.2 = q.2 then (p.1 + q.1, q.2) :: l
      else if p.2 < q.2 then p :: q :: l else q :: ins p l

theorem ev_ins (p : ℤ × ℕ) (l : Comb) :
    ev (ins p l) = MonoidAlgebra.single (dec p.2) p.1 + ev l := by
  induction l with
  | nil => simp [ins]
  | cons q l ih =>
    unfold ins
    split_ifs with h h'
    · rw [ev_cons, ev_cons, h, ← add_assoc, MonoidAlgebra.single_add]
    · rw [ev_cons]
    · rw [ev_cons, ih, ev_cons, add_left_comm]

/-- Sort a list and collect equal codes. -/
def collect : Comb → Comb
  | [] => []
  | p :: l => ins p (collect l)

theorem ev_collect (l : Comb) : ev (collect l) = ev l := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [collect, ev_ins, ih, ev_cons]

/-- Remove the terms with coefficient zero. -/
def clean : Comb → Comb
  | [] => []
  | p :: l => if p.1 = 0 then clean l else p :: clean l

theorem ev_clean (l : Comb) : ev (clean l) = ev l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    unfold clean
    split_ifs with h
    · rw [ih, ev_cons, h]; simp
    · rw [ev_cons, ih, ev_cons]

/-- The normal form of a list. -/
def norm (l : Comb) : Comb := clean (collect l)

theorem ev_norm (l : Comb) : ev (norm l) = ev l := by rw [norm, ev_clean, ev_collect]

/-! ### The certificate -/

/-- The code of a transposition. -/
def swc (i j : Fin 5) : ℕ := enc fun a => if a = i then j else if a = j then i else a

/-- `1 - (i j)` -/
def aL (i j : Fin 5) : Comb := [(1, enc id), (-1, swc i j)]

/-- `(1 - (i 4)) + (1 - (j 4)) - (1 - (i j))` -/
def dL (i j : Fin 5) : Comb := norm (aL i 4 ++ (aL j 4 ++ scale (-1) (aL i j)))

/-- `2` on the diagonal and `1` off it. -/
def cc {W : Type*} [DecidableEq W] (i j : W) : ℤ := if i = j then 2 else 1

/-- `2 c_{ij} d_{kl} - d_{ij} d_{kl}` -/
def tL (i j k l : Fin 5) : Comb :=
  scale (2 * cc i j) (dL k l) ++ scale (-1) (mulL (dL i j) (dL k l))

/-- The sum of `tL` over the six ordered pairings. -/
def qL (i j k l : Fin 5) : Comb :=
  norm (tL i j k l ++ (tL k l i j ++ (tL i k j l ++ (tL j l i k ++ (tL i l j k ++ tL j k i l)))))

/-- The finite identity `Q² = 24 Q`, for tuples in the order of first occurrence. -/
theorem certificate : ∀ b : Fin 2, ∀ c : Fin 3, ∀ d : Fin 4,
    norm (mulL (qL 0 (b.castLE (by decide)) (c.castLE (by decide)) (d.castLE (by decide)))
      (qL 0 (b.castLE (by decide)) (c.castLE (by decide)) (d.castLE (by decide)))) =
    scale 24 (qL 0 (b.castLE (by decide)) (c.castLE (by decide)) (d.castLE (by decide))) := by
  decide +kernel

theorem ev_qL_sq (b : Fin 2) (c : Fin 3) (d : Fin 4) :
    ev (qL 0 (b.castLE (by decide)) (c.castLE (by decide)) (d.castLE (by decide))) *
      ev (qL 0 (b.castLE (by decide)) (c.castLE (by decide)) (d.castLE (by decide))) =
    (24 : ℤ) • ev (qL 0 (b.castLE (by decide)) (c.castLE (by decide)) (d.castLE (by decide))) := by
  rw [← ev_mulL, ← ev_norm, certificate, ev_scale]

end Octopus
