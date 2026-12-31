import BDR.Lower.Bags

/-!
# The rectangular cut inequalities

For selected rows I and selected columns J, all the demand in I
must be met either outside J, at most |I| times the width there,
or inside J, at most the total supplied by J.
-/

namespace BDR.Lower
open Multiset

structure Gale (r c : Bag) : Prop where
  balance : r.sum = c.sum
  cut : ∀ {i j : Bag}, i ≤ r → j ≤ c →
    i.sum ≤ num i * (num c - num j) + j.sum

theorem mapRev (a : ℤ) (s : Bag) :
    (s.map (fun x => a-x)).sum = num s * a - s.sum := mass_rev a s
theorem mapShift (a : ℤ) (s : Bag) :
    (s.map (fun x => a+x)).sum = num s * a + s.sum := mass_shift a s

namespace Gale

variable {r c : Bag}

theorem symm (h : Gale r c) : Gale c r := by
  refine ⟨h.balance.symm, ?_⟩
  intro i j hi hj
  obtain ⟨a, rfl⟩ := Multiset.le_iff_exists_add.mp hi
  obtain ⟨b, rfl⟩ := Multiset.le_iff_exists_add.mp hj
  have e := h.balance
  have f := h.cut (le_add_left b j) (le_add_left a i)
  simp only [sum_add, num_add] at *
  linarith

theorem joint (h : Gale r c) {i j : Bag} (hi : i ≤ r) (hj : j ≤ c) :
    i.sum + j.sum ≤ r.sum + num i * num j := by
  obtain ⟨a, rfl⟩ := Multiset.le_iff_exists_add.mp hj
  have f := h.cut hi (le_add_left a j)
  rw [h.balance, sum_add]
  rw [num_add] at f
  linarith

theorem upper (h : Gale r c) {i : Bag} (hi : i ≤ r) :
    i.sum ≤ num i * num c := by simpa using h.cut hi (zero_le _)

theorem lower (h : Gale r c) {i : Bag} (hi : i ≤ r) : 0 ≤ i.sum := by
  simpa using h.symm.cut (zero_le _) hi

theorem bounds (h : Gale r c) {x : ℤ} (hx : x ∈ r) : 0 ≤ x ∧ x ≤ num c :=
  ⟨by simpa using h.lower (singleton_le.mpr hx), by simpa using h.upper (singleton_le.mpr hx)⟩

/-- Changing all zeroes to ones and all ones to zeroes. -/
theorem compl (h : Gale r c) : Gale (rev (num c) r) (rev (num r) c) := by
  constructor
  · simp [h.balance, mul_comm]
  intro i j hi hj
  obtain ⟨a, ha, rfl⟩ := fromMap hi
  obtain ⟨b, hb, rfl⟩ := fromMap hj
  simp only [num_map, num_rev, mapRev]
  linarith [h.symm.cut hb ha]

/-- Add an all-one block between the two sets of high vertices.
The two remaining rectangles are independent. -/
theorem cross {x y z w : Bag} (a : Gale x y) (b : Gale z w) :
    Gale (shift (num z) x + w) (shift (num x) z + y) := by
  constructor
  · simp [a.balance, b.balance]; ring
  intro i j hi hj
  obtain ⟨i₁, i₂, h₁, h₂, rfl⟩ := parts hi
  obtain ⟨j₁, j₂, g₁, g₂, rfl⟩ := parts hj
  obtain ⟨I, hI, rfl⟩ := fromMap h₁
  obtain ⟨J, hJ, rfl⟩ := fromMap g₁
  simp only [sum_add, num_add, num_map, num_shift, mapShift]
  linarith [a.cut hI g₂, b.symm.cut h₂ hJ,
    mul_le_mul_of_nonneg_right (num_le hI) (num_nn J),
    mul_le_mul_of_nonneg_left (num_le g₂) (num_nn i₂)]

theorem uncross {x y z w : Bag}
    (h : Gale (shift (num z) x + w) (shift (num x) z + y)) (e : x.sum = y.sum) :
    Gale x y := by
  refine ⟨e, ?_⟩
  intro i j hi hj
  have c := h.cut ((map_le_map (f := fun t => num z + t) hi).trans (le_add_right _ _))
    (hj.trans (le_add_left _ _))
  simp only [num_add, num_shift, num_map, mapShift] at c
  linarith

end Gale

/-- The two parts consist of some of the occurrences in D and all the rest. -/
def dividesBDR (D : Bag) : Prop := ∃ r c, r + c = D ∧ Gale r c

end BDR.Lower
