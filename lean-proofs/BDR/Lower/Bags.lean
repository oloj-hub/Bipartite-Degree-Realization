import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.UnionInter

/-!
# Margins, with multiplicity

For the construction all arithmetic, including cardinalities, is in the
integers. A submultiset selects occurrences, also when many degrees agree.
-/
namespace BDR.Lower
open Multiset
variable {α β : Type}

/-- Number of occurrences. -/
def num (s : Multiset α) : ℤ := s.card

@[simp] theorem num_zero : num (0 : Multiset α) = 0 := by simp [num]
@[simp] theorem num_one (x : α) : num ({x} : Multiset α) = 1 := by simp [num]
@[simp] theorem num_add (s t : Multiset α) : num (s+t) = num s + num t := by simp [num]
@[simp] theorem num_map (s : Multiset α) (f : α → β) : num (s.map f) = num s := by simp [num]
theorem num_nn (s : Multiset α) : 0 ≤ num s := by unfold num; omega

theorem num_le {s t : Multiset α} (h : s ≤ t) : num s ≤ num t := by
  unfold num
  exact_mod_cast card_le_card h

theorem of_num_zero {s : Multiset α} (h : num s = 0) : s = 0 := by simpa [num] using h

theorem of_num_eq {s t : Multiset α} (h : s ≤ t) (e : num s = num t) : s = t := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [num_add] at e
  rw [of_num_zero (s := u) (by omega), add_zero]

theorem parts {s t w : Multiset α} (h : w ≤ s+t) :
    ∃ u v, u ≤ s ∧ v ≤ t ∧ w = u+v := by
  classical
  refine ⟨w - t, w - (w - t), Multiset.sub_le_iff_le_add.mpr h, ?_, ?_⟩
  · rw [le_iff_count]
    intro a
    simp only [count_sub]
    omega
  · rw [add_comm, Multiset.sub_add_cancel (Multiset.sub_le_self _ _)]

theorem fromMap {s : Multiset α} {u : Multiset β} {f : α → β} (h : u ≤ s.map f) :
    ∃ t ≤ s, u = t.map f := by
  classical
  induction u using Multiset.induction_on generalizing s with
  | empty => exact ⟨0, zero_le _, by simp⟩
  | @cons b l ih =>
    obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp h
    rw [cons_add] at hr
    obtain ⟨a, ha, rfl, he⟩ := (map_eq_cons _ _ _ _).mpr hr
    obtain ⟨t, ht, rfl⟩ := ih (s := s.erase a) (by rw [he]; exact le_add_right _ _)
    exact ⟨a ::ₘ t, (cons_le_cons a ht).trans (le_of_eq (cons_erase ha)), by simp⟩

theorem divideMap {s : Multiset α} {u v : Multiset β} {f : α → β} (h : u+v = s.map f) :
    ∃ t r, t+r = s ∧ u = t.map f ∧ v = r.map f := by
  obtain ⟨t, ht, rfl⟩ := fromMap ((le_add_right u v).trans_eq h)
  obtain ⟨r, rfl⟩ := Multiset.le_iff_exists_add.mp ht
  exact ⟨t, r, rfl, rfl, add_left_cancel (h.trans (map_add _ _ _))⟩

theorem divide {s t u v : Multiset α} (h : u+v = s+t) :
    ∃ a b c d, a+c = s ∧ b+d = t ∧ u = a+b ∧ v = c+d := by
  obtain ⟨a, b, ha, hb, rfl⟩ := parts ((le_add_right u v).trans_eq h)
  obtain ⟨c, rfl⟩ := Multiset.le_iff_exists_add.mp ha
  obtain ⟨d, rfl⟩ := Multiset.le_iff_exists_add.mp hb
  exact ⟨a, b, c, d, rfl, rfl, rfl, add_left_cancel (h.trans (add_add_add_comm _ _ _ _))⟩

/-- An integer multiplicity is used only after checking its sign. -/
def copies (m : ℤ) (a : α) : Multiset α := replicate m.toNat a

@[simp] theorem num_copies {m : ℤ} (hm : 0 ≤ m) (a : α) :
    num (copies m a) = m := by simp [num, copies, hm]

@[simp] theorem map_copies (m : ℤ) (x : α) (f : α → β) :
    (copies m x).map f = copies m (f x) := map_replicate _ _ _

theorem copies_add {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) (x : α) :
    copies (m+n) x = copies m x + copies n x := by
  simp only [copies, Int.toNat_add hm hn, replicate_add]

theorem fromCopies {m : ℤ} {x : α} {s : Multiset α} (hm : 0 ≤ m) (h : s ≤ copies m x) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ m ∧ s = copies i x := by
  obtain ⟨i, hi, rfl⟩ := le_replicate_iff.mp h
  exact ⟨i, by omega, by omega, by simp [copies]⟩

theorem divideCopies {m : ℤ} {x : α} {s t : Multiset α} (hm : 0 ≤ m)
    (h : s+t = copies m x) :
    ∃ i j : ℤ, 0 ≤ i ∧ 0 ≤ j ∧ i+j = m ∧ s = copies i x ∧ t = copies j x := by
  obtain ⟨i, hi, _, rfl⟩ := fromCopies hm ((le_add_right s t).trans_eq h)
  obtain ⟨j, hj, _, rfl⟩ := fromCopies hm ((le_add_left t _).trans_eq h)
  exact ⟨i, j, hi, hj, by simpa [hi, hj, hm] using congrArg num h, rfl, rfl⟩

abbrev Bag := Multiset ℤ

theorem mass_le {s : Bag} {z : ℤ} (h : ∀ x ∈ s, x ≤ z) : s.sum ≤ num s * z := by
  simpa [num] using sum_le_card_nsmul s z h

theorem le_mass {s : Bag} {z : ℤ} (h : ∀ x ∈ s, z ≤ x) : num s * z ≤ s.sum := by
  simpa [num] using card_nsmul_le_sum h

@[simp] theorem mass_copies {m : ℤ} (hm : 0 ≤ m) (x : ℤ) :
    (copies m x).sum = m * x := by simp [copies, sum_replicate, hm]

@[simp] theorem mass_const (s : Multiset α) (x : ℤ) :
    (s.map (fun _ => x)).sum = num s * x := by simp [map_const', sum_replicate, num]

def shift (a : ℤ) (s : Bag) := s.map (fun x => a + x)

def rev (a : ℤ) (s : Bag) := s.map (fun x => a - x)

@[simp] theorem num_shift (a : ℤ) (s : Bag) : num (shift a s) = num s := num_map _ _
@[simp] theorem num_rev (a : ℤ) (s : Bag) : num (rev a s) = num s := num_map _ _
@[simp] theorem mass_shift (a : ℤ) (s : Bag) :
    (shift a s).sum = num s * a + s.sum := by
  unfold shift
  rw [sum_map_add, mass_const, map_id']
@[simp] theorem mass_rev (a : ℤ) (s : Bag) :
    (rev a s).sum = num s * a - s.sum := by
  unfold rev
  rw [sum_map_sub, mass_const, map_id']

@[simp] theorem shift_add (a : ℤ) (s t : Bag) : shift a (s+t) = shift a s + shift a t :=
  map_add _ _ _
@[simp] theorem rev_add (a : ℤ) (s t : Bag) : rev a (s+t) = rev a s + rev a t :=
  map_add _ _ _
@[simp] theorem rev_rev (a : ℤ) (s : Bag) : rev a (rev a s) = s := by
  simp [rev, map_map]
@[simp] theorem shift_zero (s : Bag) : shift 0 s = s := by simp [shift]
theorem shift_rev (a b : ℤ) (s : Bag) : shift a (rev b s) = rev (a+b) s := by
  simp [shift, rev, map_map, add_sub_assoc]

theorem rev_shift (a b : ℤ) (s : Bag) : rev a (shift b s) = rev (a-b) s := by
  simp [shift, rev, map_map, sub_add_eq_sub_sub]

theorem rev_rev_eq (a b : ℤ) (s : Bag) : rev a (rev b s) = shift (a-b) s := by
  simp [shift, rev, map_map, sub_sub_eq_add_sub, sub_add_eq_add_sub]

end BDR.Lower
