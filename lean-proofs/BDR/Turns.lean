import BDR.Flanks
import BDR.OrderContacts

/-!
# Ordering the contacts of one staircase

Put the larger grade on X, in decreasing order, and the smaller on Y,
in increasing order. The tag records which grade was the first coordinate.
We retain the endpoint (n,0) even when the separating grade is zero.
-/

namespace BDR
open Layout

variable {n : ℕ} {T : ℕ → ℕ → ℤ}

/-- Every contact straddles the same grade. -/
theorem GreedyContact.separator (n : ℕ) (T : ℕ → ℕ → ℤ) :
    ∃ t : Grade n, ∀ a b : Grade n, GreedyContact n T a.val b.val →
      min a b ≤ t ∧ t ≤ max a b := by
  classical
  let U := Finset.univ.filter fun p : Grade n × Grade n =>
    GreedyContact n T p.1.val p.2.val
  have hu : U.Nonempty :=
    ⟨(Fin.last n, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩⟩
  obtain ⟨⟨x,y⟩,hxy,hmax⟩ := U.exists_max_image (fun p => min p.1 p.2) hu
  have hc : GreedyContact n T x.val y.val := (Finset.mem_filter.mp hxy).2
  refine ⟨min x y, fun a b hab => ⟨hmax (a,b)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩), ?_⟩⟩
  rcases hc.comparable hab with h | h
  · exact le_trans (min_le_left _ _) (le_trans (Fin.le_def.mpr h.1) (le_max_left _ _))
  · exact le_trans (min_le_right _ _) (le_trans (Fin.le_def.mpr h.2) (le_max_right _ _))

namespace Layout

/-- Remaining contacts once the separating grade is handled in all bags. -/
abbrev Turn (n : ℕ) (T : ℕ → ℕ → ℤ) (t : Grade n) :=
  {p : Grade n × Grade n // GreedyContact n T p.1.val p.2.val ∧
    (min p.1 p.2 < t ∨ p.1 = Fin.last n ∧ p.2 = 0)}

namespace Turn
variable {t : Grade n}

def high (e : Turn n T t) := max e.val.1 e.val.2
def low (e : Turn n T t) := min e.val.1 e.val.2
def tag (e : Turn n T t) := decide (e.val.2 ≤ e.val.1)
def X (e : Turn n T t) := n - (high e).val
def Y (e : Turn n T t) := (low e).val

theorem ends : ∃ e : Turn n T t, high e = Fin.last n ∧ low e = 0 := by
  refine ⟨⟨(Fin.last n, 0), Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩, ?_, ?_⟩
  · exact max_eq_left (Fin.zero_le _)
  · exact min_eq_right (Fin.zero_le _)

theorem orient (e : Turn n T t) :
    (if tag e then (n-X e, Y e) else (Y e, n-X e)) = (e.val.1.val, e.val.2.val) := by
  have hu : n-X e = (high e).val := Nat.sub_sub_self (Nat.le_of_lt_succ (high e).isLt)
  rw [hu]
  by_cases h : e.val.2 ≤ e.val.1
  · simp [tag, high, Y, low, h]
  · have le := le_of_not_ge h
    simp [tag, high, Y, low, h, max_eq_right le, min_eq_left le]

theorem contact (e : Turn n T t) :
    if tag e then GreedyContact n T (n-X e) (Y e) else GreedyContact n T (Y e) (n-X e) := by
  have h := orient e
  have hc := e.property.1
  cases he : tag e <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> obtain ⟨h₁,h₂⟩ := Prod.mk.inj h <;> rwa [h₁,h₂]

theorem ordered [Fintype (Turn n T t)] :
    ∃ x y, Ordered x y (@tag n T t) ∧ Coordinates x y X Y := by
  apply order_contacts
  · intro a b hX hY ht
    have h := (orient a).symm
    rw [ht, hX, hY, orient] at h
    exact Subtype.ext (Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2))
  · intro a b ht hX
    have ha := contact a
    have hb := contact b
    have hua : X a ≤ n := Nat.sub_le _ _
    have hub : X b ≤ n := Nat.sub_le _ _
    rw [ht] at ha
    cases he : tag b <;> simp only [he, Bool.false_eq_true, ↓reduceIte] at ha hb <;> have := ha.comparable hb <;> omega

theorem separate (hn : 2 ≤ n) (hs : ∀ e : Turn n T t, low e ≤ t ∧ t ≤ high e)
    (a b : Turn n T t) : X a + Y b < n := by
  have ha := hs a
  have hb := hs b
  have h : low b < high a := by
    by_cases ht : t = 0
    · have he : a.val.1 = Fin.last n ∧ a.val.2 = 0 := a.property.2.resolve_left
        (not_lt_of_ge (le_trans ht.le (Fin.zero_le _)))
      have hh : high a = Fin.last n := by simp [high, he.1, he.2]
      rw [hh]
      exact lt_of_le_of_lt (hb.1.trans ht.le) (Fin.lt_def.mpr (by simp; omega))
    · rcases b.property.2 with h | h
      · exact lt_of_lt_of_le h ha.2
      · have he : low b = 0 := by simp [low, h.2]
        rw [he]
        exact lt_of_lt_of_le (lt_of_le_of_ne (Fin.zero_le t) (Ne.symm ht)) ha.2
  have hh := Fin.lt_def.mp h
  have hn₁ := (high a).isLt
  unfold X Y
  omega

end Turn
end Layout
end BDR
