import BDR.Lower.WriteTree

/-!
# Coordinates on a shared line

All copies in a stock are on the same axis. Reflecting the coordinates
lets us use one argument at both ends of an interval.
-/
namespace BDR.Lower
open Multiset BDR.Machine

def loose (n x : ℤ) : Stock := (0,copies n x)
def fixedOne (x : ℤ) : Stock := ({x},0)
def reflect (b : ℤ) (s : Stock) : Stock := (rev b s.1,rev b s.2)

@[simp] theorem full_reflect (b : ℤ) (s : Stock) : full (reflect b s) = rev b (full s) :=
  (rev_add _ _ _).symm
@[simp] theorem full_loose (n x : ℤ) : full (loose n x) = copies n x := zero_add _
@[simp] theorem full_fixedOne (x : ℤ) : full (fixedOne x) = {x} := add_zero _
@[simp] theorem full_pair (x y : Bag) : full (x,y) = x+y := rfl
@[simp] theorem reflect_reflect (a : ℤ) (s : Stock) : reflect a (reflect a s) = s := by
  simp [reflect]
@[simp] theorem shift_copies (a n x : ℤ) : shift a (copies n x) = copies n (a+x) :=
  map_copies _ _ _
@[simp] theorem rev_copies (a n x : ℤ) : rev a (copies n x) = copies n (a-x) :=
  map_copies _ _ _
@[simp] theorem rev_one (a x : ℤ) : rev a {x} = {a-x} := by simp [rev]
@[simp] theorem rev_nil (a : ℤ) : rev a 0 = 0 := by simp [rev]

theorem Inside.reflected {x : Bag} {a : ℤ} (h : Inside x a) : Inside (rev a x) a := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
  have := h _ hv
  omega

theorem Middle.reflected {x : Bag} {a : ℤ} (h : Middle x a) : Middle (rev a x) a := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
  have := h _ hv
  unfold Mid at *
  omega

theorem UnitBag.reflected {g a : ℤ} {x : Bag} (h : UnitBag g x) (e : g ∣ a) :
    UnitBag g (rev a x) := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
  exact dvd_sub e (h _ hv)

theorem Share.reflected {x y : Bag} {p q : Stock} (h : Share p q x y) (w : ℤ) :
    Share (reflect w p) (reflect w q) (rev w x) (rev w y) := by
  obtain ⟨a,b,e,rfl,rfl⟩ := h
  exact ⟨rev w a,rev w b,by rw [← rev_add,e,rev_add]; rfl,rev_add _ _ _,rev_add _ _ _⟩

theorem Share.free {n m w : ℤ} {x y : Bag} (h : Share (loose n w) (loose m w) x y)
    (a : 0 ≤ n) (b : 0 ≤ m) :
    ∃ i j : ℤ, 0 ≤ i ∧ 0 ≤ j ∧ i+j = n+m ∧ x = copies i w ∧ y = copies j w := by
  have u := h.total
  rw [full_loose,full_loose,← copies_add a b] at u
  exact divideCopies (add_nonneg a b) u

theorem Share.fixed {x y : Bag} {a b : ℤ}
    (h : Share (fixedOne a) (fixedOne b) x y) : x = {a} ∧ y = {b} := by
  obtain ⟨l,r,e,rfl,rfl⟩ := h
  simp only [fixedOne,add_zero] at e
  have u := le_antisymm ((le_add_right l r).trans_eq e) (zero_le _)
  have v := le_antisymm ((le_add_left r l).trans_eq e) (zero_le _)
  simp [fixedOne,u,v]

theorem GenStock.reflect {E : Env} {p : E → Stock} {b : E → ℤ} (h : GenStock E p)
    (a : ZVal E b) : GenStock E (fun i => BDR.Lower.reflect (b i) (p i)) :=
  ⟨h.pins.reverse a,h.free.reverse a⟩

theorem GenStock.loose {E : Env} {m b : E → ℤ} (h : ZVal E m)
    (a : ZVal E b) : GenStock E (fun i => BDR.Lower.loose (m i) (b i)) :=
  ⟨Gen.zero _,Gen.rep h a⟩

theorem GenStock.fixed {E : Env} {b : E → ℤ} (a : ZVal E b) :
    GenStock E (fun i => fixedOne (b i)) := ⟨Gen.single a,Gen.zero _⟩

end BDR.Lower
