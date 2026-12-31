import BDR.Lower.StripCounts

/-! # Assignments with the correct number of occurrences on a line -/
namespace BDR.Lower
open Multiset

/-- Change z in the sum of coordinates on the first of two faces.
The counts on both faces are fixed, but selections within them may change. -/
structure Recount (p q : Stock) (x y : Bag) (z : ℤ) : Prop where
  share : Share p q x y
  count : num x = num (full p)
  sum : x.sum - (full p).sum = z

namespace Recount
variable {p q : Stock} {x y : Bag} {z : ℤ}

theorem refl (p q : Stock) : Recount p q (full p) (full q) 0 :=
  ⟨Share.refl _ _,rfl,sub_self _⟩

theorem other (h : Recount p q x y z) : Recount q p y x (-z) := by
  have a := congrArg num h.share.total
  rw [num_add,num_add,h.count] at a
  have b := congrArg Multiset.sum h.share.total
  rw [sum_add,sum_add] at b
  have := h.sum
  exact ⟨h.share.symm,by omega,by omega⟩

theorem reflected (h : Recount p q x y z) (w : ℤ) :
    Recount (reflect w p) (reflect w q) (rev w x) (rev w y) (-z) :=
  ⟨h.share.reflected w,by simp [h.count],by
    rw [full_reflect,mass_rev,mass_rev,h.count,← h.sum]; ring⟩

theorem unshift {w : ℤ} (h : Recount (shiftStock w p) (shiftStock w q) x y z) :
    ∃ a b, Recount p q a b z ∧ x = shift w a ∧ y = shift w b := by
  obtain ⟨a,b,s,e,f⟩ := h.share.unshift
  have hn := h.count
  rw [e,full_shift,num_shift,num_shift] at hn
  refine ⟨a,b,⟨s,hn,?_⟩,e,f⟩
  have l := h.sum
  rw [e,full_shift,mass_shift,mass_shift,hn] at l
  omega

end Recount

/-- Extra rows at zero may be arbitrarily numerous. -/
structure Light (U : ℤ) (p : Stock) : Prop where
  pos : ∀ z ∈ full p, 0 ≤ z
  sum : (full p).sum ≤ U^2

structure Bounded (U : ℤ) (p : Stock) : Prop where
  range : Inside (full p) U
  size : num (full p) ≤ U

variable {p q : Stock} {U z : ℤ} {x y : Bag}

theorem Bounded.light (h : Bounded U p) : Light U p :=
  ⟨fun _ ha => (h.range _ ha).1, h.range.upper.trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_right h.size ((num_nn _).trans h.size))⟩

theorem Light.sums (a : Light U p) (b : Light U q) (h : Share p q x y) :
    |x.sum - (full p).sum| ≤ 2*U^2 := by
  have n (r : Bag) (hr : r ≤ full p + full q) : 0 ≤ r.sum := by
    have t (i) (hi : i ∈ r) : 0 ≤ i :=
      (mem_add.mp (subset_of_le hr hi)).elim (a.pos _) (b.pos _)
    simpa using le_mass t
  have e := congrArg Multiset.sum h.total
  rw [sum_add,sum_add] at e
  rw [abs_le]
  have := n x h.left
  have := n y h.right
  have := a.sum
  have := b.sum
  have := n (full p) (le_add_right _ _)
  have := sq_nonneg U
  omega

theorem Bounded.counts (a : Bounded U p) (b : Bounded U q) (h : Share p q x y) :
    |num x - num (full p)| ≤ U := by
  have e := num_le h.left
  rw [num_add] at e
  rw [abs_le]
  have := a.size
  have := b.size
  have := num_nn x
  omega

theorem Bounded.grow {V : ℤ} (h : Bounded U p) (l : U ≤ V) : Bounded V p :=
  ⟨fun _ hx => ⟨(h.range _ hx).1,(h.range _ hx).2.trans l⟩,h.size.trans l⟩

theorem Bounded.flip (h : Bounded U p) : Bounded U (reflect U p) := by
  exact ⟨by rw [full_reflect]; exact h.range.reflected,by simpa using h.size⟩

theorem Light.extra (h : Light U p) (m : ℤ) : Light U (loose m 0 + p) := by
  constructor
  · rw [full_add,full_loose]
    intro a ha
    rcases mem_add.mp ha with e|e
    · rw [eq_of_mem_replicate e]
    · exact h.pos _ e
  · rw [full_add,full_loose,sum_add]
    simpa [copies] using h.sum

end BDR.Lower
