import BDR.Slot
import Mathlib.Combinatorics.Hall.Basic

/-!
# Hall's condition from the matrix cut inequalities

Fix a set of source vertices. The cells in it are their own neighbors.
Write `I` for the rows represented by its row slots and `J` for the columns
absent from its cells. Two more disjoint sets of neighbors are available:
the cells in the rectangle `I × J` and every slot of the columns outside `J`.
The cut inequality for this pair pays for all the selected row slots.
-/

namespace BDR

open Finset

/-- The cuts suffice to match every source slot and cell to a distinct target. -/
theorem hall_injection {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (r : X → ℕ) (s : Y → ℕ)
    (cuts : ∀ I : Finset X, ∀ J : Finset Y,
      ∑ i ∈ I, r i ≤ I.card * J.card + ∑ j ∈ Jᶜ, s j) :
    ∃ f : Slot r ⊕ (X × Y) → Slot s ⊕ (X × Y),
      Function.Injective f ∧ ∀ a, slotEdge r s a (f a) := by
  classical
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective (slotEdge r s)).mp
  intro A
  let I := A.toLeft.image Sigma.fst
  let J := (A.toRight.image Prod.snd)ᶜ
  let R : Finset (Slot r) := I.sigma fun i => univ
  let C : Finset (Slot s) := Jᶜ.sigma fun j => univ
  let N : Finset (Slot s ⊕ (X × Y)) := {b | ∃ a ∈ A, slotEdge r s a b}
  have row_subset : A.toLeft ⊆ R := by
    intro a ha
    exact mem_sigma.mpr ⟨mem_image_of_mem Sigma.fst ha, mem_univ _⟩
  have row_count : A.toLeft.card ≤ ∑ i ∈ I, r i := by
    simpa [R, card_sigma] using card_le_card row_subset
  have col_count : C.card = ∑ j ∈ Jᶜ, s j := by
    simp [C, card_sigma]
  have rect_disjoint : Disjoint A.toRight (I ×ˢ J) := by
    refine disjoint_left.mpr fun c hc hc' => ?_
    exact (mem_compl.mp (mem_product.mp hc').2) (mem_image_of_mem Prod.snd hc)
  have available : C.disjSum (A.toRight ∪ I ×ˢ J) ⊆ N := by
    apply disjSum_subset.mpr
    constructor
    · intro b hb
      have hj : b.1 ∈ Jᶜ := (mem_sigma.mp hb).1
      have hcol : b.1 ∈ A.toRight.image Prod.snd := by simpa [J] using hj
      obtain ⟨c, hc, hcb⟩ := mem_image.mp hcol
      exact mem_toLeft.mpr (mem_filter.mpr
        ⟨mem_univ _, .inr c, mem_toRight.mp hc, hcb⟩)
    · intro c hc
      apply mem_toRight.mpr
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hc with h | h
      · exact ⟨.inr c, mem_toRight.mp h, rfl⟩
      · obtain ⟨a, ha, hac⟩ := mem_image.mp (mem_product.mp h).1
        exact ⟨.inl a, mem_toLeft.mp ha, hac⟩
  have hN := card_le_card available
  rw [card_disjSum, card_union_of_disjoint rect_disjoint, card_product, col_count] at hN
  have hA : A.toLeft.card + A.toRight.card = A.card := card_toLeft_add_card_toRight
  have hcut := cuts I J
  change A.card ≤ N.card
  omega

end BDR
