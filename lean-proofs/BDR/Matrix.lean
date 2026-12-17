import BDR.Slot
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card

/-!
# Extracting a zero-one matrix from a slot matching

The zero cells are exactly those that take themselves.  In every other
cell the matching sends a row slot to the cell and sends the cell to a
column slot.  Counting the two ends of these matches gives the two margins.
-/

namespace BDR

variable {X Y : Type*} {r : X → ℕ} {s : Y → ℕ}

/-- Equal total margins give equal source and target sizes. -/
theorem slot_bijective [Fintype X] [Fintype Y] (hsum : ∑ i, r i = ∑ j, s j)
    {f : Slot r ⊕ (X × Y) → Slot s ⊕ (X × Y)} (hinj : Function.Injective f) :
    Function.Bijective f := by
  refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, ?_⟩
  rw [Fintype.card_sum, Fintype.card_sum, card_slot, card_slot, hsum]

/-- The occupied cells of a line and the slots of that line have equal
images in the target of the matching. -/
private lemma count_line {α β : Type*} {n : ℕ} (line : Set α)
    (slot : Fin n → β) (cell : α → β)
    (hs : Function.Injective slot) (hc : Function.Injective cell)
    (forward : ∀ k, ∃ a ∈ line, slot k = cell a)
    (backward : ∀ a ∈ line, ∃ k, slot k = cell a) :
    line.ncard = n := by
  have himage : cell '' line = Set.range slot := by
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact backward a ha
    · rintro ⟨k, rfl⟩
      obtain ⟨a, ha, he⟩ := forward k
      exact ⟨a, ha, he.symm⟩
  rw [← Set.ncard_image_of_injective line hc, himage, Set.ncard_range_of_injective hs,
    Nat.card_eq_fintype_card, Fintype.card_fin]

section Matching

variable (f : Slot r ⊕ (X × Y) → Slot s ⊕ (X × Y)) (hf : Function.Bijective f)
  (hedge : ∀ a, slotEdge r s a (f a))

include hf hedge

private lemma row_count (i : X) :
    {j : Y | f (.inr (i,j)) ≠ .inr (i,j)}.ncard = r i := by
  apply count_line _ (fun k => f (.inl ⟨i,k⟩)) (fun j => .inr (i,j))
  · intro k l he
    simpa using hf.injective he
  · intro j j' he
    simpa using he
  · intro k
    have he := hedge (.inl ⟨i,k⟩)
    rcases h : f (.inl ⟨i,k⟩) with b | ⟨i',j⟩ <;> rw [h] at he
    · exact False.elim he
    · change i = i' at he
      subst i'
      refine ⟨j, ?_, rfl⟩
      intro hfixed
      cases hf.injective (h.trans hfixed.symm)
  · intro j hj
    obtain ⟨a, h⟩ := hf.surjective (.inr (i,j))
    have he := hedge a
    rw [h] at he
    rcases a with ⟨i',k⟩ | c
    · change i' = i at he
      subst i'
      exact ⟨k, h⟩
    · change c = (i,j) at he
      subst c
      exact (hj h).elim

private lemma column_count (j : Y) :
    {i : X | f (.inr (i,j)) ≠ .inr (i,j)}.ncard = s j := by
  apply count_line _ (fun k => .inl ⟨j,k⟩) (fun i => f (.inr (i,j)))
  · intro k l he
    simpa using he
  · intro i i' he
    simpa using hf.injective he
  · intro k
    obtain ⟨a, h⟩ := hf.surjective (.inl ⟨j,k⟩)
    have he := hedge a
    rw [h] at he
    rcases a with a | ⟨i,j'⟩
    · exact False.elim he
    · change j' = j at he
      subst j'
      refine ⟨i, ?_, h.symm⟩
      intro hfixed
      cases h.symm.trans hfixed
  · intro i hi
    have he := hedge (.inr (i,j))
    rcases h : f (.inr (i,j)) with ⟨j',k⟩ | c <;> rw [h] at he
    · change j = j' at he
      subst j'
      exact ⟨k, rfl⟩
    · change (i,j) = c at he
      subst c
      exact (hi h).elim

end Matching

/-- A matching saturating the source and respecting the allowed edges
gives a zero-one matrix of the prescribed row and column sums. -/
theorem matrix_of_injection [Fintype X] [Fintype Y] (r : X → ℕ) (s : Y → ℕ)
    (hsum : ∑ i, r i = ∑ j, s j)
    (f : Slot r ⊕ (X × Y) → Slot s ⊕ (X × Y))
    (hinj : Function.Injective f) (hedge : ∀ a, slotEdge r s a (f a)) :
    ∃ A : X → Y → Prop, (∀ i, {j | A i j}.ncard = r i) ∧ (∀ j, {i | A i j}.ncard = s j) := by
  have hf := slot_bijective hsum hinj
  exact ⟨fun i j => f (.inr (i,j)) ≠ .inr (i,j),
    row_count f hf hedge, column_count f hf hedge⟩

end BDR
