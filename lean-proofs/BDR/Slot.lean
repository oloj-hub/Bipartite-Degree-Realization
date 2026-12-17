import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Slots and cells for the matrix construction

A row or column of prescribed sum k has k distinct slots.  A matching
can either leave a cell fixed or route one row slot to one column slot
through that cell.
-/

namespace BDR

variable {X Y : Type*}

/-- The slots of all indices, distinguished within each index. -/
abbrev Slot (r : X → ℕ) := (i : X) × Fin (r i)

@[simp] theorem card_slot [Fintype X] (r : X → ℕ) :
    Fintype.card (Slot r) = ∑ i, r i := by
  simp [Slot, Fintype.card_sigma]

/-- A row slot can take a cell in its row.  A cell can take itself
or a slot in its column. -/
def slotEdge (r : X → ℕ) (s : Y → ℕ) :
    Slot r ⊕ (X × Y) → Slot s ⊕ (X × Y) → Prop
  | .inl _, .inl _ => False
  | .inl a, .inr c => a.1 = c.1
  | .inr c, .inl b => c.2 = b.1
  | .inr c, .inr d => c = d

end BDR
