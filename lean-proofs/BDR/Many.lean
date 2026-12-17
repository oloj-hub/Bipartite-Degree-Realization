import BDR.Layout

namespace BDR.Layout

/-- A block of H + 2 rows with one contact per internal interface in
each of 3q + 2 successive groups. The base is the first row of the block. -/
def Many {E : Type*} (r time : E → ℕ) (H q : ℕ) : Prop :=
  ∃ (b : ℕ) (e : Fin (H + 1) → Fin (3 * q + 2) → E),
    (∀ i j, r (e i j) = b + i.val) ∧
    (∀ i i' j j', j < j' → time (e i j) < time (e i' j'))

end BDR.Layout
