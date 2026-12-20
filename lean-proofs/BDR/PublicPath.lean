import Mathlib.Data.Finset.Sort

/-!
# Encoding a table entry along the public path

The public path runs through grades 0 to n. An entry remembers labels only at
W. A processed grade next to an unprocessed one must still belong to W.
Consequently a bit at grade 0 and one just after each grade of W suffice to
recover the entire processed set. Empty intervals may waste one bit.
-/

namespace BDR

/-- Processed grades, retained grades, and just the retained labels. -/
structure Entry (n : ℕ) (α : Type*) (k : ℕ) where
  U : Finset (Fin (n + 1))
  W : Finset (Fin (n + 1))
  subset : W ⊆ U
  size : W.card ≤ k
  lab : ↥W → α
  boundary : ∀ i ∈ U, ∀ j : Fin (n + 1),
    (i.val + 1 = j.val ∨ j.val + 1 = i.val) → j ∉ U → i ∈ W

namespace Entry

variable {n : ℕ} {α : Type*} {k : ℕ}

/-- Processing status at the next grade, with a dummy bit beyond the end. -/
def nextBit (e : Entry n α k) (i : Fin (n + 1)) : Bool :=
  if h : i.val + 1 < n + 1 then decide (⟨i.val + 1, h⟩ ∈ e.U) else false

/-- Two adjacent grades outside W have the same processing status. -/
theorem adjacent_iff (e : Entry n α k) {i j : Fin (n + 1)}
    (hij : i.val + 1 = j.val) (hi : i ∉ e.W) (hj : j ∉ e.W) :
    i ∈ e.U ↔ j ∈ e.U := by
  constructor
  · intro hui
    by_contra huj
    exact hi (e.boundary i hui j (.inl hij) huj)
  · intro huj
    by_contra hui
    exact hj (e.boundary j huj i (.inr hij) hui)

/-- Store retained grades in increasing order and pad unused slots with none. -/
def encode (e : Entry n α k) :
    Bool × (Fin k → Option (Fin (n + 1) × α × Bool)) :=
  (decide (0 ∈ e.U), fun i =>
    if h : i.val < e.W.card then
      let x := e.W.orderIsoOfFin rfl ⟨i.val, h⟩
      some (x.val, e.lab x, e.nextBit x.val)
    else none)

end Entry
end BDR
