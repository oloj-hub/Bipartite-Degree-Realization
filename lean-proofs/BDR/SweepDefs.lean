import BDR.Layout

/-! Conditions for scanning a layout of contacts one block at a time. -/

namespace BDR.Layout

variable {E : Type}

/-- Each block admits at most `3*q+2` successive groups, including a possible
incomplete last group. Within each group there is an internal interface
whose only possible contact is the contact ending the group. -/
def Few (r time : E → ℕ) (H q : ℕ) : Prop :=
  ∃ group hole : ℕ → ℕ → ℕ,
    (∀ b t, group b t < 3*q+2) ∧
    (∀ b, Monotone (group b)) ∧
    (∀ b g, b*(H+2) ≤ hole b g ∧ hole b g + 1 < (b+1)*(H+2)) ∧
    (∀ b e f, r e = hole b (group b (time e)) →
      group b (time e) = group b (time f) → time f ≤ time e)

/-- Strict row order with the contact time as tie breaker. -/
def Before (r time : E → ℕ) (v w : E × Bool) : Prop :=
  row r v < row r w ∨ row r v = row r w ∧ time v.1 < time w.1

/-- Neighboring vertices of one public path in the expanded layout.
The bound of four permits a restart at the end of a piece. -/
def Consecutive (r time : E → ℕ) (v w : E × Bool) : Prop :=
  row r v % 2 = row r w % 2 ∧ row r w ≤ row r v + 4 ∧ Before r time v w ∧
  ∀ z, row r z % 2 = row r v % 2 → Before r time v z → Before r time z w → False

/-- Edges are either contacts or consecutive pairs on a public path. -/
def LocalEdges (r time : E → ℕ) (G : SimpleGraph (E × Bool)) : Prop :=
  ∀ v w, G.Adj v w → v.1 = w.1 ∨ Consecutive r time v w ∨ Consecutive r time w v

end BDR.Layout

