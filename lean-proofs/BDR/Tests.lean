import BDR.PublicPath
import BDR.Pathwidth

/-! # Directed tests on a labeled public path -/
namespace BDR

abbrev Grade (n : ℕ) := Fin (n + 1)

structure Tests (n : ℕ) (α : Type) where
  ask : Grade n → α → Grade n → Bool
  check : Grade n → α → Grade n → α → Bool

namespace Tests
variable {n k : ℕ} {α : Type} (P : Tests n α)

/-- Same-grade tests and the public path are always included. -/
def needs (i : Grade n) (a : α) (j : Grade n) : Prop :=
  i = j ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ P.ask i a j = true

instance (i : Grade n) (a : α) (j : Grade n) : Decidable (P.needs i a j) := by
  unfold needs
  infer_instance

def Valid (f : Grade n → α) : Prop :=
  ∀ i j, P.needs i (f i) j → P.check i (f i) j (f j) = true

def witness (f : Grade n → α) : SimpleGraph (Grade n) :=
  SimpleGraph.fromRel fun i j => P.needs i (f i) j

def Fits (k : ℕ) : Prop :=
  ∃ f, P.Valid f ∧ HasPathwidthAtMost (P.witness f) k

variable [Inhabited α]

def read (s : Entry n α k) (i : Grade n) : α :=
  if h : i ∈ s.W then s.lab ⟨i,h⟩ else default

def write (s : Entry n α k) (z : Grade n) (a : α) (i : Grade n) : α :=
  if i = z then a else read s i

/-- Check one table update. The old labels are read only on the retained set. -/
def Update (s t : Entry n α k) (z : Grade n) (a : α) : Prop :=
  let X := insert z s.W
  let g := write s z a
  z ∉ s.U ∧ t.U = insert z s.U ∧ t.W ⊆ X ∧
  (∀ i ∈ t.W, read t i = g i) ∧
  (∀ i ∈ X, ∀ j ∈ X, P.needs i (g i) j → P.check i (g i) j (g j) = true) ∧
  (∀ j ∈ s.U, P.needs z (g z) j → j ∈ s.W) ∧
  (∀ i ∈ X, i ∉ t.W → ∀ j, P.needs i (g i) j → j ∈ t.U)

def Step (s t : Entry n α k) : Prop := ∃ z a, P.Update s t z a

def Initial (s : Entry n α k) : Prop := s.U = ∅
def Final (s : Entry n α k) : Prop := s.U = Finset.univ ∧ s.W = ∅

/-- Membership of a table entry after exactly t introductions. -/
def Marked (k : ℕ) : ℕ → Entry n α k → Prop
  | 0, s => Initial s
  | t+1, s => ∃ r, Marked k t r ∧ P.Step r s

def Accept (k : ℕ) : Prop := ∃ s, P.Marked k (n+1) s ∧ Final s

end Tests
end BDR
