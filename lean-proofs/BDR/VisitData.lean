import BDR.MarkedGrid
import BDR.NoGrid

/-! Grade intervals and signed changes associated with exchange windows. -/
namespace BDR.Sharp
open Finset Exchange
variable {n h q : ℕ}

/-- The marks are the first grades of every fourth track. -/
def GridVisit.start (w : GridVisit) := 4*w.left+4
def GridVisit.len (w : GridVisit) := 4*(w.right-w.left)+1

abbrev Raw (n h q : ℕ) := OrderedGrid.Grid n h (4*(q+2))
def vlo (G : Raw n h q) (X : ℕ → Bool) (w : GridVisit) :=
  G.low n X w.row w.start w.len
def vhi (G : Raw n h q) (X : ℕ → Bool) (w : GridVisit) :=
  G.high n X w.row w.start w.len

/-- The tokens that enter R minus the ones leaving R. -/
def delta (d : ℕ → ℕ) (p : GridSelection) (z : ℕ) : ℤ :=
  Exchange.excess (p.up.val.map d) z - Exchange.excess (p.down.val.map d) z

structure Change (lo hi g : ℕ) (X : Bool) (D : ℕ → ℤ) : Prop where
  before : ∀ z, z ≤ lo → D z = if X then (g : ℤ) else -(g : ℤ)
  after : ∀ z, hi ≤ z → D z = 0
  bounds : ∀ z, if X then 0 ≤ D z ∧ D z ≤ g else -(g : ℤ) ≤ D z ∧ D z ≤ 0

structure Corners {ι : Type*} (x y : ι → ℕ) (loX hiX loY hiY : ℕ) : Prop where
  sep : hiY < loX
  a : ∃ t, hiX ≤ x t ∧ hiY ≤ y t
  b : ∃ t, x t ≤ loY ∧ y t ≤ loX

def PairCorners {ι : Type*} (x y : ι → ℕ) (lo hi : GridVisit → ℕ) (X : ℕ → Bool)
    (w v : GridVisit) : Prop :=
  X w.row ≠ X v.row ∧
    if X w.row then Corners x y (lo w) (hi w) (lo v) (hi v)
    else Corners x y (lo v) (hi v) (lo w) (hi w)

end BDR.Sharp
