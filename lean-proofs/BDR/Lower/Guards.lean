import BDR.Lower.Coupled

/-!
# Attaching a strip at each end

The coordinates are local. The interval starts at zero, and the
parameters n,m count additional rows at its two endpoints.
-/
namespace BDR.Lower
open Multiset

structure Guard where
  L : ℤ
  low : Strip
  size : 0 ≤ L
  fits : L ≤ low.U

namespace Guard
variable (G : Guard)

def high : Strip := ⟨G.low.U+G.low.width, by
  have := G.low.nonneg; have := G.low.enough; omega⟩

def w := G.low.width + G.L
def h := G.low.q + G.L
def W := G.w + G.high.width
def H := G.h + G.high.q
def U := G.high.U + G.high.width

theorem dim : 0 ≤ G.h ∧ G.h ≤ G.w ∧ G.w ≤ G.high.U := by
  have := G.size
  have := G.fits
  have := G.low.wide
  have := G.low.pos
  unfold h w high
  dsimp
  omega

theorem dims : G.L ≤ G.H ∧ G.H ≤ G.W ∧ G.W ≤ G.U := by
  have := G.dim
  have := G.low.pos
  have := G.high.wide
  have := G.high.pos
  unfold W H U
  have r : G.L ≤ G.h := by unfold h; omega
  omega

theorem grows : G.low.U ≤ G.high.U := le_add_of_nonneg_right G.low.nonneg
theorem enough : 10 ≤ G.U := G.high.enough.trans (le_add_of_nonneg_right G.high.nonneg)

def leadX (n : ℤ) (p : Stock) :=
  loose n 0 + (reflect G.low.width G.low.row + shiftStock G.low.width p)
def leadY (p : Stock) := reflect G.low.q G.low.col + shiftStock G.low.q p

def stockX (n m : ℤ) (p : Stock) := G.high.rows G.w m (G.leadX n p)
def stockY (p : Stock) := G.high.cols G.h (G.leadY p)

/-- The extended core, with no endpoint rows. -/
def frontX (x : Bag) := rev G.low.width (full G.low.row) + shift G.low.width x
def frontY (y : Bag) := rev G.low.q (full G.low.col) + shift G.low.q y
def extendX (x : Bag) := G.frontX x + shift G.w (full G.high.row)
def extendY (y : Bag) := G.frontY y + shift G.h (full G.high.col)
def withEnds (n m : ℤ) (x : Bag) := copies n 0 + G.extendX x + copies m G.W

theorem full_leadX (n : ℤ) (p : Stock) :
    full (G.leadX n p) = copies n 0 + G.frontX (full p) := by
  simp only [leadX,full_add,full_loose,full_reflect,full_shift,frontX]

theorem full_leadY (p : Stock) : full (G.leadY p) = G.frontY (full p) := by
  simp only [leadY,full_add,full_reflect,full_shift,frontY]

theorem full_stockX (n m : ℤ) (p : Stock) :
    full (G.stockX n m p) = G.withEnds n m (full p) := by
  rw [stockX,Strip.full_rows,G.full_leadX,Strip.moreX,add_assoc (copies n 0) (G.frontX _)]
  rfl

theorem full_stockY (p : Stock) : full (G.stockY p) = G.extendY (full p) := by
  rw [stockY,Strip.full_cols,G.full_leadY]
  rfl

theorem leadX_flip (n : ℤ) (p : Stock) :
    reflect G.w (G.leadX n p) = G.low.rows G.L n (reflect G.L p) := by
  apply Prod.ext <;> simp only [leadX,w,Strip.rows,loose,reflect,shiftStock,Prod.fst_add,Prod.snd_add,
    rev_add,rev_rev_eq,rev_shift,rev_copies,add_sub_cancel_left,sub_zero,zero_add,
    add_comm G.L G.low.width] <;> ac_rfl

theorem leadY_flip (p : Stock) :
    reflect G.h (G.leadY p) = G.low.cols G.L (reflect G.L p) := by
  simp only [leadY,h,Strip.cols,reflect,shiftStock,Prod.fst_add,Prod.snd_add,
    rev_add,rev_rev_eq,rev_shift,add_sub_cancel_left]
  congr 1 <;> ac_rfl

theorem undoX (n : ℤ) (x : Bag) :
    rev G.w (G.low.moreX G.L n x) = copies n 0 + G.frontX (rev G.L x) := by
  rw [Strip.moreX,frontX,shift_rev,w,rev_add,rev_copies,rev_add,rev_shift,
    add_sub_cancel_right,show G.low.width+G.L-(G.L+G.low.width) = 0 by omega]
  ac_rfl

theorem undoY (x : Bag) : rev G.h (G.low.moreY G.L x) = G.frontY (rev G.L x) := by
  rw [Strip.moreY,frontY,shift_rev,h,rev_add,rev_shift,add_sub_cancel_right,add_comm]

end Guard
end BDR.Lower
