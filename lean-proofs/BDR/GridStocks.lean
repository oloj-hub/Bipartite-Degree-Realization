import BDR.GridHeights
import BDR.GridPanels

/-!
# Early supplies in the representative

Restrict the stocks to the full initial interval. All groups from times
at most T+1 already lie between the marks at the ends of I_{2T}.
This fixed pair of marks is used when taking triples with later swaps.
-/

namespace BDR.Sharp
open Finset MarkedGrid

variable {n H q T : ℕ} {G : MarkedGrid n H q}

/-- Rounding half a dyadic count up gives the preceding power of two,
including the case of a single available token. -/
theorem dyadic_half (k : ℕ) : (2^k+1)/2 = 2^(k-1) := by
  cases k with
  | zero => decide
  | succ k =>
    rw [Nat.pow_succ, Nat.add_sub_cancel]
    omega

theorem MarkedGrid.signs_of_swaps {i U m e : ℕ} {I : ColInterval}
    (hi : i < H) (both : ∀ sign, G.Swaps i I.left I.right (2^m) U (2^e) sign) :
    (G.restrictStock i I).Signs m e := by
  intro side
  cases side with
  | true =>
    obtain ⟨x,y,ok⟩ := both true
    refine ⟨x,y,x.injective,y.injective,fun j => ?_⟩
    obtain ⟨mx,my,lo,up,gt,width⟩ := ok j
    simp only [↓reduceIte] at lo up gt width
    have xy : G.pos i (x j) < G.pos i (y j) := by omega
    exact ⟨mem_filter.mpr ⟨mx,hi,lo,xy.le.trans up⟩, mem_filter.mpr
      ⟨my,hi,lo.trans xy.le,up⟩,xy,show G.pos i (y j) ≤ G.pos i (x j) + 2^e by omega⟩
  | false =>
    obtain ⟨x,y,ok⟩ := both false
    refine ⟨y,x,y.injective,x.injective,fun j => ?_⟩
    obtain ⟨mx,my,lo,up,gt,width⟩ := ok j
    simp only [Bool.false_eq_true, ↓reduceIte] at lo up gt width
    have xy : G.pos i (y j) < G.pos i (x j) := by omega
    exact ⟨mem_filter.mpr ⟨my,hi,lo,xy.le.trans up⟩, mem_filter.mpr
      ⟨mx,hi,lo.trans xy.le,up⟩,xy,show G.pos i (x j) ≤ G.pos i (y j) + 2^e by omega⟩

namespace HeightArray
variable (A : HeightArray G T) {i j t : ℕ}

def stock (i : ℕ) := G.restrictStock (i+1) (A.I (12*T))
def oldLo (i : ℕ) := G.mark (i+1) (A.I (2*T)).left
def oldHi (i : ℕ) := G.mark (i+1) (A.I (2*T)).right

theorem stock_signs (lo : 0 < i) (hi : i+1 < T^5) (ht : 0 < t) (h : t ≤ T+1) :
    (A.stock i).Signs (GridGrowth.mu A.u i t - 1) (A.u i t) := by
  have l := A.large
  obtain ⟨_,_,_,_,_,_,_,_,both⟩ := A.root_offers lo hi ht (by omega)
  simp only [dyadic_half] at both
  exact MarkedGrid.signs_of_swaps (by have := A.rows; omega) both

theorem stock_groups (lo : 0 < i) (hi : i+1 < T^5) (adj : GridGrowth.Neighbors i j)
    (ht : 0 < t) (h : t ≤ T+1) :
    (A.stock i).Groups (decide (j < i)) (A.u j (t-1) - 1) (A.u i t)
      (A.oldLo i) (A.oldHi i) := by
  have l := A.large
  have row : i+1 < H := by have := A.rows; omega
  have g := A.groups lo hi (Or.symm adj) ht (by omega)
  unfold MarkedGrid.TwoGroups at g
  rw [dyadic_half] at g
  obtain ⟨x,y,ok⟩ := g
  have level : A.level i t ≤ 2*T := by
    have := A.times.bound i (by omega) t (by omega)
    change A.level i t ≤ _ at this
    omega
  obtain ⟨lower,upper⟩ := A.nested level (by omega)
  obtain ⟨outer,inner⟩ := A.nested (show 2*T ≤ 12*T by omega) le_rfl
  have top : (A.I (12*T)).right < q := by have := A.right; omega
  have len := A.long (show A.level i t ≤ 12*T by omega)
  have len' := Nat.pow_pos (n := 2) (Nat.pow_pos (n := T) (by decide : 0 < 2))
  have left := G.mark_mono row lower (by omega)
  have right := G.mark_mono row upper (by omega)
  have l₀ := G.mark_mono row outer (by omega)
  have r₀ := G.mark_mono row inner top
  have stock_eq : G.stock (i+1) (j+1) =
      (if decide (j < i) then G.up (i+1) else G.down (i+1)) := by
    simp [MarkedGrid.stock]
  refine ⟨x,y,x.injective,y.injective,fun k m => ?_⟩
  obtain ⟨mx,my,a,b,c,d⟩ := ok k m
  rw [stock_eq] at mx my
  have low := left.trans a
  have high := c.trans right
  exact ⟨mem_filter.mpr ⟨mx,row,l₀.trans low,b.le.trans (high.trans r₀)⟩,
    mem_filter.mpr ⟨my,row,(l₀.trans low).trans b.le,high.trans r₀⟩,low,b,high,
    show G.pos (i+1) (y m) ≤ G.pos (i+1) (x k) + 2^(A.u i t) by omega⟩

end HeightArray
end BDR.Sharp
