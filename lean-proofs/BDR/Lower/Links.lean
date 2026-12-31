import BDR.Lower.Interleave

/-!
# Concatenating rectangles in absolute coordinates

A link states the dimensions, bounds and defect of a block of
occurrences. Crossing it is the separate condition that all its cuts
are legal at the given entrance and exit slacks.
-/
namespace BDR.Lower
open Multiset

abbrev Point := ℤ × ℤ

def scoreAt (a : Point) (z : Selection) :=
  z.1.sum + z.2.sum - num z.1*(a.1+num z.2) - a.2*num z.2

def Crosses (a : Point) (z : Selection) (u v : ℤ) :=
  Pass (shift (-a.1) z.1) (shift (-a.2) z.2) u v

structure Link (a b : Point) (z : Selection) (d : ℤ) : Prop where
  tile : Tile (shift (-a.1) z.1) (shift (-a.2) z.2) (b.1-a.1) (b.2-a.2)
  score : scoreAt a z = d

theorem scoreAt_defect (a : Point) (z : Selection) :
    scoreAt a z = defect (shift (-a.1) z.1) (shift (-a.2) z.2) := by
  simp only [scoreAt,defect,mass_shift,num_shift]
  ring

variable {a b c : Point} {z w : Selection} {d e u v t : ℤ}

theorem Crosses.ends (h : Crosses a z u v) : v = u + scoreAt a z :=
  by rw [scoreAt_defect]; exact Pass.ends h

theorem Crosses.first (h : Crosses a z u v) : 0 ≤ u := Pass.first h
theorem Crosses.last (h : Crosses a z u v) : 0 ≤ v := Pass.last h

theorem shift_back (a b : ℤ) (x : Bag) :
    shift (-a) x = shift (b-a) (shift (-b) x) := by
  rw [shift_shift,show b-a + -b = -a by omega]

namespace Link

theorem row (h : Link a b z d) : a.2+num z.1 = b.2 := by
  have r := h.tile.rows
  rw [num_shift] at r; omega
theorem col (h : Link a b z d) : a.1+num z.2 = b.1 := by
  have r := h.tile.cols
  rw [num_shift] at r; omega

theorem nil (a : Point) : Link a a 0 0 := by
  constructor
  · simpa only [Prod.fst_zero,Prod.snd_zero,shift_nil,sub_self] using
      (show Tile (0:Bag) 0 0 0 from Tile.nil)
  · simp [scoreAt]

theorem join (h : Link a b z d) (k : Link b c w e) :
    Link a c (z+w) (d+e) := by
  constructor
  · rw [Prod.fst_add,Prod.snd_add,shift_add,shift_add,shift_back a.1 b.1 w.1,
      shift_back a.2 b.2 w.2,show c.1-a.1=b.1-a.1+(c.1-b.1) by omega,
      show c.2-a.2=b.2-a.2+(c.2-b.2) by omega]
    exact h.tile.join k.tile
  · rw [scoreAt_defect,Prod.fst_add,Prod.snd_add,shift_add,shift_add,shift_back a.1 b.1 w.1,
      shift_back a.2 b.2 w.2,h.tile.defect_add,← h.score,← k.score,scoreAt_defect,scoreAt_defect]

theorem glue (h : Link a b z d) (k : Link b c w e)
    (x : Crosses a z u v) (y : Crosses b w v t) : Crosses a (z+w) u t := by
  rw [Crosses,Prod.fst_add,Prod.snd_add,shift_add,shift_add,
    shift_back a.1 b.1 w.1,shift_back a.2 b.2 w.2]
  exact h.tile.glue k.tile x y

theorem split (h : Link a b z d) (x : Crosses a (z+w) u t) :
    Crosses a z u (u+d) ∧ Crosses b w (u+d) t := by
  rw [Crosses,Prod.fst_add,Prod.snd_add,shift_add,shift_add,
    shift_back a.1 b.1 w.1,shift_back a.2 b.2 w.2] at x
  exact h.tile.separate x (by rw [← h.score,scoreAt_defect])

theorem row_range (h : Link a b z d) {i : ℤ} (hi : i ∈ z.1) : a.1 ≤ i ∧ i ≤ b.1 := by
  have := h.tile.left _ (mem_map.mpr ⟨_,hi,rfl⟩)
  omega

theorem col_range (h : Link a b z d) {i : ℤ} (hi : i ∈ z.2) : a.2 ≤ i ∧ i ≤ b.2 := by
  have := h.tile.right _ (mem_map.mpr ⟨_,hi,rfl⟩)
  omega

end Link

structure Clear (a b : Point) (z : Selection) : Prop where
  link : Link a b z 0
  cross : ∀ t, 0 ≤ t → Crosses a z t t

theorem Clear.join (h : Clear a b z) (k : Clear b c w) : Clear a c (z+w) :=
  ⟨by simpa using h.link.join k.link,fun t ht => h.link.glue k.link (h.cross t ht) (k.cross t ht)⟩

theorem Clear.nil (a : Point) : Clear a a 0 :=
  ⟨Link.nil _,fun _ ht => by simpa [Crosses] using Pass.nil ht⟩

end BDR.Lower
