import BDR.Lower.Links

/-! # Straight steps and rectangles with a single active core -/
namespace BDR.Lower

theorem Clear.vert (x y h : ℤ) (u : 0 ≤ h) :
    Clear (x,y) (x,y+h) (copies h x,0) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa only [shift_copies,neg_add_cancel,shift_nil,sub_self,add_sub_cancel_left] using
      (Tile.vert u)
  · simp [scoreAt,u,mul_comm]
  · intro a ha
    simpa [Crosses] using (Pass.vert (h := h) ha)

theorem Clear.horiz (x y w : ℤ) (u : 0 ≤ w) :
    Clear (x,y) (x+w,y) (0,copies w y) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa only [shift_copies,neg_add_cancel,shift_nil,sub_self,add_sub_cancel_left] using
      (Tile.horiz u)
  · simp [scoreAt,u,mul_comm]
  · intro a ha
    simpa [Crosses] using (Pass.horiz (w := w) ha)

/-- Crossing this block is equivalent to passing the indicated core. -/
structure Along (a b : Point) (z : Selection) (x y : Bag) : Prop where
  link : Link a b z (defect x y)
  same : ∀ u v, Crosses a z u v ↔ Pass x y u v

namespace Along
variable {a b c : Point} {z w : Selection} {x y : Bag}

theorem prepend (h : Along b c w x y) (r : Clear a b z) : Along a c (z+w) x y := by
  refine ⟨by simpa using r.link.join h.link,fun u v => ⟨?_,?_⟩⟩
  · intro j
    exact (h.same _ _).mp (by simpa only [add_zero] using (r.link.split j).2)
  · intro j
    exact r.link.glue h.link (r.cross _ j.first) ((h.same _ _).mpr j)

theorem append (h : Along a b z x y) (r : Clear b c w) : Along a c (z+w) x y := by
  refine ⟨by simpa using h.link.join r.link,fun u v => ⟨?_,?_⟩⟩
  · intro j
    have e := j.ends
    rw [(h.link.join r.link).score,add_zero] at e
    rw [e]
    exact (h.same _ _).mp (h.link.split j).1
  · intro j
    exact h.link.glue r.link ((h.same _ _).mpr j) (r.cross _ j.last)

end Along
namespace Plan
variable (p : Plan)

theorem rectangle {x y : Bag} (h : Tile x y p.L p.L) (i j : ℕ) :
    Along (p.left i,p.baseY j) (p.right i,p.baseY j+p.h)
      (shift (p.left i) (p.frame.extendX x),p.colBlock j y) x y := by
  have d : Tile x y p.frame.L p.frame.L := h
  constructor
  · constructor
    · simp only [colBlock,shift_shift,neg_add_cancel,shift_zero,right,add_sub_cancel_left]
      exact p.frame.tile d
    · rw [scoreAt_defect]
      simp only [colBlock,shift_shift,neg_add_cancel,shift_zero]
      exact p.frame.defect_eq d
  · intro a b
    simp only [Crosses,colBlock,shift_shift,neg_add_cancel,shift_zero]
    exact p.frame.pass_iff d

theorem surround {x y : Bag} (h : Tile x y p.L p.L) {l r : ℤ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (i j : ℕ) :
    Along (p.left i,p.baseY j-l) (p.right i,p.baseY j+p.h+r)
      (p.rowBlock i l r x,p.colBlock j y) x y := by
  have f := Clear.vert (p.left i) (p.baseY j-l) l hl
  rw [sub_add_cancel] at f
  have z := ((p.rectangle h i j).prepend f).append
    (Clear.vert (p.right i) (p.baseY j+p.h) r hr)
  simpa only [Prod.mk_add_mk,zero_add,add_zero,rowBlock,Guard.withEnds,
    shift_add,shift_copies,right,w] using z

theorem across_link (i : ℕ) (y : ℤ) :
    Clear (p.right i,y) (p.left (i+1),y+p.g) (p.probes i,p.across i y) := by
  have l := p.long i
  have v := p.Sp
  have a := Clear.horiz (p.right i) y (p.K i-p.lag i) (by omega)
  rw [show p.right i+(p.K i-p.lag i)=p.probe i by rw [probe,left_next]; ring] at a
  have b := a.join (Clear.vert (p.probe i) y p.g (by have := p.gp; omega))
  have c := b.join (Clear.horiz (p.probe i) (y+p.g) (p.lag i) (by omega))
  rw [show p.probe i+p.lag i = p.left (i+1) by rw [probe,sub_add_cancel]] at c
  simpa only [Prod.mk_add_mk,zero_add,add_zero,probes,across] using c

end Plan
end BDR.Lower
