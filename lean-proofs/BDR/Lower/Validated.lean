import BDR.Lower.Tour

/-!
# A cut condition on two complete paths

Both paths end at the same horizontal coordinate m. A row at
coordinate x has degree m-x even when the path starts at a nonzero
offset. Column coordinates are the degrees themselves.
-/
namespace BDR.Lower
open Multiset

def area (o : ℤ) (z : Selection) := scoreAt (o,0) z

theorem area_eq (o : ℤ) (z : Selection) :
    area o z = z.1.sum + z.2.sum - num z.1*(o+num z.2) := by simp [area,scoreAt]

variable {z t : Selection} {h o m d : ℤ}

theorem Crosses.cut (e : Crosses (o,0) z d d) (u : t ≤ z) : 0 ≤ d + area o t := by
  rw [area,scoreAt_defect]
  exact Pass.cut e _ (shift_le _ u.1) _ (shift_le _ u.2)

theorem Crosses.total (e : Crosses (o,0) z d d) : area o z = 0 := by
  have := e.ends
  unfold area
  omega

theorem crosses_iff (b : o+num z.2 = m) :
    Crosses (o,0) z d d ↔ Boards.slack d (rev m z.1) z.2 := by
  constructor
  · intro a
    have u := a.total
    rw [area_eq,b] at u
    refine ⟨by rw [mass_rev]; omega,?_⟩
    intro i hi j hj
    obtain ⟨l,hl,rfl⟩ := fromMap hi
    change (rev m l).sum ≤ num (rev m l)*(num z.2-num j) + j.sum + d
    rw [mass_rev,num_rev,← b]
    have e := a.cut (t := (l,j)) ⟨hl,hj⟩
    rw [area_eq] at e
    dsimp only at e
    linarith only [e]
  · rintro ⟨e,k⟩
    rw [mass_rev] at e
    constructor
    · rw [← scoreAt_defect]
      change d = d + area o z
      rw [area_eq,b]; omega
    · intro u hu v hv
      obtain ⟨i,hi,rfl⟩ := fromMap hu
      obtain ⟨j,hj,rfl⟩ := fromMap hv
      change 0 ≤ d + defect (shift (-o) i) (shift (-0) j)
      have l := k _ (show rev m i ≤ rev m z.1 from map_le_map hi) _ hj
      rw [mass_rev,num_rev,← b] at l
      simp only [defect,num_shift,mass_shift]
      linarith only [l]

theorem gale_iff (b : o+num z.2 = m) :
    Crosses (o,0) z 0 0 ↔ Gale (rev m z.1) z.2 := by
  rw [crosses_iff b]
  exact ⟨fun e => ⟨e.1,fun {i j} hi hj => by simpa using e.2 i hi j hj⟩,
    fun e => ⟨e.balance,e.bound⟩⟩

namespace Plan
variable (p : Plan)

/-- The full information extracted from the two boards. -/
structure Validated (a b : Layout) (d : ℤ) : Prop where
  allot : Allot (p.f+1) p.supplyA p.supplyB a b
  rowsA : num (a.rows (p.f+1)) = p.ra
  colsA : num (a.cols (p.f+1)) = p.m
  rowsB : num (b.rows (p.f+1)) = p.rb
  colsB : p.start + num (b.cols (p.f+1)) = p.m
  A : Crosses (0,0) (a.before (p.f+1)) d d
  B : Crosses (p.start,0) (b.before (p.f+1)) d d

theorem valid_of_feasible {d : ℤ} (h : feasible p.f p.L p.J d) :
    ∃ a b, p.Validated a b d := by
  obtain ⟨v,a,b,g,l,r,y,z,u,w⟩ := p.separate h
  have a₀ := p.wholeA g.toSized
  have b₀ := p.wholeB g.toSized
  have ha := (p.tourA g.toSized).forward (a := a) (fun _ hi => u _ (Nat.le_of_lt_succ hi))
    (u _ (Nat.zero_le _)).first
  have hb := (p.tourB g.toSized).forward w (w _ (by have := p.many; omega : 0 < p.f)).first
  rw [l,y,posA_zero] at ha
  rw [r,z,posB_zero,← p.endB] at hb
  exact ⟨_,_,p.allocated g,by simpa [Groups.before] using a₀.row,
    by simpa [Groups.before] using a₀.col,
    by simpa [Groups.before] using b₀.row,b₀.col,ha,hb⟩

theorem feasible_of_recovered {d : ℤ} {a b : Layout} (h : p.Validated a b d) {v : Margins}
    (g : p.Distributed v) (e : a.before (p.f+1) = (p.pathA v).before (p.f+1))
    (f : b.before (p.f+1) = (p.pathB v).before (p.f+1)) : feasible p.f p.L p.J d := by
  have m := h.A
  have n := h.B
  rw [e,← p.posA_zero] at m
  rw [f,p.endB,← p.posB_zero] at n
  obtain ⟨l,i,j,u⟩ := (p.tourA g.toSized).backward m
  obtain ⟨r,k,t,w⟩ := (p.tourB g.toSized).backward n
  exact p.interleave ⟨v,l,r,g,i,k,j,t,(fun _ hi => u _ (Nat.lt_succ_of_le hi)),w⟩

end Plan
end BDR.Lower
