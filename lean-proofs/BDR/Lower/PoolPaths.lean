import BDR.Lower.Validated

/-!
# Pooling the margins of both paths

Reflection at m converts row coordinates to degrees on both paths.
The sets of pinned rows and columns are kept separate until the last
reduction to a degree sequence.
-/
namespace BDR.Lower
open Multiset

def poolOf (x y : Stock) : Batch := ⟨x.1,y.1,x.2+y.2⟩

theorem pool_all (x y : Stock) : (poolOf x y).all = full x + full y := by
  simp only [poolOf,Batch.all,full]
  ac_rfl

namespace Plan
variable (p : Plan)

def boards : Boards :=
  ⟨⟨poolOf (reflect p.m (p.supplyA.rows (p.f+1))) (reflect p.m (p.supplyB.rows (p.f+1))),
    poolOf (p.supplyA.cols (p.f+1)) (p.supplyB.cols (p.f+1))⟩,
    p.ra,p.m,p.rb,p.m-p.start,p.g⟩

theorem row_pool : p.boards.p.row.all =
    rev p.m ((p.pathA p.reference).rows (p.f+1)) +
    rev p.m ((p.pathB p.reference).rows (p.f+1)) := by
  rw [boards]
  simp only [pool_all,full_reflect,Groups.rows_all,supplyA_eq,supplyB_eq]

theorem col_pool : p.boards.p.col.all =
    (p.pathA p.reference).cols (p.f+1) + (p.pathB p.reference).cols (p.f+1) := by
  rw [boards]
  simp only [pool_all,Groups.cols_all,supplyA_eq,supplyB_eq]

theorem accepts (h : feasible p.f p.L p.J 0) : p.boards.accepts Gale := by
  obtain ⟨a,b,k⟩ := p.valid_of_feasible h
  have A := (gale_iff (z := a.before (p.f+1)) (show (0:ℤ) + num (a.cols (p.f+1)) = p.m
    by rw [k.colsA,zero_add])).mp k.A
  have B := (gale_iff (z := b.before (p.f+1)) k.colsB).mp k.B
  obtain ⟨r,s,h₀,e,f⟩ := (k.allot.rows le_rfl).reflected p.m
  obtain ⟨c,d,h₁,j,l⟩ := k.allot.cols le_rfl
  refine ⟨r,c,s,d,h₀,h₁,?_,?_,?_,?_,?_,?_⟩
  all_goals dsimp only [boards,poolOf]
  · rw [← e,num_rev,k.rowsA]
  · rw [← j,k.colsA]
  · rw [← f,num_rev,k.rowsB]
  · rw [← l]; have := k.colsB; omega
  · rw [← e,← j]; exact A
  · rw [← f,← l]; exact B

theorem unpack (h : p.boards.accepts (Boards.slack p.g)) :
    ∃ a b, p.Validated a b p.g := by
  obtain ⟨r,c,s,d,x,y,u,v,w,z,l,k⟩ := h
  let X := p.boards.p.row.a+r
  let Y := p.boards.p.row.b+s
  let U := p.boards.p.col.a+c
  let V := p.boards.p.col.b+d
  have hr : Share (reflect p.m (p.supplyA.rows (p.f+1)))
      (reflect p.m (p.supplyB.rows (p.f+1))) X Y := ⟨r,s,x,rfl,rfl⟩
  have hc : Share (p.supplyA.cols (p.f+1)) (p.supplyB.cols (p.f+1)) U V := ⟨c,d,y,rfl,rfl⟩
  have e := hr.reflected p.m
  rw [reflect_reflect,reflect_reflect] at e
  obtain ⟨a,b,g,ar,br,ac,bc⟩ := Allot.from_shares e hc
  have va : 0 + num (a.cols (p.f+1)) = p.m := by rw [ac,zero_add]; exact v
  have vb : p.start + num (b.cols (p.f+1)) = p.m := by
    change num V = p.m - p.start at z
    rw [bc,z]; omega
  refine ⟨a,b,g,by rw [ar,num_rev]; exact u,by rw [ac]; exact v,
    by rw [br,num_rev]; exact w,vb,?_,?_⟩
  · rw [crosses_iff (z := a.before (p.f+1)) va,Groups.before]
    simp only [ar,ac,rev_rev]
    exact l
  · rw [crosses_iff (z := b.before (p.f+1)) vb,Groups.before]
    simp only [br,bc,rev_rev]
    exact k

end Plan
end BDR.Lower
