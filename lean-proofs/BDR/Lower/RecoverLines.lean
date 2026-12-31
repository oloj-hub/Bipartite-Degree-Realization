import BDR.Lower.RemoveGaps

/-! # Applying the two strip tests to the shared lines -/
namespace BDR.Lower.Plan
open Multiset

structure RowWitness (p : Plan) (a b : Layout) (i : ℕ) (x y : Bag) : Prop where
  first : i = 0 → x = full (p.AX i)
  share : 0 < i → Share (p.AX i) (p.BX i) x y
  left : num x = p.L
  right : 0 < i → num y = p.L
  A : a.X i = p.rowBlock i (p.V i+p.half) p.rest x
  B : b.X i = if 0 < i then p.rowBlock i p.half (p.rest+p.V i) y else 0

structure ColWitness (p : Plan) (a b : Layout) (i : ℕ) (x y : Bag) : Prop where
  last : i = p.f → x = full (p.AY i)
  share : i < p.f → Share (p.AY i) (p.BY i) x y
  left : num x = p.L
  right : i < p.f → num y = p.L
  A : a.Y i = p.colBlock i x + p.gapA i
  B : b.Y i = (if i < p.f then p.colBlock i y else 0) + p.gapB i

namespace Validated
variable {p : Plan} {a b : Layout} {i : ℕ} (h : p.Validated a b p.g) (e : p.ExactCounts a)
include h e

theorem recountX (hi : i ≤ p.f) :
    Recount (p.supplyA.X i) (p.supplyB.X i) (a.X i) (b.X i) (p.changeX a i) := by
  have k : full (p.supplyA.X i) = p.A₀.X i :=
    congrArg (fun s => s.X i) p.supplyA_eq
  exact ⟨h.allot.X i (Nat.lt_succ_of_le hi),(e.rows hi).trans (congrArg num k.symm),
    by rw [k]; rfl⟩

theorem recountY (hi : i ≤ p.f) :
    Recount (p.supplyA.Y i) (p.supplyB.Y i) (a.Y i) (b.Y i) (p.changeY a i) := by
  have k : full (p.supplyA.Y i) = p.A₀.Y i :=
    congrArg (fun s => s.Y i) p.supplyA_eq
  exact ⟨h.allot.Y i (Nat.lt_succ_of_le hi),(e.cols hi).trans (congrArg num k.symm),
    by rw [k]; rfl⟩

theorem testX (hi : i ≤ p.f) :
    p.frame.XTest (p.changeX a i) (∃ x y, p.RowWitness a b i x y) := by
  rcases Nat.eq_zero_or_pos i with rfl|j
  · have z : p.changeX a 0 = 0 := by rw [changeX,h.initial.1,sub_self]
    rw [z]
    apply p.frame.xtest_zero
    exact ⟨full (p.AX 0),0,fun _ => rfl,by omega,(p.aReg hi).tile.rows,by omega,
      h.initial.1,h.initial.2⟩
  have k := h.recountX e hi
  simp only [supplyA,supplyB,if_pos j] at k
  obtain ⟨s,t,u,aa,bb⟩ := k.unshift
  have m := p.regularX j hi
  have v := p.Vbound i
  have l := p.space
  have := p.height
  have := p.sizes
  apply p.frame.rows m.1 m.2 _ _ _ _ u
  · intro x y q left right
    have r := (p.bReg (show i-1 < p.f by omega)).tile.cols
    change num (full (p.BX (i-1+1))) = p.L at r
    rw [Nat.sub_add_cancel j] at r
    exact ⟨x,y,by omega,fun _ => q.share,q.count.trans (p.aReg hi).tile.rows,
      fun _ => q.other.count.trans r,by rw [aa,left]; rfl,by rw [bb,right,if_pos j]; rfl⟩
  all_goals omega

theorem testY (hi : i ≤ p.f) :
    p.frame.YTest (p.changeY a i) (∃ x y, p.ColWitness a b i x y) := by
  rcases hi.eq_or_lt with rfl|j
  · have z : p.changeY a p.f = 0 := by rw [changeY,h.final_col.1,sub_self]
    rw [z]
    apply p.frame.ytest_zero
    exact ⟨full (p.AY p.f),0,fun _ => rfl,by omega,(p.aReg le_rfl).tile.cols,by omega,
      h.final_col.1,by simp [h.final_col.2,gapB]⟩
  have k := h.recountY e j.le
  simp only [supplyA,supplyB,if_pos j] at k
  have u := h.lineY e j.le
  obtain ⟨s,t,w,aa,bb⟩ := k.remove_gaps
    (p.guardedY (p.aReg j.le).tile) (p.guardedY (p.bReg j).tile.symm)
    (by have := p.Ebig; omega) u p.separated (p.high_gap i) (p.low_gap i)
  have m := p.regularY j
  apply p.frame.cols m.1 m.2 w
  intro x y q left right
  exact ⟨x,y,by omega,fun _ => q.share,q.count.trans (p.aReg j.le).tile.cols,
    fun _ => q.other.count.trans (p.bReg j).tile.rows,by rw [aa,left]; rfl,
    by rw [bb,right,if_pos j]; rfl⟩

theorem witnesses :
    (∀ i < p.f+1, ∃ x y, p.RowWitness a b i x y) ∧
    (∀ i < p.f+1, ∃ x y, p.ColWitness a b i x y) := by
  have u : ((p.f+1 : ℕ) : ℤ) ≤ p.frame.low.U := by
    change _ ≤ p.E
    simp only [Nat.cast_add,Nat.cast_one]
    change p.F ≤ p.E
    rw [E]
    have := p.base
    have := p.Fbig
    omega
  exact p.frame.pass_tests (h.joint e) u le_rfl
    (fun _ hi => h.testX e (Nat.le_of_lt_succ hi))
    (fun _ hi => h.testY e (Nat.le_of_lt_succ hi))

end Validated
end BDR.Lower.Plan
