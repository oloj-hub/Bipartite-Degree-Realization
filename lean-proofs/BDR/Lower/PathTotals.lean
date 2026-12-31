import BDR.Lower.PathUnits

/-!
# Reference defects

Unlike a legal assignment, the reference filling can have nonzero
defect at a boundary. Its magnitude is bounded by charging the area
of one original core per step. At the common endpoint the defects
of the two paths add to zero.
-/
namespace BDR.Lower
open Multiset

theorem Tile.bound {x y : Bag} {w h : ℤ} (t : Tile x y w h) :
    |defect x y| ≤ w*h := by
  have u := t.left.upper
  have v := t.right.upper
  rw [t.rows] at u
  rw [t.cols] at v
  rw [defect,t.rows,t.cols,abs_le]
  constructor <;> linarith only [t.left.lower,t.right.lower,u,v]

namespace Plan
variable (p : Plan)

theorem gainA_bound {i : ℕ} (hi : i ≤ p.f+1) :
    |p.gainA p.reference i| ≤ p.budget := by
  have u (j) (hj : j < i) : |defect (p.reference.ax j) (p.reference.ay j)| ≤ p.L^2 :=
    by rw [sq]; exact (p.ref_size.A j (by omega)).bound
  exact (pref_abs u).trans (mul_le_mul_of_nonneg_right (by unfold F; omega) (sq_nonneg _))

theorem gainB_bound {i : ℕ} (hi : i ≤ p.f) :
    |p.gainB p.reference i| ≤ p.budget := by
  have u (j) (hj : j < i) :
      |defect (p.reference.bx (j+1)) (p.reference.byCol j)| ≤ p.L^2 :=
    by rw [sq]; exact (p.ref_size.B j (by omega)).bound
  exact (pref_abs u).trans (mul_le_mul_of_nonneg_right (by unfold F; omega) (sq_nonneg _))

theorem gains : p.gainA p.reference (p.f+1) + p.gainB p.reference p.f = 0 := by
  obtain ⟨a,l,r,c,h⟩ := p.chain.balance
  have e : ∀ i ≤ p.f+1, p.gainA p.reference i = a (2*i) := by
    intro i hi
    induction i with
    | zero => simp [gainA,l]
    | succ i ih =>
      rw [gainA,gain_step,show 2*i.succ = 2*i+2 by omega,h (2*i) (by omega)]
      exact congrArg (· + defect (full (p.J (2*i)).1) (full (p.J (2*i)).2)) (ih (by omega))
  have f : ∀ i ≤ p.f, p.gainB p.reference i = a (2*i+1) := by
    intro i hi
    induction i with
    | zero => simp [gainB,r]
    | succ i ih =>
      rw [gainB,gain_step,defect_swap,show 2*i.succ+1 = 2*i+1+2 by omega,h (2*i+1) (by omega)]
      exact congrArg (· + defect (full (p.J (2*i+1)).1) (full (p.J (2*i+1)).2)) (ih (by omega))
  rw [e _ le_rfl,f _ le_rfl,show 2*(p.f+1) = 2*p.f+2 by omega,add_comm,c]

theorem start_pos : 0 ≤ p.start := p.left_pos _
theorem width_pos : 0 ≤ p.m-p.start := by
  have e := (p.wholeB p.ref_size).col
  have := num_nn ((p.pathB p.reference).before (p.f+1)).2
  dsimp only at e
  omega
theorem m_pos : 0 ≤ p.m := by have := p.width_pos; have := p.start_pos; omega
theorem ra_pos : 0 ≤ p.ra := p.top_pos _
theorem rb_pos : 0 ≤ p.rb := p.top_pos _

theorem balance_boards : p.boards.p.row.all.sum = p.boards.p.col.all.sum := by
  have a := p.wholeA p.ref_size
  have b := p.wholeB p.ref_size
  have u := a.score
  have v := b.score
  change area 0 _ = _ at u
  change area p.start _ = _ at v
  rw [area_eq,a.col] at u
  rw [area_eq,b.col] at v
  simp only [Groups.before] at u v
  rw [row_pool,col_pool,sum_add,sum_add,mass_rev,mass_rev]
  linarith only [p.gains,u,v]

end Plan
end BDR.Lower
