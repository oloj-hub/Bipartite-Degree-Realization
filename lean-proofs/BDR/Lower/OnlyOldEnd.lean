import BDR.Lower.LoseRows

/-!
# All but a few columns come from the inherited end

The first intervening vertical gap already exceeds the new bound
on the number of rows. Each column on its far side therefore costs
at least one unit of slack at the terminal cut.
-/
namespace BDR.Lower.Plan
open Multiset
variable (p : Plan)

theorem separates {i j : ℕ} (h : i < j) (u : j < p.f) :
    p.top i+p.g+10*p.W+200*(p.C*p.W) < p.low j := by
  have k : 0 < j := by omega
  have v := p.V_vertical k u
  have a := p.top_mono (i := i) (j := j-1) (by omega)
  have d := p.cw
  have w := p.wp
  have l : p.C*p.W ≤ (p.C*p.W)^2 := by nlinarith only [d,w]
  have := p.coarse
  rw [low,p.bottom_before k]
  omega

namespace Reading
variable {p : Plan} {c : Wing} {a : Layout} {o x : ℤ} (r : p.Reading c a o)

theorem other_index (k : c.lo < c.hi) (hx : x ∈ c.otherCols a) :
    ∃ i, c.lo ≤ i ∧ i ≤ c.hi ∧ i ≠ c.old ∧ x ∈ a.Y i := by
  have := c.order
  rcases mem_add.mp hx with e|e
  · obtain ⟨j,l,u,h⟩ := mem_seg e
    exact ⟨j,by omega,by omega,by omega,h⟩
  · exact ⟨c.fresh,by omega,by omega,by omega,e⟩

include r

theorem other_gap (hx : x ∈ c.otherCols a) :
    200*(p.C*p.W) < c.η*(x-yAt (c.start a)) := by
  obtain ⟨i,l,u,e,v⟩ := other_index r.rank.lt hx
  have b := r.rank.bound
  have q := r.inc.col_range (u.trans_lt b) v
  have t := r.start_y
  simp only [Wing.old,Wing.η] at e t ⊢
  split
  · rename_i d
    rw [if_pos d] at e t
    have := p.separates (i := i) (by omega) b
    omega
  · rename_i d
    rw [if_neg d] at e t
    have := p.separates (i := c.lo) (by omega) (u.trans_lt b)
    omega

theorem outside_small (lost : num (a.Y c.fresh) ≤ p.R^2) :
    num (c.otherCols a) ≤ p.R^2 := by
  apply r.far_count
  · rw [c.cols r.rank.lt]
    exact le_add_left _ _
  intro x hx
  have d := (r.few_rows lost).trans_lt (r.other_gap hx)
  rw [← c.y_change r.rank.lt] at d
  have v : 0 < c.η*(x-yAt (c.stop a)) := by linarith only [d]
  exact v

theorem outside_near (lost : num (a.Y c.fresh) ≤ p.R^2) :
    Near (p.modulus c.fresh) (c.otherCols a).sum (p.R^3) := by
  have k : ∀ x ∈ c.otherCols a, Near (p.modulus c.fresh) x p.R := by
    intro x hx
    obtain ⟨i,_,u,_,v⟩ := other_index r.rank.lt hx
    have hi := u.trans_lt r.rank.bound
    exact Near.small (p.y_abs hi (mem_of_le (r.inc.Y i hi) v))
  apply (Near.bag k).mono
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (r.outside_small lost) (by have := p.Rpos; omega)

theorem inherited_count (lost : num (a.Y c.fresh) ≤ p.R^2) :
    Near (p.modulus c.fresh) (num (a.Y c.old)) (3*p.R^2) := by
  have v := r.count_near.sub (Near.nonneg (num_nn _) (r.outside_small lost))
  rw [c.cols r.rank.lt,num_add,add_sub_cancel_right] at v
  exact v.mono (by have := p.R_sq; omega)

end Reading
end BDR.Lower.Plan
