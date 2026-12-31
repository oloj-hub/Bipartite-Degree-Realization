import BDR.Lower.SeparateOld

/-!
# The remainder from the columns

Subtracting the lower count and the central columns from the total
also determines the upper count up to a small remainder. Each of
the two paths has just two heights. Restoring their short higher
parts costs at most g times the old offset per path.
-/
namespace BDR.Lower.Plan
open Multiset

variable {p : Plan} {c : Wing} {a : Layout} {o : ℤ}

theorem Ranked.path_sum (h : p.Ranked c) {s : Bag} (k : s ≤ p.lower c ∨ s ≤ p.upper c)
    (n : Near (p.modulus c.fresh) (num s) (6*p.R^2)) :
    Near (p.modulus c.fresh) s.sum (6*p.R^3+p.g*p.lag c.old) := by
  obtain ⟨y,h₁,h₂⟩ := p.paths_band c h s k
  have u := (n.mul_right h₁).add (Near.small (D := p.modulus c.fresh) (p.across_approx _ _ h₂))
  rw [add_sub_cancel] at u
  exact u.mono (by apply le_of_eq; ring)

theorem Ranked.center_sum (h : p.Ranked c) {s : Bag} (k : s ≤ p.centers c.old) :
    Near (p.modulus c.fresh) s.sum (2*p.R^2) := by
  have a : ∀ x ∈ s, Near (p.modulus c.fresh) x p.R := by
    intro x hx
    exact Near.small (p.y_abs h.old (mem_of_le (k.trans (p.centers_le h.old)) hx))
  have b := (num_le k).trans (p.centers_size h.old)
  exact (Near.bag a).mono (by
    linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ p.R by have := p.Rpos; omega)])

namespace Reading
variable (r : p.Reading c a o)
include r

theorem col_remainder (w : p.OldParts c a) (lost : num (a.Y c.fresh) ≤ p.R^2) :
    Near (p.modulus c.fresh) (c.body a).2.sum (20*p.R^3+2*p.g*p.lag c.old) := by
  obtain ⟨l,u,v,e,j,k,m,n⟩ := w
  have t := r.inherited_count lost
  rw [e,num_add,num_add] at t
  have q := Near.nonneg (D := p.modulus c.fresh) (num_nn _) ((num_le m).trans
    (p.centers_size r.rank.old))
  have f := (t.sub n).sub q
  rw [add_sub_cancel_left,add_sub_cancel_right] at f
  have d := p.R_sq
  have b := p.R_cube
  have z := sq_nonneg p.R
  have u₁ := r.rank.path_sum (.inl j) (n.mono (by omega))
  have u₂ := r.rank.path_sum (.inr k) (f.mono (by omega))
  rw [c.cols r.rank.lt,e,sum_add,sum_add,sum_add]
  apply ((u₁.add (u₂.add (r.rank.center_sum m))).add (r.outside_near lost)).mono
  linarith only [b,z]

theorem no_loss (w : p.OldParts c a) (lost : num (a.Y c.fresh) ≤ p.R^2) : False := by
  have x := (r.row_remainder.add (r.col_remainder w lost)).sub r.total_near
  rw [add_right_comm _ (num (a.P c.fresh) * p.lag c.fresh),add_sub_cancel_left] at x
  have n := r.inc.pin c.fresh r.rank.pos r.rank.fresh
  have u := r.inc.probes r.rank.fresh
  have m : (p.R^2+2*p.g*p.lag c.old+(20*p.R^3+2*p.g*p.lag c.old))+4*p.R^2 <
      p.lag c.fresh := by
    linarith only [r.rank.lag_small,p.Slarge,p.R_four,p.R_cube,(p.lag_range c.fresh).1,
      p.Sp]
  apply x.impossible n m
  have k : num (a.P c.fresh)+1 ≤ p.Z := by have := p.Zbig; have := p.gp; omega
  have t := mul_le_mul_of_nonneg_right k (p.Sp.le.trans (p.lag_range c.fresh).1)
  rw [modulus]
  linarith only [m,t]

theorem no_shortage (w : p.OldParts c a) {z : Layout}
    (y : p.low c.fresh ≤ yAt (c.stop z) ∧ yAt (c.stop z) ≤ p.top c.fresh+p.g) :
    -(10*p.W) ≤ c.η * dy (c.stop a) (c.stop z) :=
  le_of_not_gt (fun d => r.no_loss w (r.lose y d))

end Reading
end BDR.Lower.Plan
