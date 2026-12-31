import BDR.Lower.RowRemainder

/-!
# Losing the columns of the fresh end

If too few rows have been counted in the direction of the half,
every retained column of the fresh end costs at least one unit
of terminal slack. All the groups strictly inside the half together
are small compared with the gap at that end.
-/
namespace BDR.Lower.Plan
open Multiset

theorem large_K (p : Plan) (i : ℕ) : 1000000*p.R^2 ≤ p.K i :=
  p.Sbig.trans (p.Klarge _)

theorem K_pos (p : Plan) (i : ℕ) : 0 < p.K i := p.Sp.trans_le (p.Klarge i)

theorem W_K (p : Plan) (i : ℕ) : 1000000*p.W ≤ p.K i :=
  (mul_le_mul_of_nonneg_left (p.W_le_R.trans p.R_sq) (by decide)).trans (p.large_K i)

namespace Reading
variable {p : Plan} {c : Wing} {a z : Layout} {o : ℤ} (r : p.Reading c a o)
include r

theorem far_count {s : Bag} (h : s ≤ (c.body a).2)
    (e : ∀ x ∈ s, 1 ≤ c.η*(x-yAt (c.stop a))) : num s ≤ p.R^2 := by
  have u := c.credit_ge e
  rw [mul_one] at u
  exact (u.trans (r.win.end_cost h)).trans r.terminal

theorem lose (y : p.low c.fresh ≤ yAt (c.stop z) ∧
    yAt (c.stop z) ≤ p.top c.fresh+p.g)
    (d : c.η * dy (c.stop a) (c.stop z) < -(10*p.W)) :
    num (a.Y c.fresh) ≤ p.R^2 := by
  apply r.far_count
  · rw [c.cols r.rank.lt,Wing.otherCols]
    exact (le_add_left _ _).trans (le_add_left _ _)
  intro x hx
  have v := r.inc.col_range r.rank.fresh hx
  have k := y_shift (c.stop a) (c.stop z)
  rw [low,top] at y v
  have := p.coarse
  rcases c.sign with e|e <;> rw [e] at d ⊢ <;> omega

theorem interior_small :
    1000000*num (c.mid a.Y) ≤ p.K c.fresh := by
  have h := r.rank
  apply p.shrink (p.count_limit h.bound.le) (p.K_pos _).le
  apply bound_seg
  intro j l u
  have x := r.inc.cols (u.trans h.bound)
  have v := p.Kdrop (h.inside j l u)
  have f := p.Fpos
  have k := (p.K_pos j).le
  have b := mul_le_mul_of_nonneg_right p.Zbig.1 k
  have m := p.F_width
  have z := p.large_K c.fresh
  linarith only [v,b,m,z,p.R_sq,p.Rpos,mul_le_mul_of_nonneg_left x f,
    mul_nonneg f k]

theorem few_other (lost : num (a.Y c.fresh) ≤ p.R^2) :
    100*num (c.otherCols a) ≤ p.K c.fresh := by
  have := r.interior_small
  have := p.large_K c.fresh
  have := num_nn (c.mid a.Y)
  rw [Wing.otherCols,num_add]
  omega

theorem old_count : num (a.Y c.old) ≤ 3*p.K c.old := by
  have := p.W_K c.old
  have := p.coarse
  have := r.inc.cols r.rank.old
  omega

theorem old_credit :
    c.credit (yAt (c.start a)) (a.Y c.old) ≤ 36*p.K c.old*p.W := by
  have v := p.wp
  have d := r.start_y
  have u : ∀ x ∈ a.Y c.old, c.η*(x-yAt (c.start a)) ≤ 12*p.W := by
    intro x hx
    have e := r.inc.col_range r.rank.old hx
    rw [low,top] at e d
    have := p.coarse
    rcases c.sign with w|w <;> rw [w] <;> omega
  linarith only [c.credit_le u,mul_le_mul_of_nonneg_right r.old_count (show 0 ≤ p.W by omega)]

theorem available :
    c.debit (xAt o (c.stop a)) (c.body a).1 ≤
      36*p.K c.old*p.W + num (c.otherCols a)*num (c.body a).1 + p.R^2 := by
  have e : c.otherCols a ≤ (c.body a).2 := by
    rw [c.cols r.rank.lt]; exact le_add_left _ _
  have u := r.win.end_cost e
  rw [c.balance a p.g o r.rank.lt,c.cols r.rank.lt,Wing.credit_add,
    c.pay_shift r.rank.lt (c.otherCols a)]
  linarith only [u,r.initial,r.old_credit]

end Reading
end BDR.Lower.Plan
