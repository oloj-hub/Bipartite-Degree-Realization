import BDR.Lower.OrientedCuts

/-!
# Data available on a single path in a half

At the fresh end we have already bounded the horizontal error.
For now we only use the trivial bound R on the row count there.
-/
namespace BDR.Lower.Plan
open Multiset

structure Reading (p : Plan) (c : Wing) (a : Layout) (o : ℤ) : Prop where
  rank : p.Ranked c
  inc : p.Included a
  win : Window p.g o (a.turn c.lo) (a.before (c.hi+1)) (c.body a)
  initial : slackAt p.g o (c.start a) ≤ p.R^2
  terminal : slackAt p.g o (c.stop a) ≤ p.R^2
  height₀ : yAt (c.start a) ≤ p.R
  height₁ : yAt (c.stop a) ≤ p.R
  start_y : p.low c.old - 10*p.W ≤ yAt (c.start a) ∧
    yAt (c.start a) ≤ p.top c.old+p.g+10*p.W
  start_x : Near (p.modulus c.fresh) (xAt o (c.start a)) p.R
  stop_x : p.left c.edge-2*p.W ≤ xAt o (c.stop a) ∧
    xAt o (c.stop a) ≤ p.right c.edge+2*p.W

variable {p : Plan} {c : Wing} {a : Layout} {o : ℤ}

theorem mass_near {s : Selection} {n : ℕ} (x : Near (p.modulus n) (xAt o s) p.R)
    (y : yAt s ≤ p.R) (l : 0 ≤ slackAt p.g o s) (u : slackAt p.g o s ≤ p.R^2) :
    Near (p.modulus n) (s.1.sum+s.2.sum) (2*p.R^2) := by
  have e : |area o s| ≤ p.R^2 := by
    rw [slackAt] at l u
    have := p.g_le_R
    have := p.R_sq
    have := p.gp
    rw [abs_le]
    omega
  have t : |yAt s| ≤ p.R := by rwa [abs_of_nonneg (show 0 ≤ yAt s from num_nn _)]
  have m := (Near.small (D := p.modulus n) e).add (x.mul t)
  rw [area_at,sub_add_cancel,← sq,← two_mul] at m
  exact m

namespace Reading
variable (r : p.Reading c a o)
include r

theorem first : 0 ≤ slackAt p.g o (c.start a) := by
  unfold Wing.start
  split
  · exact r.win.last
  · exact r.win.first

theorem last : 0 ≤ slackAt p.g o (c.stop a) := by
  unfold Wing.stop
  split
  · exact r.win.first
  · exact r.win.last

theorem rows : num (c.body a).1 ≤ p.R := by
  have t := c.y_change r.rank.lt a
  have u := r.height₀
  have v := r.height₁
  have u₀ : 0 ≤ yAt (c.start a) := num_nn _
  have v₀ : 0 ≤ yAt (c.stop a) := num_nn _
  rcases c.sign with m|m <;> rw [m] at t <;> omega

theorem terminal_near : Near (p.modulus c.fresh) (xAt o (c.stop a)) p.R := by
  apply p.x_near _ r.rank.edge
  have := r.stop_x
  have := p.wp
  omega

theorem count_near : Near (p.modulus c.fresh) (num (c.body a).2) (2*p.R) := by
  rw [← c.x_change r.rank.lt a o,two_mul]
  rcases c.sign with e|e
  · rw [e,one_mul]
    exact r.terminal_near.sub r.start_x
  · rw [e,neg_one_mul,neg_sub]
    exact r.start_x.sub r.terminal_near

theorem total_near :
    Near (p.modulus c.fresh) ((c.body a).1.sum+(c.body a).2.sum) (4*p.R^2) := by
  have u := mass_near r.start_x r.height₀ r.first r.initial
  have v := mass_near r.terminal_near r.height₁ r.last r.terminal
  have e : a.before (c.hi+1) = a.turn c.lo+c.body a :=
    a.between (by have := r.rank.lt; omega)
  have k : Near (p.modulus c.fresh)
      ((a.before (c.hi+1)).1.sum+(a.before (c.hi+1)).2.sum -
        ((a.turn c.lo).1.sum+(a.turn c.lo).2.sum)) (2*p.R^2+2*p.R^2) := by
    unfold Wing.start at u
    unfold Wing.stop at v
    split at u <;> rename_i g
    · rw [if_pos g] at v
      exact u.sub v
    · rw [if_neg g] at v
      exact v.sub u
  rw [e,Prod.fst_add,Prod.snd_add,sum_add,sum_add,
    add_add_add_comm,add_sub_cancel_left] at k
  exact k.mono (by omega)

end Reading
end BDR.Lower.Plan
