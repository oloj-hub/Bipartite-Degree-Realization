import BDR.Lower.WingPositions

/-! # Slack at the bounding cuts of a half -/
namespace BDR.Lower

theorem y_mono {s t : Selection} (h : s ≤ t) : yAt s ≤ yAt t := num_le h.1

namespace Plan
variable {p : Plan} {c : Wing} {a b : Layout}

theorem Account.cap {s t : Selection} {α β : ℤ} (h : p.Account s t α β)
    (u : |α| ≤ p.R) (v : |β| ≤ 10*p.W) :
    slackAt p.g 0 s ≤ p.R^2 ∧ slackAt p.g p.start t ≤ p.R^2 := by
  have k := h.estimate u v
  have l := mul_le_mul_of_nonneg_left p.Rbig (show 0 ≤ p.R by have := p.Rpos; omega)
  have m := mul_le_mul_of_nonneg_left p.Rbig (show 0 ≤ p.W by have := p.wp; omega)
  have r : slackAt p.g 0 s + slackAt p.g p.start t ≤ p.R^2 := by
    linarith only [k,l,m,sq_nonneg p.W]
  have := h.left
  have := h.right
  omega

theorem heights {a : Layout} (h : p.Ranked c) (e : yAt (a.before (p.f+1)) ≤ p.R) :
    yAt (c.start a) ≤ p.R ∧ yAt (c.stop a) ≤ p.R := by
  have t := h.lt.trans h.bound
  have u := (y_mono (a.turn_before (i := c.lo) (j := p.f+1) (by omega))).trans e
  have v := (y_mono (a.before_le (i := c.hi+1) (Nat.succ_le_succ h.bound.le))).trans e
  unfold Wing.start Wing.stop
  split <;> exact ⟨by assumption,by assumption⟩

namespace Validated
variable (h : p.Validated a b p.g) (e : p.Ranked c)
include h e

theorem heightsA : yAt (c.start a) ≤ p.R ∧ yAt (c.stop a) ≤ p.R := by
  apply heights e
  change num (a.rows (p.f+1)) ≤ p.R
  rw [h.rowsA]
  have := p.rows
  have := p.rb_pos
  omega

theorem heightsB : yAt (c.start b) ≤ p.R ∧ yAt (c.stop b) ≤ p.R := by
  apply heights e
  change num (b.rows (p.f+1)) ≤ p.R
  rw [h.rowsB]
  have := p.rows
  have := p.ra_pos
  omega

theorem sum_start : c.start a + c.start b = c.start p.A₀ + c.start p.B₀ := by
  unfold Wing.start
  split
  · exact h.sum_before (Nat.succ_le_succ e.bound.le)
  · exact h.sum_turn (e.lt.trans e.bound).le

theorem sum_stop : c.stop a + c.stop b = c.stop p.A₀ + c.stop p.B₀ := by
  unfold Wing.stop
  split
  · exact h.sum_turn (e.lt.trans e.bound).le
  · exact h.sum_before (Nat.succ_le_succ e.bound.le)

theorem account_start :
    p.Account (c.start a) (c.start b) (dy (c.start a) (c.start p.A₀))
      (dx (c.start a) (c.start p.A₀)) := by
  unfold Wing.start
  split
  · exact h.after e.bound
  · exact h.at_turn (e.lt.trans e.bound).le

theorem account_stop :
    p.Account (c.stop a) (c.stop b) (dy (c.stop a) (c.stop p.A₀))
      (dx (c.stop a) (c.stop p.A₀)) := by
  unfold Wing.stop
  split
  · exact h.at_turn (e.lt.trans e.bound).le
  · exact h.after e.bound

theorem cap_start (u : Close (c.start a) (c.start p.A₀) (10*p.W)) :
    slackAt p.g 0 (c.start a) ≤ p.R^2 ∧ slackAt p.g p.start (c.start b) ≤ p.R^2 :=
  (h.account_start e).cap
    (u.row.trans (by have := p.Rbig; have := p.wp; omega)) u.col

theorem cap_stop (u : |dx (c.stop a) (c.stop p.A₀)| ≤ 2*p.W) :
    slackAt p.g 0 (c.stop a) ≤ p.R^2 ∧ slackAt p.g p.start (c.stop b) ≤ p.R^2 := by
  apply (h.account_stop e).cap _ (u.trans (by have := p.wp; omega))
  have v := (h.heightsA e).2
  have w := e.modelA.y₁.2.trans (p.top_limit e.fresh)
  have k := y_shift (c.stop a) (c.stop p.A₀)
  have q : 0 ≤ yAt (c.stop a) := num_nn _
  have t : 0 ≤ yAt (c.stop p.A₀) := num_nn _
  rw [abs_le]
  omega

end Validated
end Plan
end BDR.Lower
