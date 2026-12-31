import BDR.Lower.ReferenceCuts

/-!
# Adding the two cut inequalities

Redistributing occurrences does not change the sum of selected
coordinates. Only the two products of the counts can change. This is
why we can control both slacks before identifying the split.
-/
namespace BDR.Lower
open Multiset

def dx (s r : Selection) := num s.2 - num r.2
def dy (s r : Selection) := num s.1 - num r.1

theorem x_shift (o : ℤ) (s r : Selection) : xAt o s = xAt o r + dx s r := by
  rw [xAt,xAt,dx]; omega
theorem y_shift (s r : Selection) : yAt s = yAt r + dy s r := by
  rw [yAt,yAt,dy]; omega

theorem opposite {s t r q : Selection} (e : s+t = r+q) :
    dx t q = -dx s r ∧ dy t q = -dy s r := by
  have a := congrArg (fun z => num z.1) e
  have b := congrArg (fun z => num z.2) e
  simp only [Prod.fst_add,Prod.snd_add,num_add] at a b
  unfold dx dy
  omega

theorem pool_area {s t r q : Selection} (e : s+t = r+q) (o : ℤ) :
    area 0 s + area o t = area 0 r + area o q +
      (xAt o q - xAt 0 r) * dy s r + (yAt q - yAt r) * dx s r -
        2 * dy s r * dx s r := by
  have a := congrArg (fun z => z.1.sum) e
  have b := congrArg (fun z => z.2.sum) e
  simp only [Prod.fst_add,Prod.snd_add,sum_add] at a b
  simp only [area_at]
  rw [x_shift 0 s r,y_shift s r,x_shift o t q,y_shift t q,
    (opposite e).1,(opposite e).2]
  linarith only [a,b]

namespace Plan
variable (p : Plan)

structure Account (s t : Selection) (α β : ℤ) : Prop where
  left : 0 ≤ slackAt p.g 0 s
  right : 0 ≤ slackAt p.g p.start t
  limit : slackAt p.g 0 s + slackAt p.g p.start t ≤
    p.T*p.w + (2*p.g+2*p.budget) + p.w*α - (p.T+p.g)*β - 2*α*β

theorem account {s t r q : Selection} (e : s+t = r+q)
    (a : 0 ≤ slackAt p.g 0 s) (b : 0 ≤ slackAt p.g p.start t)
    (x : xAt p.start q - xAt 0 r = p.w ∨ dy s r = 0)
    (y : yAt q - yAt r = -(p.T+p.g))
    (c : area 0 r + area p.start q ≤ p.T*p.w + 2*p.budget) :
    p.Account s t (dy s r) (dx s r) := by
  have w : (xAt p.start q - xAt 0 r) * dy s r = p.w * dy s r := by
    rcases x with h|h <;> simp [h]
  refine ⟨a,b,?_⟩
  have z := pool_area e p.start
  rw [w,y] at z
  unfold slackAt
  linarith only [z,c]

namespace Validated
variable {p : Plan} {a b : Layout} (h : p.Validated a b p.g)
include h

theorem sum_X {i : ℕ} (hi : i ≤ p.f) :
    a.X i+b.X i = p.A₀.X i+p.B₀.X i := by
  have e := (h.allot.X i (Nat.lt_succ_of_le hi)).total
  change _ = p.supplyA.useAll.X i+p.supplyB.useAll.X i at e
  rw [p.supplyA_eq,p.supplyB_eq] at e
  exact e

theorem sum_Y {i : ℕ} (hi : i ≤ p.f) :
    a.Y i+b.Y i = p.A₀.Y i+p.B₀.Y i := by
  have e := (h.allot.Y i (Nat.lt_succ_of_le hi)).total
  change _ = p.supplyA.useAll.Y i+p.supplyB.useAll.Y i at e
  rw [p.supplyA_eq,p.supplyB_eq] at e
  exact e

theorem sum_P {i : ℕ} (hi : i ≤ p.f) :
    a.P i+b.P i = p.A₀.P i+p.B₀.P i := by
  have e := (h.allot.P i (Nat.lt_succ_of_le hi)).total
  change _ = p.supplyA.useAll.P i+p.supplyB.useAll.P i at e
  rw [p.supplyA_eq,p.supplyB_eq] at e
  exact e

theorem sum_before {i : ℕ} (hi : i ≤ p.f+1) :
    a.before i + b.before i = p.A₀.before i + p.B₀.before i := by
  have e := (h.allot.rows hi).total
  have f := (h.allot.cols hi).total
  rw [Groups.rows_all,Groups.rows_all,p.supplyA_eq,p.supplyB_eq] at e
  rw [Groups.cols_all,Groups.cols_all,p.supplyA_eq,p.supplyB_eq] at f
  exact Prod.ext e f

theorem sum_turn {i : ℕ} (hi : i ≤ p.f) :
    a.turn i + b.turn i = p.A₀.turn i + p.B₀.turn i := by
  simp only [Groups.turn_eq]
  rw [add_add_add_comm,h.sum_before (Nat.le_succ_of_le hi),add_add_add_comm (p.A₀.before i) (p.A₀.X i,(0 : Bag))]
  have eq : (a.X i, (0 : Bag)) + (b.X i,0) = (p.A₀.X i,0) + (p.B₀.X i,0) :=
    Prod.ext (h.sum_X hi) rfl
  rw [eq]

theorem after {i : ℕ} (hi : i < p.f) :
    p.Account (a.before (i+1)) (b.before (i+1))
      (dy (a.before (i+1)) (p.A₀.before (i+1))) (dx (a.before (i+1)) (p.A₀.before (i+1))) := by
  have u := Nat.succ_le_succ hi.le
  apply p.account (h.sum_before u) (h.A.cut (a.before_le u)) (h.B.cut (b.before_le u))
  · left
    rw [(p.b_before hi).1,(p.a_after hi).1,right,add_sub_cancel_left]
  · rw [(p.b_before hi).2,(p.a_after hi).2,top]
    ring
  · rw [p.a_defect u]
    linarith only [(abs_le.mp (p.gainA_bound u)).2,p.b_split hi]

theorem turn {i : ℕ} (hp : 0 < i) (hi : i ≤ p.f) :
    p.Account (a.turn i) (b.turn i)
      (dy (a.turn i) (p.A₀.turn i)) (dx (a.turn i) (p.A₀.turn i)) := by
  have u := Nat.lt_succ_of_le hi
  apply p.account (h.sum_turn hi) (h.A.cut (a.turn_before u)) (h.B.cut (b.turn_before u))
  · left
    rw [(p.b_turn hp hi).1,(p.a_turn hi).1,right,add_sub_cancel_left]
  · rw [(p.b_turn hp hi).2,(p.a_turn hi).2,low,top]
    ring
  · rw [p.b_defect hi]
    linarith only [(abs_le.mp (p.gainB_bound hi)).2,p.a_split hi]

end Validated
end Plan
end BDR.Lower
