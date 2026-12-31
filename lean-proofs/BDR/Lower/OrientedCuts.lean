import BDR.Lower.Wings

/-!
# Counting from either end

The following are direct consequences of the cut inequalities.
In particular the difference of the two slacks gives the same
identity as counting entries of the intervening rectangle by its
rows and by its columns.
-/
namespace BDR.Lower
open Multiset

namespace Wing
variable (c : Wing)

def debit (v : ℤ) (r : Bag) := c.η * (num r*v-r.sum)
def credit (u : ℤ) (s : Bag) := c.η * (s.sum-num s*u)

theorem debit_add (v : ℤ) (s t : Bag) :
    c.debit v (s+t) = c.debit v s + c.debit v t := by
  simp only [debit,num_add,sum_add]; ring
theorem credit_add (u : ℤ) (s t : Bag) :
    c.credit u (s+t) = c.credit u s + c.credit u t := by
  simp only [credit,num_add,sum_add]; ring

theorem debit_ge {r : Bag} {v m : ℤ} (h : ∀ x ∈ r, m ≤ c.η*(v-x)) :
    num r*m ≤ c.debit v r := by
  unfold debit
  rcases c.sign with e|e
  · have k : r.sum ≤ num r * (v-m) := mass_le fun x hx => by
      have u := h x hx; rw [e] at u; omega
    rw [e]
    linarith only [k]
  · have k : num r * (v+m) ≤ r.sum := le_mass fun x hx => by
      have u := h x hx; rw [e] at u; omega
    rw [e]
    linarith only [k]

theorem credit_ge {r : Bag} {u m : ℤ} (h : ∀ x ∈ r, m ≤ c.η*(x-u)) :
    num r*m ≤ c.credit u r := by
  unfold credit
  rcases c.sign with e|e
  · have k : num r * (u+m) ≤ r.sum := le_mass fun x hx => by
      have v := h x hx; rw [e] at v; omega
    rw [e]
    linarith only [k]
  · have k : r.sum ≤ num r * (u-m) := mass_le fun x hx => by
      have v := h x hx; rw [e] at v; omega
    rw [e]
    linarith only [k]

theorem credit_le {r : Bag} {u m : ℤ} (h : ∀ x ∈ r, c.η*(x-u) ≤ m) :
    c.credit u r ≤ num r*m := by
  have a := c.debit_ge (r := r) (v := u) (m := -m) (fun x hx => by
    linarith only [h x hx])
  unfold debit at a
  unfold credit
  linarith only [a]

theorem pay_shift {a : Layout} (h : c.lo < c.hi) (v : Bag) :
    c.credit (yAt (c.start a)) v =
      c.credit (yAt (c.stop a)) v + num v*num (c.body a).1 := by
  rw [← c.y_change h]
  unfold credit
  ring

theorem balance (a : Layout) (d o : ℤ) (h : c.lo < c.hi) :
    c.debit (xAt o (c.stop a)) (c.body a).1 =
      c.credit (yAt (c.start a)) (c.body a).2 +
      slackAt d o (c.start a) - slackAt d o (c.stop a) := by
  have e : a.before (c.hi+1) = a.turn c.lo+c.body a := a.between (by omega)
  unfold start stop debit credit η slackAt
  split <;> simp only [e,area_at,xAt_add,yAt_add,Prod.fst_add,Prod.snd_add,sum_add] <;> ring

end Wing

variable {c : Wing} {a : Layout} {o d : ℤ} {s : Bag}

theorem Window.start_cost
    (h : Window d o (a.turn c.lo) (a.before (c.hi+1)) (c.body a))
    (l : s ≤ (c.body a).2) :
    -c.credit (yAt (c.start a)) s ≤ slackAt d o (c.start a) := by
  unfold Wing.credit Wing.start Wing.η
  split
  · linarith only [h.take_col l]
  · linarith only [h.add_col l]

theorem Window.end_cost
    (h : Window d o (a.turn c.lo) (a.before (c.hi+1)) (c.body a))
    (l : s ≤ (c.body a).2) :
    c.credit (yAt (c.stop a)) s ≤ slackAt d o (c.stop a) := by
  unfold Wing.credit Wing.stop Wing.η
  split
  · linarith only [h.add_col l]
  · linarith only [h.take_col l]

end BDR.Lower
