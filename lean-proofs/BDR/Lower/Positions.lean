import BDR.Lower.WriteSupply

/-!
# Reading positions at cuts

A selection consists of the preceding rows and columns. The starting
abscissa is zero on A and start on B. We keep it in xAt so that the
two positions can be compared directly.
-/
namespace BDR.Lower
open Multiset

def xAt (o : ℤ) (z : Selection) := o + num z.2
def yAt (z : Selection) := num z.1
def slackAt (d o : ℤ) (z : Selection) := d + area o z

theorem area_at (o : ℤ) (z : Selection) :
    area o z = z.1.sum + z.2.sum - yAt z*xAt o z := area_eq o z

@[simp] theorem xAt_add (o : ℤ) (s t : Selection) :
    xAt o (s+t) = xAt o s + num t.2 := by simp [xAt,add_assoc]

@[simp] theorem yAt_add (s t : Selection) :
    yAt (s+t) = yAt s + num t.1 := by simp [yAt]

theorem area_row (o : ℤ) (s : Selection) (t : Bag) :
    area o (s+(t,0)) = area o s + t.sum - num t*xAt o s := by
  simp only [area_at,Prod.fst_add,Prod.snd_add,sum_add,sum_zero,yAt_add,xAt_add,num_zero]
  ring

theorem area_col (o : ℤ) (s : Selection) (t : Bag) :
    area o (s+(0,t)) = area o s + t.sum - num t*yAt s := by
  simp only [area_at,Prod.fst_add,Prod.snd_add,sum_add,sum_zero,yAt_add,xAt_add,num_zero]
  ring

theorem Link.position {o d : ℤ} {b : Point} {z : Selection} (h : Link (o,0) b z d) :
    xAt o z = b.1 ∧ yAt z = b.2 ∧ area o z = d :=
  ⟨h.col,by simpa only [yAt,zero_add] using h.row,h.score⟩

theorem sel_add (s t : Selection) : s ≤ s+t := ⟨le_add_right _ _,le_add_right _ _⟩

namespace Groups
variable (a : Layout)

theorem before_le {i j : ℕ} (e : i ≤ j) : a.before i ≤ a.before j := by
  induction j, e using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [a.a_next]; exact ih.trans (sel_add _ _)

theorem before_turn (i : ℕ) : a.before i ≤ a.turn i := by
  rw [a.turn_eq]; exact sel_add _ _

theorem turn_before {i j : ℕ} (e : i < j) : a.turn i ≤ a.before j :=
  le_trans (b := a.before (i+1)) (by rw [a.next]; exact sel_add _ _) (a.before_le e)

theorem x_turn (o : ℤ) (i : ℕ) : xAt o (a.turn i) = xAt o (a.before i) := rfl
theorem y_turn (i : ℕ) : yAt (a.turn i) = yAt (a.before i) + num (a.X i) := num_add _ _

theorem x_next (o : ℤ) (i : ℕ) :
    xAt o (a.before (i+1)) = xAt o (a.turn i) + num (a.Y i) := by
  rw [a.next,xAt_add]

theorem y_next (i : ℕ) : yAt (a.before (i+1)) = yAt (a.turn i) + num (a.P i) := by
  rw [a.next,yAt_add]

end Groups

namespace Plan
variable (p : Plan) {i : ℕ}

def A₀ := p.pathA p.reference
def B₀ := p.pathB p.reference

theorem a_link (hi : i ≤ p.f+1) :
    Link (0,0) (p.posA i) (p.A₀.before i) (p.gainA p.reference i) := by
  have h := (p.tourA p.ref_size).prefix_link hi
  rw [p.posA_zero] at h
  exact h

theorem b_link (hi : i ≤ p.f) :
    Link (p.start,0) (p.posB i) (p.B₀.turn i) (p.gainB p.reference i) :=
  (p.tourB p.ref_size).prefix_link hi

theorem a_before (hi : i ≤ p.f) :
    xAt 0 (p.A₀.before i) = p.left i ∧
    yAt (p.A₀.before i) = p.bottom i-p.V i := by
  have h := (p.a_link (Nat.le_succ_of_le hi)).position
  rw [posA,if_pos hi] at h
  exact ⟨h.1,h.2.1⟩

theorem a_turn (hi : i ≤ p.f) :
    xAt 0 (p.A₀.turn i) = p.left i ∧ yAt (p.A₀.turn i) = p.top i := by
  refine ⟨(p.a_before hi).1,?_⟩
  have a := (p.a_link (Nat.le_succ_of_le hi)).join (p.atA p.ref_size hi).link
  exact a.position.2.1

theorem b_turn (hp : 0 < i) (hi : i ≤ p.f) :
    xAt p.start (p.B₀.turn i) = p.right i ∧ yAt (p.B₀.turn i) = p.low i := by
  have h := (p.b_link hi).position
  rw [posB,if_neg hp.ne'] at h
  exact ⟨h.1,h.2.1⟩

theorem b_before (hi : i < p.f) :
    xAt p.start (p.B₀.before (i+1)) = p.right (i+1) ∧
    yAt (p.B₀.before (i+1)) = p.bottom i := by
  refine ⟨(p.b_turn (Nat.succ_pos _) hi).1,?_⟩
  have a := (p.b_link hi.le).join (p.gap_b (v := p.reference) hi).link
  rw [Groups.next]
  exact a.position.2.1

theorem a_after (hi : i < p.f) :
    xAt 0 (p.A₀.before (i+1)) = p.left (i+1) ∧
    yAt (p.A₀.before (i+1)) = p.top i+p.g := by
  simpa only [bottom_next,add_sub_cancel_right] using p.a_before (i := i+1) hi

end Plan
end BDR.Lower
