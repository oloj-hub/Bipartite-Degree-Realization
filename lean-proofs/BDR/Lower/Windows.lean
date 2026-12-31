import BDR.Lower.Accounts

/-!
# Moving occurrences across a cut

A window records two nested cuts and the occurrences between them.
Adding any submultiset to the first cut, or removing it from the
last, gives another valid cut. We will use both directions.
-/
namespace BDR.Lower
open Multiset

structure Window (d o : ℤ) (s t z : Selection) : Prop where
  step : t = s+z
  cut : ∀ r ≤ t, 0 ≤ slackAt d o r

namespace Window
variable {d o : ℤ} {s t z : Selection} {u : Bag} (h : Window d o s t z)
include h

theorem first : 0 ≤ slackAt d o s := h.cut _ ((sel_add _ _).trans_eq h.step.symm)
theorem last : 0 ≤ slackAt d o t := h.cut _ le_rfl

theorem add_row (e : u ≤ z.1) :
    num u * xAt o s - u.sum ≤ slackAt d o s := by
  have a := h.cut (s+(u,0)) (by
    rw [h.step]
    exact ⟨add_le_add le_rfl e,add_le_add le_rfl (zero_le _)⟩)
  rw [slackAt,area_row] at a
  rw [slackAt]
  omega

theorem add_col (e : u ≤ z.2) :
    num u * yAt s - u.sum ≤ slackAt d o s := by
  have a := h.cut (s+(0,u)) (by
    rw [h.step]
    exact ⟨add_le_add le_rfl (zero_le _),add_le_add le_rfl e⟩)
  rw [slackAt,area_col] at a
  rw [slackAt]
  omega

theorem take_row (e : u ≤ z.1) :
    u.sum - num u * xAt o t ≤ slackAt d o t := by
  have v : u ≤ t.1 := e.trans (by rw [h.step]; exact le_add_left _ _)
  obtain ⟨w,hw⟩ := Multiset.le_iff_exists_add.mp v
  have eq : t = (w,t.2)+(u,0) := Prod.ext (hw.trans (add_comm _ _)) (add_zero _).symm
  have a := h.cut (w,t.2) ((sel_add _ _).trans_eq eq.symm)
  rw [eq,slackAt,area_row,xAt_add]
  rw [slackAt] at a
  simp only [num_zero,add_zero]
  omega

theorem take_col (e : u ≤ z.2) :
    u.sum - num u * yAt t ≤ slackAt d o t := by
  have v : u ≤ t.2 := e.trans (by rw [h.step]; exact le_add_left _ _)
  obtain ⟨w,hw⟩ := Multiset.le_iff_exists_add.mp v
  have eq : t = (t.1,w)+(0,u) := Prod.ext (add_zero _).symm (hw.trans (add_comm _ _))
  have a := h.cut (t.1,w) ((sel_add _ _).trans_eq eq.symm)
  rw [eq,slackAt,area_col,yAt_add]
  rw [slackAt] at a
  simp only [num_zero,add_zero]
  omega

end Window

namespace Plan.Validated
variable {p : Plan} {a b : Layout} {i : ℕ} (h : p.Validated a b p.g)
include h

theorem rowA (hi : i ≤ p.f) :
    Window p.g 0 (a.before i) (a.turn i) (a.X i,0) :=
  ⟨a.turn_eq i,fun _ e => h.A.cut (e.trans (a.turn_before (Nat.lt_succ_of_le hi)))⟩

theorem rowB (hi : i ≤ p.f) :
    Window p.g p.start (b.before i) (b.turn i) (b.X i,0) :=
  ⟨b.turn_eq i,fun _ e => h.B.cut (e.trans (b.turn_before (Nat.lt_succ_of_le hi)))⟩

theorem colA (hi : i ≤ p.f) :
    Window p.g 0 (a.turn i) (a.before (i+1)) (a.P i,a.Y i) :=
  ⟨a.next i,fun _ e => h.A.cut (e.trans (a.before_le (Nat.succ_le_succ hi)))⟩

theorem colB (hi : i ≤ p.f) :
    Window p.g p.start (b.turn i) (b.before (i+1)) (b.P i,b.Y i) :=
  ⟨b.next i,fun _ e => h.B.cut (e.trans (b.before_le (Nat.succ_le_succ hi)))⟩

end Plan.Validated
end BDR.Lower
