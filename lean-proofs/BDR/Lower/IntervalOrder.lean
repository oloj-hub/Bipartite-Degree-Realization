import BDR.Lower.Frequent

/-!
# Identifying the two intervals

Four frequent heights mark two disjoint intervals. There are exactly
as many probes as are needed to span the intervals, so only their
order remains to be determined.
-/
namespace BDR.Lower
open Multiset

def covered (a b c d x : ℤ) := (a ≤ x ∧ x ≤ b) ∨ (c ≤ x ∧ x ≤ d)

theorem endpoints {a b c d u v g : ℤ} (gap : 2*g < v-u-g)
    (r : a ≤ b) (s : c ≤ d) (n : (b-a)+(d-c) = 2*g)
    (h₁ : covered a b c d u) (h₂ : covered a b c d (u+g))
    (h₃ : covered a b c d v) (h₄ : covered a b c d (v+g)) :
    (a = v ∧ b = v+g) ∨ (a = u ∧ b = u+g) := by
  unfold covered at *
  omega

theorem y_total {s t r q : Selection} (e : s+t = r+q) :
    yAt s + yAt t = yAt r + yAt q := by
  have v := congrArg yAt e
  rw [yAt_add,yAt_add] at v
  exact v

namespace Plan
variable (p : Plan)

theorem high_pair {i : ℕ} (hi : i < p.f) : p.across i (p.top i) ≤ p.A₀.Y i := by
  simp only [A₀,pathA,gapA,if_pos hi]
  exact le_add_left _ _

theorem low_pair {i : ℕ} (hp : 0 < i) (hi : i < p.f) :
    p.across i (p.low i) ≤ p.B₀.Y i := by
  simp only [B₀,pathB,gapB,if_pos (And.intro hp hi)]
  exact le_add_left _ _

namespace Validated
variable {p : Plan} {a b : Layout} (h : p.Validated a b p.g) (r : p.Rough a)
include h r

theorem covers_pair {i : ℕ} (hi : i < p.f) {y : ℤ}
    (e : p.across i y ≤ p.A₀.Y i+p.B₀.Y i) :
    covered (yAt (a.turn i)) (yAt (a.before (i+1)))
      (yAt (b.turn i)) (yAt (b.before (i+1))) y ∧
    covered (yAt (a.turn i)) (yAt (a.before (i+1)))
      (yAt (b.turn i)) (yAt (b.before (i+1))) (y+p.g) :=
  ⟨h.col_interval r hi (p.long i).2 ((le_add_right _ _).trans e),
   h.col_interval r hi (p.long i).1 ((le_add_left _ _).trans e)⟩

theorem shape {i : ℕ} (hp : 0 < i) (hi : i < p.f) :
    (yAt (a.turn i) = p.top i ∧ yAt (a.before (i+1)) = p.top i+p.g) ∨
    (yAt (a.turn i) = p.low i ∧ yAt (a.before (i+1)) = p.low i+p.g) := by
  have u := h.covers_pair r hi ((p.low_pair hp hi).trans (le_add_left _ _))
  have v := h.covers_pair r hi ((p.high_pair hi).trans (le_add_right _ _))
  have l := y_total (h.sum_turn hi.le)
  have m := y_total (h.sum_before (i := i+1) (Nat.succ_le_succ hi.le))
  rw [(p.a_turn hi.le).2,(p.b_turn hp hi.le).2] at l
  rw [(p.a_after hi).2,(p.b_before hi).2] at m
  apply endpoints _ _ _ _ u.1 u.2 v.1 v.2
  · rw [top,low]
    have := p.sizes
    have := p.gp
    omega
  · rw [a.y_next]
    exact le_add_of_nonneg_right (num_nn _)
  · rw [b.y_next]
    exact le_add_of_nonneg_right (num_nn _)
  · rw [low] at l
    omega

theorem base_height : dy (a.before 1) (p.A₀.before 1) = 0 := by
  have hi : 0 < p.f := by have := p.many; omega
  have v := (h.covers_pair r hi ((p.high_pair hi).trans (le_add_right _ _))).2
  unfold covered at v
  have l := y_total (h.sum_before (i := 1) (by omega))
  rw [(p.a_after hi).2,(p.b_before hi).2,p.bottom_zero] at l
  have j := y_shift (a.before 1) (p.A₀.before 1)
  rw [(p.a_after hi).2] at j
  have u : yAt (a.before 1) ≥ p.top 0 := by
    rw [a.y_next,h.init_eq.1,(p.a_turn hi.le).2]
    exact le_add_of_nonneg_right (num_nn _)
  have k : 0 ≤ yAt (b.before 1) := num_nn _
  have t : 0 < p.top 0 := by rw [top]; have := p.sizes; have := p.gp; rw [bottom_zero]; omega
  change (yAt (a.turn 0) ≤ _ ∧ _ ≤ yAt (a.before 1)) ∨
    (yAt (b.turn 0) ≤ _ ∧ _ ≤ yAt (b.before 1)) at v
  omega

theorem ordered_height {i : ℕ} (hp : 0 < i) (hi : i < p.f)
    (x : dx (a.turn i) (p.A₀.turn i) = 0) :
    dy (a.turn i) (p.A₀.turn i) = 0 ∧ dy (a.before (i+1)) (p.A₀.before (i+1)) = 0 := by
  have a₁ := y_shift (a.turn i) (p.A₀.turn i)
  have a₂ := y_shift (a.before (i+1)) (p.A₀.before (i+1))
  rw [(p.a_turn hi.le).2] at a₁
  rw [(p.a_after hi).2] at a₂
  rcases h.shape r hp hi with z|z
  · omega
  · have j := (h.at_turn hi.le).no_row_swap x
    rw [top] at a₁
    rw [low] at z
    omega

theorem ordered_width {i : ℕ} (hi : i < p.f)
    (y : dy (a.before (i+1)) (p.A₀.before (i+1)) = 0) :
    dx (a.before (i+1)) (p.A₀.before (i+1)) = 0 := by
  rcases Nat.eq_or_lt_of_le (show i+1 ≤ p.f from hi) with e|e
  · rw [e]
    exact h.final_turn.1
  have u := h.row_point r e ((p.many_left _).trans (le_add_right _ _))
  have v := h.row_point r e ((p.many_right (i := i+1) (Nat.succ_pos i)).trans (le_add_left _ _))
  have w := x_shift 0 (a.before (i+1)) (p.A₀.before (i+1))
  rw [(p.a_after hi).1] at w
  have d := (h.after hi).no_column_swap y
  rw [right] at v
  have := p.coarse.2.1
  omega

end Validated
end Plan
end BDR.Lower
