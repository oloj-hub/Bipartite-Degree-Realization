import BDR.Lower.IntervalOrder

/-!
# Exact counts

Start at X 0. The correct column count at X i fixes the row counts
across Y i. Those in turn fix the column count at X (i+1).
-/
namespace BDR.Lower

structure Fixed (s r : Selection) : Prop where
  col : dx s r = 0
  row : dy s r = 0

theorem Fixed.other {s t r q : Selection} (h : Fixed s r) (e : s+t = r+q) :
    Fixed t q := by
  constructor
  · rw [(opposite e).1,h.col,neg_zero]
  · rw [(opposite e).2,h.row,neg_zero]

theorem Fixed.x {s r : Selection} (h : Fixed s r) (o : ℤ) : xAt o s = xAt o r := by
  rw [x_shift o s r,h.col,add_zero]

theorem Fixed.y {s r : Selection} (h : Fixed s r) : yAt s = yAt r := by
  rw [y_shift s r,h.row,add_zero]

namespace Plan

structure ExactCounts (p : Plan) (a : Layout) : Prop where
  before : ∀ i ≤ p.f+1, Fixed (a.before i) (p.A₀.before i)
  turn : ∀ i ≤ p.f, Fixed (a.turn i) (p.A₀.turn i)

namespace Validated
variable {p : Plan} {a b : Layout} (h : p.Validated a b p.g) (r : p.Rough a)
include h r

theorem exact_before (i : ℕ) (hi : i ≤ p.f+1) : Fixed (a.before i) (p.A₀.before i) := by
  induction i with
  | zero => simp only [Groups.before_zero]; exact ⟨sub_self _,sub_self _⟩
  | succ i ih =>
    rcases (Nat.le_of_succ_le_succ hi).eq_or_lt with e|e
    · subst i
      have w := (p.wholeA p.ref_size).position
      have v : num (p.A₀.before (p.f+1)).2 = p.m := by
        have t : xAt 0 (p.A₀.before (p.f+1)) = p.m := w.1
        rwa [xAt,zero_add] at t
      exact ⟨sub_eq_zero.mpr (h.colsA.trans v.symm),
        sub_eq_zero.mpr (h.rowsA.trans w.2.1.symm)⟩
    have u : dy (a.before (i+1)) (p.A₀.before (i+1)) = 0 := by
      rcases Nat.eq_zero_or_pos i with rfl|j
      · exact h.base_height r
      · exact (h.ordered_height r j e (ih (by omega)).col).2
    exact ⟨h.ordered_width r e u,u⟩

theorem exact_counts : p.ExactCounts a := by
  refine ⟨h.exact_before r,?_⟩
  intro i hi
  rcases hi.eq_or_lt with e|e
  · subst i
    exact ⟨h.final_turn.1,h.final_turn.2⟩
  have x := (h.exact_before r i (by omega)).col
  refine ⟨x,?_⟩
  rcases Nat.eq_zero_or_pos i with rfl|j
  · rw [h.init_eq.1,dy,sub_self]
  · exact (h.ordered_height r j e x).1

end Validated

namespace ExactCounts
variable {p : Plan} {a : Layout} (e : p.ExactCounts a)
include e

theorem rows {i : ℕ} (hi : i ≤ p.f) : num (a.X i) = num (p.A₀.X i) := by
  have m := (e.turn i hi).y
  rw [Groups.y_turn,Groups.y_turn,(e.before i (Nat.le_succ_of_le hi)).y] at m
  exact add_left_cancel m

theorem cols {i : ℕ} (hi : i ≤ p.f) : num (a.Y i) = num (p.A₀.Y i) := by
  have m := (e.before (i+1) (Nat.succ_le_succ hi)).x 0
  rw [Groups.x_next,Groups.x_next,(e.turn i hi).x 0] at m
  exact add_left_cancel m

theorem probes {i : ℕ} (hi : i ≤ p.f) : num (a.P i) = num (p.A₀.P i) := by
  have m := (e.before (i+1) (Nat.succ_le_succ hi)).y
  rw [Groups.y_next,Groups.y_next,(e.turn i hi).y] at m
  exact add_left_cancel m

end ExactCounts

theorem Validated.same_probes {p : Plan} {a b : Layout} (h : p.Validated a b p.g)
    (e : p.ExactCounts a) {i : ℕ} (hi : i ≤ p.f) :
    a.P i = p.A₀.P i ∧ b.P i = p.B₀.P i := by
  have t := h.sum_P hi
  have n := e.probes hi
  suffices u : a.P i = p.A₀.P i from ⟨u,add_left_cancel (u ▸ t : p.A₀.P i+b.P i = _)⟩
  rcases hi.eq_or_lt with rfl|v
  · rw [h.final_probe.1]
    simp [A₀,pathA]
  have g : 0 ≤ p.g := by have := p.gp; omega
  have r : p.A₀.P i = copies p.g (p.probe i) := by simp only [A₀,pathA,if_pos v,probes]
  rw [r] at t n ⊢
  rw [num_copies g] at n
  have k : ∃ m : ℤ, 0 ≤ m ∧ p.B₀.P i = copies m (p.probe i) := by
    rcases Nat.eq_zero_or_pos i with rfl|j
    · exact ⟨0,le_rfl,by simp [B₀,pathB,copies]⟩
    · exact ⟨p.g,g,by simp only [B₀,pathB,if_pos (And.intro j v),probes]⟩
  obtain ⟨m,hm,u⟩ := k
  rw [u,← copies_add g hm] at t
  obtain ⟨k,_,hk,_,_,z,_⟩ := divideCopies (add_nonneg g hm) t
  rw [z,num_copies hk] at n
  rw [z,n]

end Plan
end BDR.Lower
