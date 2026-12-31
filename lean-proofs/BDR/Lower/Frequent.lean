import BDR.Lower.Estimates

/-! # A frequent coordinate must fall in one of its two intervals -/
namespace BDR.Lower
open Multiset

theorem outside {i j k d e n : ℤ} (a : 0 ≤ d) (b : 0 ≤ e) (hn : 0 ≤ n)
    (l : n*i-n*k ≤ d) (r : n*k-n*j ≤ e) (h : ¬ (i ≤ k ∧ k ≤ j)) : n ≤ d+e := by
  rcases lt_or_ge k i with u|u
  · linarith only [l,b, mul_le_mul_of_nonneg_left (show k+1 ≤ i by omega) hn]
  · linarith only [r,a, mul_le_mul_of_nonneg_left (show j+1 ≤ k by omega) hn]

theorem frequent {x y : Bag} {c n d e : ℤ} {P Q : Prop}
    (hn : 0 ≤ n) (h : copies n c ≤ x+y)
    (a : ∀ u, 0 ≤ u → copies u c ≤ x → ¬ P → u ≤ d)
    (b : ∀ u, 0 ≤ u → copies u c ≤ y → ¬ Q → u ≤ e)
    (k : d+e < n) : P ∨ Q := by
  by_contra w
  obtain ⟨s,t,hs,ht,u⟩ := parts h
  obtain ⟨i,j,hi,hj,v,rfl,rfl⟩ := divideCopies hn u.symm
  have := a i hi hs (fun m => w (.inl m))
  have := b j hj ht (fun m => w (.inr m))
  omega

namespace Window
variable {s t z : Selection} {o d c : ℤ} (h : Window d o s t z)
include h

theorem absent_row (n : ℤ) (hn : 0 ≤ n) (a : copies n c ≤ z.1)
    (k : ¬ (xAt o s ≤ c ∧ c ≤ xAt o t)) :
    n ≤ slackAt d o s + slackAt d o t := by
  have l := h.add_row a
  have r := h.take_row a
  rw [num_copies hn,mass_copies hn] at l r
  exact outside h.first h.last hn l r k

theorem absent_col (n : ℤ) (hn : 0 ≤ n) (a : copies n c ≤ z.2)
    (k : ¬ (yAt s ≤ c ∧ c ≤ yAt t)) :
    n ≤ slackAt d o s + slackAt d o t := by
  have l := h.add_col a
  have r := h.take_col a
  rw [num_copies hn,mass_copies hn] at l r
  exact outside h.first h.last hn l r k

end Window

namespace Plan
variable (p : Plan)

theorem many_left (i : ℕ) :
    copies (p.V i) (p.left i) ≤ p.A₀.X i := by
  have u := p.height
  have := p.sizes
  simp only [A₀,pathA,rowBlock,Guard.withEnds,shift_add,shift_copies,add_zero]
  rw [copies_add (p.Vbound i).1 (show 0 ≤ p.half by omega)]
  exact ((le_add_right _ _).trans (le_add_right _ _)).trans (le_add_right _ _)

theorem many_right {i : ℕ} (hi : 0 < i) :
    copies (p.V i) (p.right i) ≤ p.B₀.X i := by
  simp only [B₀,pathB,if_pos hi,rowBlock,Guard.withEnds,shift_add,shift_copies]
  rw [copies_add p.space.1 (p.Vbound i).1]
  exact (le_add_left _ _).trans (le_add_left _ _)

theorem frequent_V {i : ℕ} (hp : 0 < i) (hi : i < p.f) :
    2000*p.W^2 < p.V i := by
  rw [p.Vinner hp hi]
  have := p.Mbig.trans (p.Mbound i).1
  nlinarith only [this,p.wp]

theorem frequent_K : 2000*p.W^2 < p.S := by nlinarith only [p.S_huge,p.wp]

namespace Validated
variable {p : Plan} {a b : Layout} (h : p.Validated a b p.g) (r : p.Rough a)
include h r

theorem row_point {i : ℕ} (hi : i+1 < p.f) {c : ℤ}
    (e : copies (p.V (i+1)) c ≤ p.A₀.X (i+1)+p.B₀.X (i+1)) :
    xAt 0 (a.before (i+1)) = c ∨ xAt p.start (b.before (i+1)) = c := by
  rw [← h.sum_X hi.le] at e
  have f := frequent (p.Vbound _).1 e ((h.rowA hi.le).absent_row (c := c))
    ((h.rowB hi.le).absent_row (c := c)) (by
      have := h.turn_bound r hi
      have := h.after_bound r (Nat.lt_of_succ_lt hi)
      have := p.frequent_V (i := i+1) (Nat.succ_pos _) hi
      omega)
  rw [a.x_turn,b.x_turn] at f
  omega

theorem col_interval {i : ℕ} (hi : i < p.f) {c n : ℤ} (v : p.S ≤ n)
    (e : copies n c ≤ p.A₀.Y i + p.B₀.Y i) :
    (yAt (a.turn i) ≤ c ∧ c ≤ yAt (a.before (i+1))) ∨
    (yAt (b.turn i) ≤ c ∧ c ≤ yAt (b.before (i+1))) := by
  rw [← h.sum_Y hi.le] at e
  exact frequent (p.Sp.le.trans v) e ((h.colA hi.le).absent_col (c := c))
    ((h.colB hi.le).absent_col (c := c)) (by
      have := h.turn_bound r hi
      have := h.after_bound r hi
      have := p.frequent_K
      omega)

end Validated
end Plan
end BDR.Lower
