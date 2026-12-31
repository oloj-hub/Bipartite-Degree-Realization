import BDR.Lower.OutsideGroups

/-!
# Two consequences of pooling

Small errors in the counts give a quadratic bound on the slacks.
When one count is correct, the stronger signed estimate rules out
an interchange of the two values of the other count.
-/
namespace BDR.Lower

structure Close (s r : Selection) (n : ℤ) : Prop where
  row : |dy s r| ≤ n
  col : |dx s r| ≤ n

theorem Close.mono {s r : Selection} {m n : ℤ} (h : Close s r m) (l : m ≤ n) :
    Close s r n := ⟨h.row.trans l,h.col.trans l⟩

theorem Close.other {s t r q : Selection} {n : ℤ} (h : Close s r n) (e : s+t = r+q) :
    Close t q n := by
  constructor
  · rw [(opposite e).2,abs_neg]; exact h.row
  · rw [(opposite e).1,abs_neg]; exact h.col

namespace Plan

structure Rough (p : Plan) (a : Layout) : Prop where
  turn : ∀ i < p.f, Close (a.turn i) (p.A₀.turn i) (20*p.W)
  after : ∀ i < p.f, Close (a.before (i+1)) (p.A₀.before (i+1)) (20*p.W)

namespace Account
variable {p : Plan} {s t : Selection} {α β : ℤ} (h : p.Account s t α β)
include h

theorem no_column_swap (a : α = 0) : β ≠ p.w := by
  intro b
  have k := h.limit
  rw [a,b] at k
  linarith only [k,h.left,h.right,p.tolerance]

theorem no_row_swap (b : β = 0) : α ≠ -(p.T+p.g) := by
  intro a
  have k := h.limit
  rw [a,b] at k
  linarith only [k,h.left,h.right,p.tolerance]

theorem estimate {A B : ℤ} (r : |α| ≤ A) (c : |β| ≤ B) :
    slackAt p.g 0 s + slackAt p.g p.start t ≤
      p.W^2+p.W*A+p.W*B+2*A*B := by
  have f := p.coarse
  have a := f.2.1
  have b := f.2.2.1
  have d := f.2.2.2.1
  have e : 0 ≤ p.W := a.le.trans b
  have y : 0 ≤ p.T+p.g := by have := p.sizes; have := p.gp; omega
  have k := mul_le_mul d b a.le e
  have v := mul_le_mul b r (abs_nonneg _) e
  have u := mul_le_mul d c (abs_nonneg _) e
  have z := mul_le_mul r c (abs_nonneg _) ((abs_nonneg _).trans r)
  have ab : -(α*β) ≤ |α| * |β| := by rw [← abs_mul]; exact neg_le_abs _
  linarith only [h.limit,p.tolerance,k,v,u,z,ab,
    mul_le_mul_of_nonneg_left (le_abs_self α) a.le,
    mul_le_mul_of_nonneg_left (neg_le_abs β) y]

omit h in
theorem bounded {r : Selection} (u : p.Account s t (dy s r) (dx s r))
    (c : Close s r (20*p.W)) :
    slackAt p.g 0 s + slackAt p.g p.start t ≤ 1000*p.W^2 := by
  linarith only [u.estimate c.row c.col,sq_nonneg p.W]

end Account

namespace Validated
variable {p : Plan} {a b : Layout} (h : p.Validated a b p.g)
include h

theorem at_turn {i : ℕ} (hi : i ≤ p.f) :
    p.Account (a.turn i) (b.turn i)
      (dy (a.turn i) (p.A₀.turn i)) (dx (a.turn i) (p.A₀.turn i)) := by
  rcases Nat.eq_zero_or_pos i with rfl|v
  · exact h.init_account
  · exact h.turn v hi

theorem turn_bound (r : p.Rough a) {i : ℕ} (hi : i < p.f) :
    slackAt p.g 0 (a.turn i) + slackAt p.g p.start (b.turn i) ≤ 1000*p.W^2 :=
  Account.bounded (h.at_turn hi.le) (r.turn i hi)

theorem after_bound (r : p.Rough a) {i : ℕ} (hi : i < p.f) :
    slackAt p.g 0 (a.before (i+1)) + slackAt p.g p.start (b.before (i+1)) ≤ 1000*p.W^2 :=
  Account.bounded (h.after hi) (r.after i hi)

end Validated
end Plan
end BDR.Lower
