import BDR.Lower.ShortIntervals

/-!
# Bounding the column error at a middle group

X k consists entirely of rows. Its two horizontal coordinates are
unchanged across the group. Each of the V k rows at the left
endpoint therefore costs at least the column error minus w in the
two bounding cuts. The pooled estimate cannot pay for this if the
error exceeds 2W.
-/
namespace BDR.Lower
open Multiset

theorem Window.row_price {d o n x c : ℤ} {s t z : Selection}
    (h : Window d o s t z) (eq : xAt o t = xAt o s) (e : copies n x ≤ z.1)
    (hn : 0 ≤ n) (b : c ≤ |xAt o s-x|) :
    n*c ≤ slackAt d o s + slackAt d o t := by
  have v := h.add_row e
  have u := h.take_row e
  rw [eq,num_copies hn,mass_copies hn] at u
  rw [num_copies hn,mass_copies hn] at v
  apply le_trans (mul_le_mul_of_nonneg_left b hn)
  rcases le_total 0 (xAt o s-x) with r|r
  · rw [abs_of_nonneg r]; linarith only [v,h.last]
  · rw [abs_of_nonpos r]; linarith only [u,h.first]

namespace Plan
variable {p : Plan} {a b : Layout} {k : ℕ}

theorem Validated.before_account (h : p.Validated a b p.g) (hp : 0 < k) (hk : k ≤ p.f) :
    p.Account (a.before k) (b.before k)
      (dy (a.before k) (p.A₀.before k)) (dx (a.before k) (p.A₀.before k)) := by
  cases k with
  | zero => omega
  | succ k => exact h.after hk

theorem Validated.middle_price (h : p.Validated a b p.g) (hp : 0 < k) (hk : k < p.f) :
    p.V k * (|dx (a.before k) (p.A₀.before k)|-p.W) ≤
      (slackAt p.g 0 (a.before k)+slackAt p.g p.start (b.before k)) +
      (slackAt p.g 0 (a.turn k)+slackAt p.g p.start (b.turn k)) := by
  let β := dx (a.before k) (p.A₀.before k)
  have l : |β|-p.W ≤ |xAt 0 (a.before k) - p.left k| := by
    rw [x_shift 0 (a.before k) (p.A₀.before k),(p.a_before hk.le).1,add_sub_cancel_left]
    exact sub_le_self _ (by have := p.wp; omega)
  have r : |β|-p.W ≤ |xAt p.start (b.before k) - p.left k| := by
    rw [x_shift p.start (b.before k) (p.B₀.before k),
      (opposite (h.sum_before (Nat.le_succ_of_le hk.le))).1,
      ← Groups.x_turn,(p.b_turn hp hk.le).1,right]
    change |β|-p.W ≤ |p.left k+p.w+ -β-p.left k|
    rw [show p.left k+p.w+ -β-p.left k = p.w-β by ring]
    have := p.coarse
    have := le_abs_self (p.w-β)
    have := neg_le_abs (p.w-β)
    rcases le_total 0 β with v|v
    · rw [abs_of_nonneg v]; omega
    · rw [abs_of_nonpos v]; omega
  have e : copies (p.V k) (p.left k) ≤ a.X k+b.X k := by
    rw [h.sum_X hk.le]
    exact (p.many_left k).trans (le_add_right _ _)
  obtain ⟨x,y,u,v,q⟩ := parts e
  obtain ⟨m,n,hm,hn,t,rfl,rfl⟩ := divideCopies (p.Vbound k).1 q.symm
  have f := (h.rowA hk.le).row_price (a.x_turn _ _) u hm l
  have g := (h.rowB hk.le).row_price (b.x_turn _ _) v hn r
  rw [← t,add_mul]
  change m*(|β|-p.W) + n*(|β|-p.W) ≤ _
  linarith only [f,g]

theorem price_bound {W M x u v : ℤ} (w : 100 ≤ W) (m : 100000000*W^2 ≤ M)
    (a : 1000*u ≤ M) (b : 1000*v ≤ M)
    (e : M*(x-W) ≤ (W^2+W*u+W*x+2*u*x) + (W^2+W*v+W*x+2*v*x)) :
    x ≤ 2*W := by
  by_contra! k
  have h : 0 ≤ W := by omega
  have t : 0 ≤ x := by omega
  have l : 10000*W ≤ M := by nlinarith only [w,m]
  have y : 0 < M := by omega
  linarith only [e,mul_le_mul_of_nonneg_left a h,mul_le_mul_of_nonneg_left b h,
    mul_le_mul_of_nonneg_left a t,mul_le_mul_of_nonneg_left b t,
    mul_le_mul_of_nonneg_left l h,mul_le_mul_of_nonneg_left l t,
    mul_lt_mul_of_pos_left k y,mul_nonneg h y.le]

theorem Validated.middle (h : p.Validated a b p.g) (hp : 0 < k) (hk : k < p.f)
    (u : 1000*|dy (a.before k) (p.A₀.before k)| ≤ p.V k)
    (v : 1000*|dy (a.turn k) (p.A₀.turn k)| ≤ p.V k) :
    |dx (a.before k) (p.A₀.before k)| ≤ 2*p.W :=
  price_bound p.wp (p.Vmany hp hk) u v <|
    (h.middle_price hp hk).trans (add_le_add
      ((h.before_account hp hk.le).estimate le_rfl le_rfl)
      ((h.turn hp hk.le).estimate le_rfl le_rfl))

end Plan
end BDR.Lower
