import BDR.Lower.Balance

/-!
# Testing a cut in an arbitrary assignment

Select the same fixed occurrences as in the reference cut, together
with the slots for the first k times, however they have been allocated.
For each axis the linear term in the area cancels the displacement of
the excess copies measured at the cut. A small quadratic term remains.
-/
namespace BDR.Lower.Tree
open Multiset

theorem cut_change {x y u v p q : Bag} {w a b c d e f : ℤ}
    (h : Prepared (x+p) (y+q) w a b)
    (cu : num u = num p + c) (cv : num v = num q - d)
    (su : u.sum = p.sum + (e + w*c)) (sv : v.sum = q.sum - (f + w*d)) :
    defect (x+u) (y+v) = b - a + e - f + c*d := by
  have m := h.val
  have r := h.tile.rows
  have s := h.tile.cols
  simp only [defect,num_add,sum_add] at m r s ⊢
  rw [cu,cv,su,sv]
  linarith only [m,congrArg (· * d) r,congrArg (· * c) s]

namespace Ledger
variable {T : Tree} (l : Ledger T) {i k : ℕ}

/-- Contribution measured at the scale H. -/
def high (i k : ℕ) :=
  past (mass T.w (T.distance l.δ)) i + l.drift i k (T.reach T.d k)

/-- All the terms smaller than H. -/
def remainder (i k : ℕ) :=
  T.w.g + pad T.w i k + gap T.w (T.change l.δ l.s) i k +
    pref k (l.δ i) * pref k (l.δ (i+1))

theorem cut_x (hi : i ≤ T.w.last) (hk : k ≤ T.w.p) :
    T.deck T.d 0 (through k (T.fixed i 1)) + pref k (l.pick i).u ≤ l.X i := by
  have h := (l.uses _ hi).give
  rw [(l.locked hi).1,(l.locked hi).2,add_zero,add_zero] at h
  rw [h]
  exact add_le_add (T.cut_le _ _ _) (pref_subbag _ hk)

theorem cut_y (hi : i ≤ T.w.last) (hk : k ≤ T.w.p) :
    T.deck T.d 0 (through k (T.fixed i (-1))) + pref k (l.pick i).v ≤ l.Y i := by
  have h := (l.uses _ hi).take
  rw [(l.locked hi).1,(l.locked hi).2,add_zero,add_zero] at h
  rw [h]
  exact add_le_add (T.cut_le _ _ _) (pref_subbag _ hk)

theorem trial (hi : i < T.w.last) (hk : k ≤ T.w.p) :
    0 ≤ l.high i k - l.high (i+1) k + l.remainder i k := by
  have r := T.builtCut T.refLimited hi hk
  rw [T.cut_eq _ _ _ hk,T.cut_eq _ _ _ hk] at r
  have x := l.cut_x hi.le hk
  have y := l.cut_y hi hk
  have c := (l.pass _ hi).cut _ x _ y
  have m := (l.slot_sum hi.le hk (T.reach T.d k)).1
  have n := (l.slot_sum hi hk (T.reach T.d k)).2
  rw [add_right_comm (l.drift _ _ _)] at m n
  rw [cut_change r (l.slot_count hi.le hk).1 (l.slot_count hi hk).2 m n,
    l.entry (by omega),l.no_past (by omega),l.no_past (by omega),expected_zero,
    expected,gap_eq,entering_eq T.w (T.distance l.δ)] at c
  rw [high,high,remainder,gap_eq]
  unfold extra at c
  linarith only [c]

theorem high_unit (i k : ℕ) : T.H ∣ l.high i k := by
  apply dvd_add
  · apply past_dvd
    intro j _
    apply pref_dvd
    intro t _
    exact dvd_mul_of_dvd_right (dvd_sub (T.center_unit _ _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) _
  · exact pref_dvd (fun _ _ => dvd_mul_of_dvd_right (dvd_sub (T.center_unit _ _)
      (T.reach_unit _ _)) _)

theorem remainder_bound (hi : i < T.w.last) (hk : k ≤ T.w.p) :
    l.remainder i k < T.H := by
  have a := (T.change_limited l.small l.limited).test hi hk
  have m : |pref k (l.δ i) * pref k (l.δ (i+1))| ≤ T.w.B^2 := by
    rw [abs_mul,sq]
    simpa only [mul_one] using mul_le_mul (l.small.cut hi.le hk) (l.small.cut hi hk)
      (abs_nonneg _) (by rw [mul_one]; exact T.w.pos.le)
  have p : T.w.B^2 ≤ T.w.B^2*T.edit :=
    le_mul_of_one_le_right (sq_nonneg _) (by have := T.edit_pos; omega)
  have z := mul_le_mul_of_nonneg_right (T.w.powers (by decide : 3 ≤ 6)) T.edit_pos.le
  unfold remainder
  linarith only [le_abs_self _ |>.trans a,le_abs_self _ |>.trans m,p,T.edit_small,T.spare,
    T.room,z,T.Hpos,T.edit_big,(pad_bound T.w i k).2,T.low_bound]

end Ledger
end BDR.Lower.Tree
