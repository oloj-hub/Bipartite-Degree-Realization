import BDR.Lower.Strip

/-!
# The two counts in a strip

Measure the row sum from the opposite endpoint. If the outer endpoint
gains r copies and the strip gains z, the large part of the change is
S times 8q r + (4q-1) z. Once this vanishes, 4q divides z. The strip
has too few rows for a nonzero such change.
-/
namespace BDR.Lower.Strip
variable (s : Strip)

theorem coarse {r z : ℤ} (hz : |z| ≤ s.q) :
    |r| ≤ |8*s.q*r+(4*s.q-1)*z|+s.q := by
  have h := abs_sub (8*s.q*r+(4*s.q-1)*z) ((4*s.q-1)*z)
  have p := s.many
  rw [add_sub_cancel_right,abs_mul,abs_mul (4*s.q-1),abs_of_nonneg (by omega : 0 ≤ 8*s.q),
    abs_of_nonneg (by omega : 0 ≤ 4*s.q-1)] at h
  apply le_of_mul_le_mul_left _ (by omega : 0 < 8*s.q)
  have a := abs_nonneg (8*s.q*r+(4*s.q-1)*z)
  linarith only [h,p,mul_le_mul_of_nonneg_left hz (by omega : 0 ≤ 4*s.q-1),
    mul_nonneg (by omega : 0 ≤ 8*s.q-1) a,sq_nonneg s.q]

theorem force_multiple {m : ℤ}
    (h : |m| * s.S ≤ 10*s.U^2*s.q + s.U*(|m|+2*s.q) + 2*s.U^2) : m = 0 := by
  have l := s.q_big
  have a := s.big
  have u := s.u
  have b := s.cube
  have q := s.many
  have p : 1000*s.U^2 ≤ s.q := by omega
  by_contra e
  have v : 1 ≤ |m| := by have := abs_pos.mpr e; omega
  have w := mul_le_mul_of_nonneg_right v (by nlinarith : 0 ≤ s.q^2 - s.U)
  rw [S] at h
  linarith only [h,w,p,q,a,mul_le_mul_of_nonneg_right p s.pos,
    mul_le_mul_of_nonneg_right a s.pos,mul_le_mul_of_nonneg_right q s.pos]

theorem row_test {d r z e : ℤ} (hd : 0 ≤ d ∧ d ≤ s.U)
    (hz : |z| ≤ s.q) (he : |e| ≤ 2*s.U^2)
    (h : |(d+s.width)*r + (d+s.regular)*z + e| ≤ 10*s.U^2*s.q) :
    r = 0 ∧ z = 0 := by
  let m := 8*s.q*r+(4*s.q-1)*z
  have v : m = 0 := by
    apply s.force_multiple
    have l : |d*(r+z)| ≤ s.U*(|m|+2*s.q) := by
      rw [abs_mul,abs_of_nonneg hd.1]
      exact mul_le_mul hd.2 ((abs_add_le _ _).trans
        (by have : |r| ≤ |m|+s.q := s.coarse hz; omega)) (abs_nonneg _) s.u
    have k : m*s.S = (d+s.width)*r + (d+s.regular)*z + e - d*(r+z) - e := by
      unfold m width regular
      ring
    rw [← abs_of_nonneg s.Spos.le,← abs_mul,k]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h l)) he)
  have p := s.many
  have w : 4*s.q ∣ z := ⟨2*r+z,by unfold m at v; linarith only [v]⟩
  have f := small_multiple w (by omega)
  rw [show m = 8*s.q*r+(4*s.q-1)*z by rfl,f,mul_zero,add_zero] at v
  exact ⟨(mul_eq_zero.mp v).resolve_left (by omega),f⟩

theorem col_test {d z e : ℤ} (hd : 0 ≤ d) (he : |e| ≤ 2*s.U^2)
    (h : |(d+s.half)*z+e| ≤ 10*s.U^3) : z = 0 := by
  have b := s.growth
  have a := s.cube
  have u := s.enough
  have c := s.sq
  have l : |(d+s.half)*z| ≤ 10*s.U^3+2*s.U^2 := by
    have v := (abs_sub ((d+s.half)*z+e) e).trans (add_le_add h he)
    rwa [add_sub_cancel_right] at v
  have e := small_multiple (a := d+s.half) (b := (d+s.half)*z)
    (dvd_mul_right _ _) (by omega)
  exact (mul_eq_zero.mp e).resolve_left (by omega)

end BDR.Lower.Strip
