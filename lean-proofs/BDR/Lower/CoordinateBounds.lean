import BDR.Lower.Near

/-!
# The small terms in the congruences

All horizontal gaps are multiples of every modulus we use. They
therefore disappear from the horizontal coordinates. Even counting
every width and the possible error at a cut, the remainder is small.
-/
namespace BDR.Lower.Plan
variable (p : Plan)

theorem W_le_R : p.W ≤ p.R := by have := p.wp; have := p.Rbig; omega
theorem g_le_R : p.g ≤ p.R := p.coarse.2.2.2.2.1.trans p.W_le_R
theorem R_sq : p.R ≤ p.R^2 := by nlinarith only [p.Rpos]
theorem R_cube : p.R^2 ≤ p.R^3 := pow_le_pow_right₀ (by have := p.Rpos; omega) (by decide)
theorem R_four : p.R^3 ≤ p.R^4 := pow_le_pow_right₀ (by have := p.Rpos; omega) (by decide)
theorem F_width : 1000000*(p.F*p.w) ≤ p.R := by
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left p.coarse.2.2.1
    (mul_nonneg (by decide) p.Fpos)).trans p.Rbound

theorem low_abs (i : ℕ) (hi : i < p.f) : |p.low i| ≤ p.R := by
  have v : p.top i ≤ p.rb := p.top_mono (by omega)
  rw [top] at v
  rw [abs_le,low]
  have := p.bottom_pos i
  have := p.rows
  have := p.ra_pos
  have := p.gp
  have := p.sizes
  have := p.g_le_R
  omega

theorem top_limit {i : ℕ} (hi : i < p.f) : p.top i+p.g ≤ p.R := by
  have v : p.top i ≤ p.rb := p.top_mono (by omega)
  have a : p.rb+p.g = p.bottom p.f := p.last_gap.symm
  have u := p.rows
  rw [ra,top] at u
  have := p.rb_pos
  have := p.gp
  have := p.sizes
  omega

theorem top_abs (i : ℕ) (hi : i < p.f) : |p.top i| ≤ p.R := by
  rw [abs_of_nonneg (p.top_pos _)]
  have := p.top_limit hi
  have := p.gp
  omega

theorem y_abs {i : ℕ} (hi : i < p.f) {x : ℤ} (hx : x ∈ p.A₀.Y i+p.B₀.Y i) :
    |x| ≤ p.R := by
  have v := p.y_range hi hx
  have l := abs_le.mp (p.low_abs i hi)
  have u := p.top_limit hi
  rw [abs_le]
  omega

theorem left_form (i : ℕ) : p.left i = i*p.w + pref i p.K := by
  rw [left,pref_plus,pref_const]

theorem x_near (n : ℕ) {i : ℕ} (hi : i ≤ p.f) {x : ℤ}
    (h : p.left i - 10*p.W ≤ x ∧ x ≤ p.right i + 10*p.W) :
    Near (p.modulus n) x p.R := by
  have v := p.F_width
  have c := p.coarse
  have r := p.Rbig
  have u : (i:ℤ)*p.w+p.w ≤ p.F*p.w := by
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by unfold F; omega) (by omega)
  have g := mul_nonneg (show 0 ≤ (i:ℤ) by omega) c.2.1.le
  rw [right,left_form] at h
  refine ⟨pref i p.K,pref_dvd (fun j _ => p.modK n j),?_⟩
  rw [abs_le]
  omega

theorem left_near (n : ℕ) {i : ℕ} (hi : i ≤ p.f) :
    Near (p.modulus n) (p.left i) p.R :=
  p.x_near n hi (by rw [right]; have := p.coarse; omega)

theorem row_near (n : ℕ) {a : Layout} (e : p.Included a) {i : ℕ} (hi : i ≤ p.f)
    {x : ℤ} (hx : x ∈ a.X i) : Near (p.modulus n) x p.R := by
  have := e.row_range hi hx
  have := p.wp
  exact p.x_near n hi (by omega)

theorem probe_near (n : ℕ) {i : ℕ} (hi : i < p.f) :
    Near (p.modulus n) (p.probe i+p.lag i) p.R := by
  rw [probe,sub_add_cancel]
  exact p.left_near n hi

theorem probe_vanish {n i : ℕ} (hi : i < p.f) (hr : endRank p.d i < endRank p.d n) :
    Near (p.modulus n) (p.probe i) p.R := by
  have a := (p.probe_near n hi).sub (Near.exact_dvd (p.modLag hr))
  rwa [add_sub_cancel_right,add_zero] at a

end BDR.Lower.Plan
