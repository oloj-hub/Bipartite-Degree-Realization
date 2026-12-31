import BDR.Lower.GapSizes

/-! # Separation and divisibility at a split -/
namespace BDR.Lower.Plan
variable (p : Plan)

def modulus (i : ℕ) := p.Z*p.lag i

theorem Vunit (i : ℕ) : p.g ∣ p.V i := by
  unfold V
  split
  · exact dvd_zero _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_pow (dvd_mul_of_dvd_right p.Wunit p.C) (by decide : 3 ≠ 0)) _) _

theorem Runit : p.g ∣ p.R := dvd_mul_of_dvd_right (dvd_add
  (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_pow (dvd_mul_of_dvd_right p.Wunit p.C) (by decide : 3 ≠ 0)) _) _) p.Wunit) _

theorem Sunit : p.g ∣ p.S :=
  dvd_mul_of_dvd_right (dvd_pow p.Runit (by decide : 6 ≠ 0)) _

theorem Kunit (i : ℕ) : p.g ∣ p.K i :=
  dvd_mul_of_dvd_left (dvd_mul_of_dvd_left p.Sunit _) _
theorem lagUnit (i : ℕ) : p.g ∣ p.lag i := dvd_mul_of_dvd_left p.Sunit _

theorem modK (i j : ℕ) : p.modulus i ∣ p.K j := by
  have h := pow_dvd_pow p.Z (Nat.sub_le p.d (endRank p.d i))
  rw [modulus,lag,K,C]
  rw [mul_left_comm p.Z,mul_comm p.Z]
  exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ (mul_dvd_mul_right h _)) _

theorem modLag {i j : ℕ} (e : endRank p.d j < endRank p.d i) :
    p.modulus i ∣ p.lag j := by
  rw [modulus,lag,lag,mul_left_comm,← pow_succ']
  exact mul_dvd_mul_left _ (pow_dvd_pow _ (by have := endRank_le p.d i; omega))

theorem lag_drop {i j : ℕ} (e : endRank p.d j < endRank p.d i) :
    p.Z*p.lag i ≤ p.lag j := by
  rw [lag,lag,mul_left_comm,← pow_succ']
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ p.Zone (by have := endRank_le p.d i; omega)) p.Sp.le

theorem Kdrop {i j : ℕ} (e : endRank p.d j < endRank p.d i) :
    p.Z*p.K j ≤ p.K i := by
  have := p.Sp
  have := p.cp
  have := p.zp
  rw [K,K,mul_left_comm,← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.Zone e) (by positivity)

theorem Kcmp (i j : ℕ) : p.K j ≤ p.C*p.K i := by
  have u := p.length i
  have := p.cp
  have := p.Sp
  have := p.zp
  apply le_trans _ (mul_le_mul_of_nonneg_left u (by omega))
  rw [K,← mul_assoc,mul_comm p.C]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p.Zone (endRank_le _ _)) (by positivity)

theorem abundant (i : ℕ) :
    1000000*p.W^2 ≤ p.lag i ∧ 1000000*p.W^2 ≤ p.K i - p.lag i := by
  have h := p.Rbig
  have t := p.wp
  have u : 1000000*p.W^2 ≤ p.S := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by omega : 0 ≤ p.W) (by omega : p.W ≤ p.R) 2) (by decide : (0:ℤ) ≤ 1000000))
    |>.trans p.Sbig
  exact ⟨u.trans (p.long _).1,u.trans (p.long _).2⟩

theorem Vmany {i : ℕ} (a : 0 < i) (b : i < p.f) :
    100000000*p.W^2 ≤ p.V i := by
  rw [p.Vinner a b]
  exact p.Mbig.trans (p.Mbound _).1

end BDR.Lower.Plan
