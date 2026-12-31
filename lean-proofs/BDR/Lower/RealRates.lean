import BDR.Lower.RealTimes

/-! # Comparing natural step counts with real-valued time bounds -/
namespace BDR.Lower

theorem rounded_budget {n K : ℕ} (hn : 2 ≤ n) (hk : 0 < K) {A : ℝ} (hA : 0 < A) :
    ⌊A * doubleExp (1 / (2 * (K : ℝ))) n⌋₊ ≤
      2 * ⌈A⌉₊ * 2 ^ (2 ^ (Nat.nthRoot 3 (Nat.log 2 n) / K) : ℕ) := by
  let t : ℕ := 2 ^ (2 ^ (Nat.nthRoot 3 (Nat.log 2 n) / K) : ℕ)
  have h : A * doubleExp (1 / (2 * (K : ℝ))) n ≤ ((2 * ⌈A⌉₊ * t : ℕ) : ℝ) := by
    have e : 0 ≤ doubleExp (1 / (2 * (K : ℝ))) n := by unfold doubleExp; positivity
    apply (mul_le_mul (Nat.le_ceil A) (real_time_bound hn hk) e (by positivity)).trans
    change (⌈A⌉₊ : ℝ) * (2 * (t : ℝ)) ≤ _
    push_cast
    exact le_of_eq (by ring)
  simpa only [Nat.floor_natCast] using Nat.floor_mono h

theorem smaller_rate {ρ : ℝ} (hr : 0 < ρ) (v : ℕ) :
    (((v / ⌈1 / ρ⌉₊ : ℕ) : ℝ)) ≤ ρ * (v : ℝ) := by
  let k := ⌈1 / ρ⌉₊
  have l : 1 ≤ (k : ℝ)*ρ := (div_le_iff₀ hr).mp (Nat.le_ceil (1/ρ))
  have u : ((v / k : ℕ) : ℝ) * k ≤ (v : ℝ) := by exact_mod_cast Nat.div_mul_le_self v k
  change ((v / k : ℕ) : ℝ) ≤ _
  linarith only [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) (v / k)),
    mul_le_mul_of_nonneg_left u hr.le]

theorem rounded_sat {ρ : ℝ} (hr : 0 < ρ) (v A : ℕ) :
    A * 2 ^ (v / ⌈1 / ρ⌉₊) ≤ ⌊(A : ℝ) * (2 : ℝ) ^ (ρ * (v : ℝ))⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (smaller_rate hr v)) (by positivity)

theorem rounded_clauses {m v : ℕ} {c : ℝ} (hv : 2 ≤ v)
    (h : (m : ℝ) ≤ (v : ℝ)^c) : m ≤ v^⌈c⌉₊ := by
  have e : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
  have u := h.trans (Real.rpow_le_rpow_of_exponent_le e (Nat.le_ceil c))
  rw [Real.rpow_natCast] at u
  exact_mod_cast u

/-- At rate 1/k, rounding the SAT exponent down loses less than one
bit, so twice the rounded multiplicative constant suffices. -/
theorem sat_budget {k : ℕ} (hk : 0 < k) {A : ℝ} (hA : 0 < A) (v : ℕ) :
    ⌊A * (2 : ℝ) ^ ((1 / (k : ℝ)) * (v : ℝ))⌋₊ ≤
      2 * ⌈A⌉₊ * 2 ^ (v / k) := by
  have l : v < (v / k + 1) * k :=
    (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  have e : 1 / (k : ℝ) * v ≤ ((v / k + 1 : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    exact_mod_cast l.le
  have b := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) e
  have h := mul_le_mul (Nat.le_ceil A) b (by positivity) (by positivity)
  rw [Real.rpow_natCast, pow_succ] at h
  have u : A * (2 : ℝ) ^ ((1 / (k : ℝ)) * (v : ℝ)) ≤
      ((2 * ⌈A⌉₊ * 2 ^ (v / k) : ℕ) : ℝ) := by
    apply h.trans
    push_cast
    exact le_of_eq (by ring)
  simpa only [Nat.floor_natCast] using Nat.floor_mono u

end BDR.Lower
