import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-!
# Integer parameters for the ordered-grid bound

All logarithms used for the final budget are binary. For a positive integer
`m`, `scale m` is the least integer `s` with `m < 2^(s^2)`. Applying this
to `n^2 - 1` gives the ceiling in the paper's choice of `K`.
-/

namespace BDR

def scale (m : ℕ) : ℕ := Nat.sqrt (Nat.log 2 m) + 1

def K (n : ℕ) : ℕ := 2 ^ scale (n ^ 2 - 1)

def D (n : ℕ) : ℕ := Nat.log (K n) (n ^ 2) + 1

def L (j : ℕ) : ℕ := 9 * 2 ^ j - 8

def H (n : ℕ) : ℕ := 2 * D n + 4

def J (n : ℕ) : ℕ := 4 * K n * H n * (Nat.log 2 n + 1) ^ 2

def tracks (n : ℕ) : ℕ := 6 + J n * (L (D n) + 1)

def width (n : ℕ) : ℕ := 100 * H n * (tracks n + 2) + 1

@[simp] theorem L_zero : L 0 = 1 := by decide

theorem L_succ (j : ℕ) : L (j + 1) = 2 * L j + 8 := by
  have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
  unfold L
  rw [Nat.pow_succ]
  omega

theorem scale_pos (n : ℕ) : 0 < scale n := Nat.succ_pos _

theorem K_ge_two (n : ℕ) : 2 ≤ K n := Nat.le_pow (scale_pos _)

theorem pow_D_gt (n : ℕ) (hn : 2 ≤ n) : n ^ 2 < K n ^ D n := by
  have hn2 : n ^ 2 ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega))
  exact (Nat.log_lt_iff_lt_pow (K_ge_two n) hn2).mp (Nat.lt_succ_self _)

theorem log_le_scale_sq (n : ℕ) : Nat.log 2 n + 1 ≤ scale n ^ 2 :=
  Nat.lt_succ_sqrt' _

theorem lt_pow_scale_sq (n : ℕ) : n < 2 ^ (scale n ^ 2) :=
  Nat.lt_pow_of_log_lt (by decide) (log_le_scale_sq n)

/-- Decreasing the scale by one gives a power of two at most the input. -/
theorem lower_pow_scale_sq (n : ℕ) (hn : n ≠ 0) :
    2 ^ ((scale n - 1) ^ 2) ≤ n := by
  have h : (scale n - 1) ^ 2 ≤ Nat.log 2 n := by
    simpa [scale] using Nat.sqrt_le' (Nat.log 2 n)
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) h) (Nat.pow_log_le_self 2 hn)

theorem scale_sq_sub_one_le (n : ℕ) : scale (n ^ 2 - 1) ≤ 2 * scale n := by
  have hsq := Nat.pow_lt_pow_left (lt_pow_scale_sq n) (show 2 ≠ 0 by decide)
  rw [← Nat.pow_mul] at hsq
  have h : n ^ 2 - 1 < 2 ^ (scale n ^ 2 * 2) :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) hsq
  have hpos : 0 < scale n ^ 2 := Nat.pow_pos (scale_pos n)
  have hlog := Nat.log_lt_of_lt_pow' (by omega : scale n ^ 2 * 2 ≠ 0) h
  apply Nat.succ_le_iff.mpr
  apply Nat.sqrt_lt'.mpr
  rw [Nat.mul_pow]
  omega

theorem K_le (n : ℕ) : K n ≤ 2 ^ (2 * scale n) :=
  Nat.pow_le_pow_right (by decide) (scale_sq_sub_one_le n)

theorem D_le (n : ℕ) : D n ≤ 2 * scale n + 1 := by
  have h : n ^ 2 ≤ K n ^ scale (n ^ 2 - 1) := by
    unfold K
    rw [← Nat.pow_mul, ← Nat.pow_two]
    have := lt_pow_scale_sq (n ^ 2 - 1)
    omega
  have hlog := Nat.log_mono_right (b := K n) h
  rw [Nat.log_pow (K_ge_two n)] at hlog
  exact Nat.succ_le_succ (Nat.le_trans hlog (scale_sq_sub_one_le n))

/-- A count of possible dyadic ranges, written as a power of two. -/
theorem log_count_le (n : ℕ) : Nat.log 2 n + 1 ≤ 2 ^ (scale n * 2) := by
  rw [Nat.pow_mul]
  exact Nat.le_trans (log_le_scale_sq n) (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) 2)

private theorem mul_bounds {a b x y : ℕ} (ha : a ≤ 2 ^ x) (hb : b ≤ 2 ^ y) :
    a * b ≤ 2 ^ (x + y) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul ha hb

theorem H_le (n : ℕ) : H n ≤ 2 ^ (scale n + 4) := by
  unfold H
  have hd := D_le n
  have hs : scale n < 2 ^ scale n := Nat.lt_two_pow_self
  rw [Nat.pow_add]
  omega

theorem J_le (n : ℕ) : J n ≤ 2 ^ (7 * scale n + 6) := by
  have hc := Nat.pow_le_pow_left (log_count_le n) 2
  rw [← Nat.pow_mul] at hc
  have h := mul_bounds (mul_bounds (mul_bounds (show 4 ≤ 2 ^ 2 by decide)
    (K_le n)) (H_le n)) hc
  exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by omega))

theorem L_D_le (n : ℕ) : L (D n) + 1 ≤ 2 ^ (2 * scale n + 5) := by
  have hd := Nat.pow_le_pow_right (n := 2) (by decide) (D_le n)
  unfold L
  rw [show 2 * scale n + 5 = 2 * scale n + 1 + 4 by omega, Nat.pow_add]
  have hp : 1 ≤ 2 ^ D n := Nat.one_le_pow _ _ (by decide)
  omega

theorem tracks_le (n : ℕ) : tracks n + 2 ≤ 2 ^ (9 * scale n + 12) := by
  have h : J n * (L (D n) + 1) ≤ 2 ^ (9 * scale n + 11) :=
    Nat.le_trans (mul_bounds (J_le n) (L_D_le n))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h8 : 8 ≤ 2 ^ (9 * scale n + 11) :=
    Nat.pow_le_pow_right (n := 2) (i := 3) (by decide) (by omega)
  unfold tracks
  rw [Nat.pow_succ]
  omega

/-- Bound on the pathwidth parameter after restoring the diagonal grade. -/
theorem width_le (n : ℕ) : width n + 1 ≤ 2 ^ (10 * scale n + 24) := by
  have h : 100 * H n * (tracks n + 2) ≤ 2 ^ (10 * scale n + 23) :=
    Nat.le_trans (mul_bounds (mul_bounds (show 100 ≤ 2 ^ 7 by decide) (H_le n)) (tracks_le n))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : 2 ≤ 2 ^ (10 * scale n + 23) := Nat.le_pow (by omega)
  unfold width
  rw [Nat.pow_succ]
  omega

/-- Explicit numerical budget for a search using exponent `100 * (width n + 1)`. -/
theorem budget_le (n : ℕ) (hn : 2 ≤ n) :
    n ^ ((width n + 1) * 100) ≤ 2 ^ (2 ^ (100 * (Nat.sqrt (Nat.log 2 n) + 1))) := by
  have hn' : n ≤ 2 ^ (Nat.log 2 n + 1) :=
    Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : n ≠ 0)).mp
      (Nat.lt_succ_self _))
  have hs := scale_pos n
  have he := mul_bounds (log_count_le n) (mul_bounds (width_le n) (show 100 ≤ 2 ^ 7 by decide))
  have hbudget : (Nat.log 2 n + 1) * ((width n + 1) * 100) ≤ 2 ^ (100 * scale n) :=
    Nat.le_trans he (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.le_trans (Nat.pow_le_pow_left hn' _) (by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) hbudget)

end BDR
