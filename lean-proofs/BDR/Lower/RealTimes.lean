import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Removing the floors from the exponential rates

Write r for the integer cube root and q for the quotient r/K.
The real cube root is below r+1, which is at most (q+1)K.
With rate 1/(2K), the new inner exponent is at most q when
q is positive. When q is zero the whole bound is at most four.
-/
namespace BDR.Lower

theorem real_root_bound {n : ℕ} (hn : 2 ≤ n) :
    (Real.logb 2 (n : ℝ)) ^ (1/3 : ℝ) ≤ ((Nat.nthRoot 3 (Nat.log 2 n)+1 : ℕ) : ℝ) := by
  have h : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have k : (0 : ℝ) < (n : ℝ) := by linarith
  have e : Real.logb 2 (n : ℝ) < (((Nat.log 2 n)+1 : ℕ) : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) k,Real.rpow_natCast]
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have u : (((Nat.log 2 n)+1 : ℕ) : ℝ) ≤ (((Nat.nthRoot 3 (Nat.log 2 n)+1 : ℕ) : ℝ))^3 := by
    exact_mod_cast Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) (Nat.log 2 n)
  have v := Real.rpow_le_rpow (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h)
    (e.le.trans u) (show 0 ≤ (1/3 : ℝ) by norm_num)
  rw [show (1/3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast (by positivity) (by decide)] at v
  norm_num at v ⊢
  exact v

theorem scaledRoot {n K : ℕ} (hn : 2 ≤ n) (hk : 0 < K) :
    (1 / (2 * (K : ℝ))) * (Real.logb 2 (n : ℝ)) ^ (1/3 : ℝ) ≤
      (((Nat.nthRoot 3 (Nat.log 2 n) / K : ℕ) : ℝ) + 1) / 2 := by
  let r := Nat.nthRoot 3 (Nat.log 2 n)
  have u : r + 1 ≤ (r/K+1)*K := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  have w : ((r+1 : ℕ) : ℝ) ≤ (((r/K : ℕ) : ℝ)+1)*(K : ℝ) := by exact_mod_cast u
  have l := (real_root_bound hn).trans w
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by norm_num)]
  change _ ≤ ((((r/K : ℕ) : ℝ)+1) * _)
  linarith only [l]

noncomputable def doubleExp (δ : ℝ) (n : ℕ) : ℝ :=
  (2:ℝ) ^ ((2:ℝ) ^ (δ * (Real.logb 2 (n : ℝ)) ^ (1/3 : ℝ)))

theorem real_time_bound {n K : ℕ} (hn : 2 ≤ n) (hk : 0 < K) :
    doubleExp (1/(2*(K:ℝ))) n ≤
      2*((2^(2^(Nat.nthRoot 3 (Nat.log 2 n)/K) : ℕ) : ℕ) : ℝ) := by
  let q := Nat.nthRoot 3 (Nat.log 2 n)/K
  have u := scaledRoot hn hk
  change _ ≤ ((q : ℝ)+1)/2 at u
  unfold doubleExp
  change _ ≤ 2*((2^(2^q : ℕ) : ℕ) : ℝ)
  rcases Nat.eq_zero_or_pos q with e|e
  · rw [e] at u ⊢
    have g := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show _ ≤ (1:ℝ) from u.trans (by norm_num))
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) g).trans
    norm_num
  · have h : 1 ≤ (q:ℝ) := by exact_mod_cast e
    have g := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show _ ≤ (q:ℝ) from u.trans (by linarith only [h]))
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) g).trans
    have e₁ : ((2 : ℝ) ^ (q : ℝ)) = ((2^q : ℕ) : ℝ) := by
      rw [Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat]
    rw [e₁,Real.rpow_natCast,Nat.cast_pow,Nat.cast_ofNat]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

end BDR.Lower
