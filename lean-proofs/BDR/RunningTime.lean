import BDR.Algorithm

/-!
# The square-root exponent

The counted procedure has a bound with an explicit constant. The second
estimate allows a fixed polynomial cost per visit. It also covers polynomial
overhead in the total number of visits.
-/

namespace BDR

variable {n : ℕ}

private theorem log_root_pos (hn : 2 ≤ n) : 1 ≤ Nat.sqrt (Nat.log 2 n) := by
  have h : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  exact Nat.sqrt_le_sqrt h

theorem visit_bound (d : Fin n → ℕ) (hn : 2 ≤ n) :
    (decideBDR d).2 ≤ 2 ^ (2 ^ (222 * Nat.sqrt (Nat.log 2 n))) := by
  have hr := log_root_pos hn
  have hs : 111 * scale n ≤ 222 * Nat.sqrt (Nat.log 2 n) := by unfold scale; omega
  exact (decideBDR_cost d hn).trans
    (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hs))

theorem input_le_visits (d : Fin n → ℕ) : n ≤ (decideBDR d).2 := by
  unfold decideBDR
  dsimp only
  split
  · exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  · exact le_rfl

/-- Any fixed power of the visit count is still within the claimed
asymptotic bound. The coefficient in the inner exponent is explicit. -/
theorem polynomial_bound (d : Fin n → ℕ) (hn : 2 ≤ n) (p : ℕ) :
    (decideBDR d).2 ^ p ≤ 2 ^ (2 ^ ((222 + p) * Nat.sqrt (Nat.log 2 n))) := by
  have hp : p ≤ 2 ^ (p * Nat.sqrt (Nat.log 2 n)) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right _ (log_root_pos hn)))
  have h := Nat.pow_le_pow_left (visit_bound d hn) p
  rw [← Nat.pow_mul] at h
  apply h.trans
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.add_mul, Nat.pow_add]
  exact Nat.mul_le_mul_left _ hp

theorem weighted_visit_bound (d : Fin n → ℕ) (hn : 2 ≤ n) (p : ℕ) :
    (decideBDR d).2 * n ^ p ≤ 2 ^ (2 ^ ((222 + (p + 1)) * Nat.sqrt (Nat.log 2 n))) := by
  have h := polynomial_bound d hn (p+1)
  rw [Nat.pow_succ, Nat.mul_comm] at h
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (input_le_visits d) p)).trans h

end BDR
