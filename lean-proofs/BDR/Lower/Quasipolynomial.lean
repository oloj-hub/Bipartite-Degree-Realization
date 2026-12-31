import BDR.Lower.RealTransfer

/-!
# Quasi-polynomial time

Put q = ⌊∛(log₂ n) / K⌋. The logarithm of a quasi-polynomial
time bound grows at most polynomially in q. A fixed additive constant
then suffices to bound it by 2^q, including for small inputs.
-/
namespace BDR.Lower

private theorem power_bound (a p : ℕ) :
    ∃ b : ℕ, ∀ q : ℕ, a * (q + 1) ^ p ≤ b + 2 ^ q := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) p
    (show (1 : ℝ) < 2 by norm_num)).const_mul_left (2 * (a : ℝ))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.bound zero_lt_one)
  refine ⟨a * N ^ p, fun q => ?_⟩
  rcases le_total (q+1) N with l | l
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)).trans (Nat.le_add_right _ _)
  specialize hN (q+1) l
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    one_mul, pow_succ] at hN
  have u : 2 * a * (q+1)^p ≤ 2^q * 2 := by exact_mod_cast hN
  rw [mul_assoc, mul_comm (2^q)] at u
  exact (Nat.le_of_mul_le_mul_left u (by decide)).trans (Nat.le_add_left _ _)

theorem quasipolynomial_bound {K : ℕ} (hk : 0 < K) (B p : ℕ) :
    ∃ b : ℕ, ∀ n : ℕ, B * (Nat.log 2 n + 1)^p ≤ b + inner n K := by
  obtain ⟨b, hb⟩ := power_bound (B * K^(3*p)) (3*p)
  refine ⟨b, fun n => ?_⟩
  let r := Nat.nthRoot 3 (Nat.log 2 n)
  have u : Nat.log 2 n + 1 ≤ (r + 1)^3 :=
    Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) _
  have v : r + 1 ≤ (r / K + 1) * K :=
    (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  refine (Nat.mul_le_mul_left B (Nat.pow_le_pow_left
    (u.trans (Nat.pow_le_pow_left v _)) _)).trans ?_
  rw [← pow_mul, mul_pow, mul_comm _ (K ^ _), ← mul_assoc]
  exact hb (r / K)

/-- A consequence of Theorem 1.4. Arbitrary fixed coefficients and
powers of the logarithm are allowed, even with the graphical promise. -/
theorem no_quasipolynomial (cnfETH : polynomialSizeCNFETH) :
    ¬ ∃ (M : Decider) (A B p : ℕ), finiteWork M ∧ 0 < A ∧
      ∀ (n : ℕ) (d : Fin n → ℕ), valid d →
        ∃ b : Bool, (b = true ↔ bipartite d) ∧
          run M (degreeInput d) [b] (A * 2 ^ (B * (Nat.log 2 n + 1)^p)) := by
  obtain ⟨K, hk, hard⟩ := lower_bound cnfETH
  rintro ⟨M, A, B, p, fin, pos, dec⟩
  obtain ⟨b, hb⟩ := quasipolynomial_bound hk B p
  apply hard
  refine ⟨M, A * 2 ^ b, fin, by positivity, ?_⟩
  intro n d hd
  obtain ⟨bit, eq, ⟨u⟩⟩ := dec n d hd
  refine ⟨bit, eq, ⟨⟨u.toEvalsTo, u.steps_le_m.trans ?_⟩⟩⟩
  rw [mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by decide) (hb n))

end BDR.Lower
