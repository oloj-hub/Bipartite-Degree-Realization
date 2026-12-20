import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# The cube-root bound for the block search

The dimension parameter must be large enough that its cube dominates
the logarithm of the input size. We round the cube root up to the next
integer before multiplying by a constant. This integer convention also
gives a positive scale for the two smallest input sizes.

For any fixed polynomial overhead, a search with exponent proportional
to the capacity times the logarithm has the stated double exponential
bound. The coefficient may depend on the chosen dimension constant.
-/

namespace BDR.Sharp

/-- The integer part of the cube root of the binary logarithm. -/
def r (n : ℕ) : ℕ := Nat.nthRoot 3 (Nat.log 2 n)

def scale (n : ℕ) : ℕ := r n + 1

def T (C n : ℕ) : ℕ := C * scale n

def H (C n : ℕ) : ℕ := T C n ^ 5 + 2

def q (C n : ℕ) : ℕ := 2 ^ (3000 * T C n)

def width (C n : ℕ) : ℕ := 100 * H C n * (4 * (q C n + 2) + 2) + 1

/-- Enlarging the decomposition quadruples the bound on the bag size.
There are at most n + 1 blocks. -/
def capacity (C n : ℕ) : ℕ := min n (4 * (width C n + 1) - 1)

theorem capacity_le (C n : ℕ) : capacity C n ≤ n := min_le_left _ _

theorem r_cube_le (n : ℕ) : r n ^ 3 ≤ Nat.log 2 n :=
  Nat.pow_nthRoot_le (Or.inl (by decide))

theorem log_le_scale_cube (n : ℕ) : Nat.log 2 n + 1 ≤ scale n ^ 3 :=
  Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) _

theorem r_pos {n : ℕ} (hn : 2 ≤ n) : 1 ≤ r n := by
  apply (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
  simp only [one_pow]
  exact Nat.le_log_of_pow_le (by decide) (by simpa using hn)

/-- A single constant works simultaneously for every input size. The
extra unit in the logarithm also covers a ceiling in the grid condition. -/
theorem parameters {C a T₀ : ℕ} (ha : a ≤ C ^ 3) (h₀ : T₀ ≤ C) (n : ℕ) :
    T₀ ≤ T C n ∧ a * (Nat.log 2 n + 1) ≤ T C n ^ 3 := by
  unfold T
  rw [Nat.mul_pow]
  exact ⟨h₀.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    Nat.mul_le_mul ha (log_le_scale_cube n)⟩

theorem parameter_choice (a T₀ : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, T₀ ≤ T C n ∧ a * Nat.log 2 n ≤ T C n ^ 3 := by
  let C := max a T₀
  have ha : a ≤ C ^ 3 := (le_max_left _ _).trans (Nat.le_pow (by decide))
  refine ⟨C, fun n => ?_⟩
  obtain ⟨h₁, h₂⟩ := parameters ha (le_max_right a T₀) n
  exact ⟨h₁, (Nat.mul_le_mul_left a (Nat.le_succ _)).trans h₂⟩

private theorem product {a b i j : ℕ} (ha : a ≤ 2 ^ i) (hb : b ≤ 2 ^ j) :
    a * b ≤ 2 ^ (i + j) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul ha hb

private theorem log_bound (n : ℕ) : Nat.log 2 n + 1 ≤ 2 ^ (scale n * 3) := by
  rw [Nat.pow_mul]
  exact (log_le_scale_cube n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

/-- The height contributes 5T to the exponent, and the number of
columns contributes 3000T. -/
theorem capacity_bound (C n : ℕ) : capacity C n + 1 ≤ 2 ^ (3005 * T C n + 16) := by
  have hH : H C n ≤ 2 ^ (T C n * 5 + 2) := by
    have ht : T C n ^ 5 ≤ 2 ^ (T C n * 5) := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    have hp : 0 < 2 ^ (T C n * 5) := Nat.pow_pos (by decide)
    unfold H
    rw [Nat.pow_add]
    omega
  have hq : 4 * (q C n + 2) + 2 ≤ 2 ^ (3000 * T C n + 4) := by
    have hp : 0 < q C n := Nat.pow_pos (by decide)
    rw [Nat.pow_add]
    change _ ≤ q C n * 16
    omega
  have hw : 100 * H C n * (4 * (q C n + 2) + 2) ≤ 2 ^ (3005 * T C n + 13) :=
    (product (product (show 100 ≤ 2 ^ 7 by decide) hH) hq).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hp : 2 ≤ 2 ^ (3005 * T C n + 13) := Nat.le_pow (by omega)
  have hk : capacity C n ≤ 4 * (width C n + 1) - 1 := min_le_right _ _
  unfold width at hk
  rw [show 3005 * T C n + 16 = 3005 * T C n + 13 + 3 by omega, Nat.pow_add]
  omega

/-- After taking the binary logarithm of the budget, two logarithmic
factors remain. Both are absorbed in the single exponential. -/
theorem budget (C p : ℕ) :
    ∃ b : ℕ, ∀ n : ℕ, 2 ≤ n →
      n ^ ((capacity C n + 1) * (Nat.log 2 n + 1) * p) ≤ 2 ^ (2 ^ (b * r n)) := by
  refine ⟨(3005 * C + 6) * 2 + (16 + p), fun n hn => ?_⟩
  have hr := r_pos hn
  have hs : scale n ≤ 2 * r n := by unfold scale; omega
  have he : scale n * 3 + ((3005 * T C n + 16 + scale n * 3) + p) ≤
      ((3005 * C + 6) * 2 + (16 + p)) * r n := by
    have h₁ := Nat.mul_le_mul_left (3005 * C + 6) hs
    have h₂ := Nat.le_mul_of_pos_right (16 + p) hr
    rw [Nat.add_mul]
    unfold T
    rw [Nat.add_mul, Nat.mul_assoc] at h₁
    rw [Nat.mul_assoc (3005 * C + 6)]
    omega
  have hlog := log_bound n
  have hp : p ≤ 2 ^ p := Nat.lt_two_pow_self.le
  have hb := (product hlog (product (product (capacity_bound C n) hlog) hp)).trans
    (Nat.pow_le_pow_right (by decide) he)
  have hn' : n ≤ 2 ^ (Nat.log 2 n + 1) :=
    (Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _)).le
  apply (Nat.pow_le_pow_left hn' _).trans
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) hb

end BDR.Sharp
