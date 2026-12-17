import BDR.Bounds
import BDR.PublicPath

/-!
# From the table size to a numerical work bound

There are at most `n ^ (24 * (k + 1))` entries for a label alphabet of
size at most `n ^ 20`. Counting pairs of entries doubles that exponent.
The remaining factors and the extra choices contribute at most 33.
-/

namespace BDR

private theorem extra_choice {n a d : ℕ} (hn : 2 ≤ n) (ha : a ≤ n ^ d) :
    a + 1 ≤ n ^ (d + 1) := by
  rw [Nat.pow_succ]
  have hp : 0 < n ^ d := Nat.pow_pos (by omega)
  exact Nat.le_trans (by omega : a + 1 ≤ n ^ d * 2) (Nat.mul_le_mul_left _ hn)

private theorem product_bound {n a b x y : ℕ} (ha : a ≤ n ^ x) (hb : b ≤ n ^ y) :
    a * b ≤ n ^ (x + y) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul ha hb

theorem work_le (n k : ℕ) (α : Type) [Fintype α] (hn : 2 ≤ n)
    (hk : k ≤ width n) (ha : Fintype.card α ≤ n ^ 20) :
    (n + 2) * (Fintype.card (Entry n α k) + 1) ^ 2 * (n + 1) *
      (Fintype.card α + 1) * (n + 1) ^ 3 ≤ 2 ^ (2 ^ (100 * scale n)) := by
  have h2 : n + 2 ≤ n ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans (by omega : n + 2 ≤ n * 2) (Nat.mul_le_mul_left n hn)
  have h1 : n + 1 ≤ n ^ 2 := by omega
  have hpair := Nat.pow_le_pow_left (extra_choice hn (Entry.card_le_pow n α k 20 hn ha)) 2
  have hcube := Nat.pow_le_pow_left h1 3
  rw [← Nat.pow_mul] at hpair hcube
  have hwork := product_bound
    (product_bound (product_bound (product_bound h2 hpair) h1) (extra_choice hn ha)) hcube
  apply Nat.le_trans hwork
  apply Nat.le_trans _ (budget_le n hn)
  exact Nat.pow_le_pow_right (by omega) (by omega)

end BDR
