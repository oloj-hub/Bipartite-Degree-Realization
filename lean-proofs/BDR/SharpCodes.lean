import BDR.Enumerate
import BDR.Tests
import BDR.SharpBudget
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Counting the codes in the block search

Each retained block occupies a single slot with a
label from a quasipolynomial alphabet. The bound counts ordered pairs of
codes and allows an additional quasipolynomial factor per pair.
-/

namespace BDR.Sharp

private theorem slot_bound {n m s : ℕ} (hn : 2 ≤ n) (hm : m ≤ n)
    (hs : s ≤ n ^ (64 * (Nat.log 2 n + 1))) :
    (m + 1) * (s * 2) + 1 ≤ n ^ (68 * (Nat.log 2 n + 1)) := by
  have hg : m + 1 ≤ n ^ 2 := by
    rw [Nat.pow_two]
    exact le_trans (by omega : m + 1 ≤ n * 2) (Nat.mul_le_mul_left _ hn)
  let e := 2 + (64 * (Nat.log 2 n + 1) + 1)
  have hp : 0 < n := by omega
  have h : (m + 1) * (s * 2) ≤ n ^ e := by
    unfold e
    rw [Nat.pow_add, Nat.pow_succ _ (64 * _)]
    exact Nat.mul_le_mul hg (Nat.mul_le_mul hs hn)
  have he : 0 < n ^ e := Nat.pow_pos hp
  calc
    _ ≤ n ^ e * 2 := by omega
    _ ≤ n ^ (e + 1) := by rw [Nat.pow_succ]; exact Nat.mul_le_mul_left _ hn
    _ ≤ _ := Nat.pow_le_pow_right hp (by unfold e; omega)

/-- Allow one extra slot for the initial bit of the code. -/
private theorem block_codes_le {n m : ℕ} (α : Type) [Fintype α] (k : ℕ)
    (hn : 2 ≤ n) (hm : m ≤ n)
    (ha : Fintype.card α ≤ n ^ (64 * (Nat.log 2 n + 1))) :
    Fintype.card (Entry.Code m α k) ≤ n ^ ((k + 1) * (Nat.log 2 n + 1) * 68) := by
  simp only [Entry.Code, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_option]
  have bit : 2 ≤ n ^ (68 * (Nat.log 2 n + 1)) := hn.trans (Nat.le_pow (by omega))
  rw [show (k + 1) * (Nat.log 2 n + 1) * 68 =
    (68 * (Nat.log 2 n + 1)) * (k + 1) by ac_rfl, Nat.pow_mul, Nat.pow_succ _ k,
    Nat.mul_comm 2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (slot_bound hn hm ha) k) bit

/-- The exponent constant is uniform in the number of blocks and
the choice of the label alphabet. -/
theorem code_bound (C p : ℕ) :
    ∃ B : ℕ, ∀ {n m : ℕ} (α : Type) [Fintype α], 2 ≤ n → m ≤ n →
      Fintype.card α ≤ n ^ (64 * (Nat.log 2 n + 1)) →
      Fintype.card (Entry.Code m α (capacity C n)) ^ 2 * n ^ (p * (Nat.log 2 n + 1)) ≤
        2 ^ (2 ^ (B * r n)) := by
  obtain ⟨B,hB⟩ := budget C (136 + p)
  refine ⟨B, ?_⟩
  intro n m α inst hn hm ha
  have hc := block_codes_le α (capacity C n) hn hm ha
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc 2)).trans
  rw [← Nat.pow_mul, ← Nat.pow_add]
  apply le_trans _ (hB n hn)
  apply Nat.pow_le_pow_right (by omega)
  rw [Nat.mul_assoc _ 68 2, Nat.mul_add _ 136 p]
  apply Nat.add_le_add_left
  rw [Nat.mul_comm p, Nat.mul_assoc]
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

end BDR.Sharp
