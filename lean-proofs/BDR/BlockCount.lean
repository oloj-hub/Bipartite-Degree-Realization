import BDR.BlockLabel
import BDR.SharpCodes

/-!
# Counting all block tables

The same bound applies for every choice of the number of blocks.
Two extra units in the exponent coefficient cover the n + 1 choices.
-/

namespace BDR.Sharp

open Finset

/-- Enumerating the codes visits every possible entry exactly once. -/
theorem unique_block_code {n m k : ℕ} {d : Fin n → ℕ} (e : Entry m (BLabel d m) k) :
    ∃! c : Entry.Code m (BLabel d m) k, Entry.decode c = some e :=
  ⟨e.encode, Entry.decode_encode e, fun _ h => (Entry.decode_eq_some_iff.mp h).symm⟩

/-- The sum counts ordered pairs of codes in each table, including
codes that fail to decode. The factor following the sum allows
quasipolynomial work per pair. -/
theorem all_codes_bound (C p : ℕ) :
    ∃ B : ℕ, ∀ {n : ℕ} (d : Fin n → ℕ), 2 ≤ n → (∀ v, d v < n) →
      (∑ m ∈ range (n+1), Fintype.card (Entry.Code m (BLabel d m) (capacity C n)) ^ 2) *
        n ^ (p * (Nat.log 2 n + 1)) ≤ 2 ^ (2 ^ (B * r n)) := by
  obtain ⟨B, hB⟩ := code_bound C (p + 2)
  refine ⟨B, ?_⟩
  intro n d hn hd
  have h : n + 1 ≤ n ^ 2 := by
    rw [Nat.pow_two]
    exact le_trans (by omega : n + 1 ≤ n * 2) (Nat.mul_le_mul_left _ hn)
  have overhead : n ^ (p * (Nat.log 2 n + 1)) * (n + 1) ≤
      n ^ ((p + 2) * (Nat.log 2 n + 1)) := by
    apply (Nat.mul_le_mul_left _ h).trans
    rw [← Nat.pow_add, Nat.add_mul p]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos n)
  rw [Nat.mul_assoc, Finset.sum_mul]
  refine (sum_le_card_nsmul _ _ (2 ^ (2 ^ (B * r n))) ?_).trans ?_
  · intro m hm
    have hm' : m ≤ n := Nat.le_of_lt_succ (mem_range.mp hm)
    exact (Nat.mul_le_mul_left _ overhead).trans
      (hB (BLabel d m) hn hm' (label_card_le hn hm' hd))
  · rw [card_range, Nat.nsmul_eq_mul, Nat.mul_comm (n+1)]

end BDR.Sharp
