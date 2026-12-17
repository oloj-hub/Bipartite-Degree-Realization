import BDR.DecodeWork
import BDR.TableCost

/-!
# Cost of preparing the table

We pay for an input scan, one scan per grade and all the inner steps of
the short-code decoder. The enumeration visits the rejected codes too.
-/

namespace BDR

variable {n k : ℕ}

theorem preparation_bound (α : Type) [Fintype α] (hn : 2 ≤ n)
    (hk : k ≤ n) (hw : k ≤ 2 * (width n + 1) - 1) (ha : Fintype.card α ≤ n ^ 20) :
    n + (n+1)*n + Fintype.card (Entry.Code n α k) * Entry.decodeWork n k ≤
      2 ^ (2 ^ (100 * scale n)) := by
  have hp : 0 < n := by omega
  have hc := Nat.mul_le_mul (Entry.code_card_le_pow n α k hn ha)
    (Nat.le_of_succ_le (Entry.decodeWork_add_one_le_pow hn hk))
  rw [← Nat.pow_add] at hc
  have h₁ : n ≤ n ^ (24 * (k+1) + 12) := Nat.le_pow (by omega)
  have h₂ : (n+1)*n ≤ n ^ (24 * (k+1) + 12) := by
    have hs : n + 1 ≤ n ^ 2 := by
      rw [Nat.pow_two]
      exact le_trans (by omega : n + 1 ≤ n * 2) (Nat.mul_le_mul_left n hn)
    have hl := Nat.mul_le_mul_right n hs
    rw [← Nat.pow_succ] at hl
    exact hl.trans (Nat.pow_le_pow_right hp (by omega))
  have h₃ : 3 ≤ n ^ 2 := le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_left hn 2)
  apply Nat.le_trans _ (budget_le n hn)
  apply Nat.le_trans _ (Nat.pow_le_pow_right hp
    (by omega : 24 * (k+1) + 12 + 2 ≤ (width n + 1) * 100))
  rw [Nat.pow_add]
  exact Nat.le_trans (by omega : _ ≤ n ^ (24 * (k+1) + 12) * 3) (Nat.mul_le_mul_left _ h₃)

end BDR
