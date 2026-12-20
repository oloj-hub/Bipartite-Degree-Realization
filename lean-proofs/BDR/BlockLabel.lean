import BDR.BlockData
import BDR.Canonical
import Mathlib.Data.Fintype.Sigma

namespace BDR.Sharp

open Finset

variable {n m : ℕ} {d : Fin n → ℕ}

/-- Enumerate the endpoints first. For each endpoint pair the admissible
subsets come from the allocation list for that interval. -/
abbrev LabelCodes (d : Fin n → ℕ) (m : ℕ) :=
  Σ i : Grade n × Grade n, ↥(allocations d (vertices d i.1 i.2)) ×
    Grade n × Fin (n ^ 2 + 1) × Grade m × Grade m × Grade n × Grade n

def labelEquiv (d : Fin n → ℕ) (m : ℕ) : BLabel d m ≃ LabelCodes d m where
  toFun x :=
    let t := x.val
    ⟨(t.lo, t.hi), ⟨t.R, mem_allocations.mpr x.property⟩, t.a, t.e, t.p, t.q, t.L, t.U⟩
  invFun c :=
    let ⟨(lo, hi), R, a, e, p, q, L, U⟩ := c
    ⟨⟨lo, hi, R.val, a, e, p, q, L, U⟩, mem_allocations.mp R.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (d : Fin n → ℕ) (m : ℕ) : Fintype (BLabel d m) :=
  Fintype.ofEquiv _ (labelEquiv d m).symm

instance (d : Fin n → ℕ) (m : ℕ) : Inhabited (BLabel d m) :=
  ⟨⟨⟨0, 0, ∅, 0, 0, 0, 0, 0, 0⟩, listed_empty d _⟩⟩

/-- The polynomially many choices of all other fields preserve the
quasipolynomial bound for the allocation list. -/
theorem label_card_le (hn : 2 ≤ n) (hm : m ≤ n) (hd : ∀ i, d i < n) :
    Fintype.card (BLabel d m) ≤ n ^ (64 * (Nat.log 2 n + 1)) := by
  have hg : n + 1 ≤ n ^ 2 := by
    rw [Nat.pow_two]
    exact le_trans (by omega : n + 1 ≤ n * 2) (Nat.mul_le_mul_left _ hn)
  have hb : m + 1 ≤ n ^ 2 := (Nat.succ_le_succ hm).trans hg
  have he : n ^ 2 + 1 ≤ n ^ 3 := by
    rw [Nat.pow_succ _ 2]
    exact le_trans (by omega : n ^ 2 + 1 ≤ n ^ 2 * 2) (Nat.mul_le_mul_left _ hn)
  rw [Fintype.card_congr (labelEquiv d m), Fintype.card_sigma]
  apply (sum_le_card_nsmul _ _ (n ^ (32 * (Nat.log 2 n + 1) + 13)) ?_).trans
  · rw [card_univ, Fintype.card_prod, Fintype.card_fin, Nat.nsmul_eq_mul]
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul hg hg)).trans
    rw [← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · intro i _
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    have h := allocations_card_le (vertices d i.1 i.2) hn hd
    apply (Nat.mul_le_mul h (Nat.mul_le_mul hg (Nat.mul_le_mul he
      (Nat.mul_le_mul hb (Nat.mul_le_mul hb (Nat.mul_le_mul hg hg)))))).trans
    simp only [← Nat.pow_add, le_refl]

end BDR.Sharp
