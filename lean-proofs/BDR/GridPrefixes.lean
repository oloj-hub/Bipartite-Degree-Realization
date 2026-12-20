import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distinct totals from separated packet scales

At each scale choose a prefix of the reserved packet pairs. If two
prefix vectors differ, one extra term at the highest differing scale
outweighs every term at all lower scales combined.
-/

open Finset
namespace BDR.Sharp.Packet

variable {m k T Z : ℕ} {u : Fin m → ℕ} {d : Fin m × Fin k → ℕ}

/-- The exponent of a bin is a binary logarithm, so successive retained
bins have exponents differing by at least T. -/
structure Bins (T Z : ℕ) (u : Fin m → ℕ) (d : Fin m × Fin k → ℕ) : Prop where
  limit : 2 * (m*k) ≤ 2^T
  sep : ∀ i j, i < j → u i + T ≤ u j
  top : ∀ i, u i ≤ Z
  gains : ∀ t, 2^(u t.1) < 2*d t ∧ d t ≤ 2^(u t.1)

abbrev Word (m k : ℕ) := Fin m → Fin (k+1)

def term (d : Fin m × Fin k → ℕ) (x : Word m k) (t : Fin m × Fin k) : ℕ :=
  if t.2.val < (x t.1).val then d t else 0

def total (d : Fin m × Fin k → ℕ) (x : Word m k) : ℕ := ∑ t, term d x t

def totals (d : Fin m × Fin k → ℕ) : Finset ℕ := univ.image (total d)

theorem term_le (x : Word m k) (t : Fin m × Fin k) : term d x t ≤ d t := by
  unfold term
  split <;> omega

variable (h : Bins T Z u d)
include h

private theorem dominant {x y : Word m k} {i : Fin m} (hi : y i < x i)
    (same : ∀ j, i < j → x j = y j) : total d y < total d x := by
  let j : Fin k := ⟨(y i).val, by omega⟩
  let a := (i,j)
  let N := m*k
  have hp : 0 < N := Nat.mul_pos (Nat.zero_lt_of_lt i.isLt) (Nat.zero_lt_of_lt j.isLt)
  have hx : term d x a = d a := if_pos hi
  have hy : term d y a = 0 := if_neg (lt_irrefl _)
  let f (t : Fin m × Fin k) := if t = a then d a else 0
  have point (t : Fin m × Fin k) :
      2*N * (term d y t + f t) ≤ 2*N * term d x t + 2^(u i) := by
    by_cases he : t = a
    · subst t
      simp [hx, hy, f]
    rw [show f t = 0 from if_neg he, Nat.add_zero]
    rcases lt_or_ge t.1 i with lt|ge
    · have small := (term_le (d := d) y t).trans (h.gains t).2
      calc
        _ ≤ 2^T * 2^(u t.1) := Nat.mul_le_mul h.limit small
        _ ≤ 2^(u i) := by
          rw [← Nat.pow_add, Nat.add_comm]
          exact Nat.pow_le_pow_right (by decide) (h.sep _ _ lt)
        _ ≤ _ := Nat.le_add_left _ _
    · have xy : y t.1 ≤ x t.1 := by
        rcases ge.eq_or_lt with e | e
        · rw [← e]; exact hi.le
        · rw [same _ e]
      have le : term d y t ≤ term d x t := by
        have := Fin.le_def.mp xy
        unfold term
        split <;> split <;> omega
      exact (Nat.mul_le_mul_left _ le).trans (Nat.le_add_right _ _)
  have sum := sum_le_sum (s := univ) (fun t _ => point t)
  have sf : ∑ t, f t = d a := by simp [f]
  rw [← mul_sum, sum_add_distrib, sf, sum_add_distrib, ← mul_sum,
    sum_const, Nat.nsmul_eq_mul, card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at sum
  change 2*N * (total d y + d a) ≤ 2*N * total d x + N * 2^u i at sum
  have big : 2^u i < 2*d a := (h.gains a).1
  have strict := Nat.mul_lt_mul_of_pos_left big hp
  apply Nat.lt_of_mul_lt_mul_left (a := 2*N)
  nlinarith only [sum, strict]

theorem Bins.injective : Function.Injective (total d) := by
  intro x y eq
  by_contra ne
  let S := univ.filter (fun i => x i ≠ y i)
  have hs : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let i := S.max' hs
  have diff := (mem_filter.mp (S.max'_mem hs)).2
  have same (j : Fin m) (lt : i < j) : x j = y j := by
    by_contra neq
    exact lt.not_ge (S.le_max' j (mem_filter.mpr ⟨mem_univ _, neq⟩))
  rcases lt_or_gt_of_ne diff with lt|gt
  · exact (dominant h lt (fun j hj => (same j hj).symm)).ne eq
  · exact (dominant h gt same).ne eq.symm

theorem Bins.card : (totals d).card = (k+1)^m := by
  rw [totals, card_image_of_injective _ h.injective, card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

theorem Bins.cost : ∑ t, d t ≤ m*k*2^Z := by
  have hi (t) (_ : t ∈ univ) : d t ≤ 2^Z :=
    (h.gains t).2.trans (Nat.pow_le_pow_right (by decide) (h.top _))
  simpa only [Nat.nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin] using
    sum_le_card_nsmul univ d (2^Z) hi

theorem Bins.bound {a : ℕ} (ha : a ∈ totals d) : a ≤ m*k*2^Z := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp ha
  exact (sum_le_sum (fun t _ => term_le x t)).trans h.cost

end BDR.Sharp.Packet
