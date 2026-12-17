import BDR.Table
import BDR.Cost
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting the finite tests of the dynamic program

For each layer we count the product of the marked predecessor table, the
entire destination pool, the grades, and the labels. Filtering this product
by `Update` and projecting the destination gives precisely the next table.
The count allows every test to be tried, even when a search can stop early.

We separately count the codes scanned to form the pool and the entries
examined by the initial, successor, and final filters. The weighted count
below is a combinatorial bound, with no assumptions about machine costs.
-/

namespace BDR

open Finset

private theorem mul_powers {n a b x y : ℕ} (ha : a ≤ n ^ x) (hb : b ≤ n ^ y) :
    a * b ≤ n ^ (x + y) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul ha hb

private theorem grade_bound {n : ℕ} (hn : 2 ≤ n) : n + 2 ≤ n ^ 2 := by
  rw [Nat.pow_two]
  exact Nat.le_trans (by omega : n + 2 ≤ n * 2) (Nat.mul_le_mul_left n hn)

theorem label_card_le (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (Fin (n + 1) × Fin (n ^ 2 + 1) × Fin (n + 1)) ≤ n ^ 20 := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  have hg := grade_bound hn
  have h1 : n + 1 ≤ n ^ 2 := by omega
  have h2 : n ^ 2 + 1 ≤ n ^ 4 := by
    have h := grade_bound (n := n ^ 2) (by omega)
    rw [← Nat.pow_mul] at h
    exact Nat.le_trans (by omega : n ^ 2 + 1 ≤ n ^ 2 + 2) h
  exact Nat.le_trans (mul_powers h1 (mul_powers h2 h1))
    (Nat.pow_le_pow_right (by omega) (by decide))

/-- Count every input to the decoder, including rejected codes. -/
theorem Entry.code_card_le_pow (n : ℕ) (α : Type) (k : ℕ) [Fintype α]
    (hn : 2 ≤ n) (ha : Fintype.card α ≤ n ^ 20) :
    Fintype.card (Entry.Code n α k) ≤ n ^ (24 * (k + 1)) := by
  simp only [Entry.Code, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_option]
  have hg := grade_bound hn
  have h1 : n + 1 ≤ n ^ 2 := by omega
  have h2 : 2 ≤ n ^ 1 := by simpa using hn
  have hrec : (n + 1) * (Fintype.card α * 2) ≤ n ^ 23 :=
    mul_powers h1 (mul_powers ha h2)
  have hslot : (n + 1) * (Fintype.card α * 2) + 1 ≤ n ^ 24 := by
    have hpos : 0 < n ^ 23 := Nat.pow_pos (by omega)
    rw [Nat.pow_succ]
    exact Nat.le_trans (by omega : _ ≤ n ^ 23 * 2) (Nat.mul_le_mul_left _ hn)
  have hbit : 2 ≤ n ^ 24 := Nat.le_trans hn (Nat.le_pow (by decide))
  rw [Nat.pow_mul, Nat.pow_succ, Nat.mul_comm 2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hslot k) hbit

namespace Tests

variable {n : ℕ} {α : Type} [Inhabited α] [DecidableEq α] [Fintype α]

/-- Four choices in a transition from table `t` to table `t + 1`. -/
def updateCandidates (P : Tests n α) (k t : ℕ) :
    Finset (Entry n α k × Entry n α k × Grade n × α) :=
  let pool := Entry.entries n α k
  P.tabulate pool t ×ˢ (pool ×ˢ (univ ×ˢ univ))

/-- A full scan of these choices implements the successor filter. -/
theorem tabulate_succ_eq_image (P : Tests n α) (k t : ℕ) :
    P.tabulate (Entry.entries n α k) (t + 1) =
      ((P.updateCandidates k t).filter fun x =>
        P.Update x.1 x.2.1 x.2.2.1 x.2.2.2).image (fun x => x.2.1) := by
  ext s
  rw [tabulate, mem_filter, mem_image]
  constructor
  · rintro ⟨hs, r, hr, z, a, h⟩
    refine ⟨(r, s, z, a), mem_filter.mpr ⟨?_, h⟩, rfl⟩
    exact mem_product.mpr ⟨hr, mem_product.mpr
      ⟨hs, mem_product.mpr ⟨mem_univ z, mem_univ a⟩⟩⟩
  · rintro ⟨⟨r, s', z, a⟩, hx, rfl⟩
    obtain ⟨hmem, hupdate⟩ := mem_filter.mp hx
    obtain ⟨hr, hrest⟩ := mem_product.mp hmem
    exact ⟨(mem_product.mp hrest).1, r, hr, z, a, hupdate⟩

/-- All candidate update tests across the `n + 1` transitions. -/
def updateCount (P : Tests n α) (k : ℕ) : ℕ :=
  ∑ t ∈ range (n + 1), (P.updateCandidates k t).card

/-- The initial filter and each successor filter scan the pool once.
The final filter scans the last marked table. -/
def entryCount (P : Tests n α) (k : ℕ) : ℕ :=
  let pool := Entry.entries n α k
  (n + 2) * pool.card + (P.tabulate pool (n + 1)).card

/-- Charge a polynomial weight per code, entry inspection and update.
The extra factor `k + 1` allows for scans of the slots of a code. -/
def tableWork (P : Tests n α) (k : ℕ) : ℕ :=
  (Fintype.card (Entry.Code n α k) + P.entryCount k + P.updateCount k) *
    ((n + 1) ^ 3 * (k + 1))

theorem updateCandidates_card (P : Tests n α) (k t : ℕ) :
    (P.updateCandidates k t).card =
      (P.tabulate (Entry.entries n α k) t).card *
        ((Entry.entries n α k).card * ((n + 1) * Fintype.card α)) := by
  simp only [updateCandidates, card_product, card_univ, Grade, Fintype.card_fin]

theorem updateCount_le_pow (P : Tests n α) (k : ℕ) (hn : 2 ≤ n)
    (ha : Fintype.card α ≤ n ^ 20) :
    P.updateCount k ≤ n ^ (48 * (k + 1) + 24) := by
  have hg := grade_bound hn
  have h1 : n + 1 ≤ n ^ 2 := by omega
  have htable : ∀ T : Finset (Entry n α k), T.card ≤ n ^ (24 * (k + 1)) :=
    fun T => Nat.le_trans (card_le_univ T) (Entry.card_le_pow n α k 20 hn ha)
  have htrans (t : ℕ) : (P.updateCandidates k t).card ≤ n ^ (48 * (k + 1) + 22) := by
    rw [updateCandidates_card]
    exact Nat.le_trans (mul_powers (htable _) (mul_powers (htable _) (mul_powers h1 ha)))
      (Nat.pow_le_pow_right (by omega) (by omega))
  have hall := sum_le_card_nsmul (range (n + 1))
    (fun t => (P.updateCandidates k t).card) _ (fun t _ => htrans t)
  rw [card_range, smul_eq_mul] at hall
  exact Nat.le_trans hall (Nat.le_trans (mul_powers h1 (Nat.le_refl _))
    (Nat.pow_le_pow_right (by omega) (by omega)))

theorem entryCount_le_pow (P : Tests n α) (k : ℕ) (hn : 2 ≤ n)
    (ha : Fintype.card α ≤ n ^ 20) :
    P.entryCount k ≤ n ^ (24 * (k + 1) + 3) := by
  have htable : ∀ T : Finset (Entry n α k), T.card ≤ n ^ (24 * (k + 1)) :=
    fun T => Nat.le_trans (card_le_univ T) (Entry.card_le_pow n α k 20 hn ha)
  have hleft := mul_powers (grade_bound hn) (htable (Entry.entries n α k))
  have hright := htable (P.tabulate (Entry.entries n α k) (n + 1))
  have hright' := Nat.le_trans hright (Nat.pow_le_pow_right (by omega : n > 0)
    (by omega : 24 * (k + 1) ≤ 2 + 24 * (k + 1)))
  have h2 := Nat.mul_le_mul_left (n ^ (2 + 24 * (k + 1))) hn
  rw [show 24 * (k + 1) + 3 = 2 + 24 * (k + 1) + 1 by omega, Nat.pow_succ]
  unfold entryCount
  dsimp only
  omega

/-- This polynomial estimate is uniform in the number of retained slots. -/
theorem tableWork_le_pow (P : Tests n α) (k : ℕ) (hn : 2 ≤ n)
    (ha : Fintype.card α ≤ n ^ 20) :
    P.tableWork k ≤ n ^ (49 * (k + 1) + 32) := by
  have hcodes := Entry.code_card_le_pow n α k hn ha
  have hentries := P.entryCount_le_pow k hn ha
  have hupdates := P.updateCount_le_pow k hn ha
  have hg := grade_bound hn
  have hminor : 24 * (k + 1) + 3 ≤ 48 * (k + 1) + 24 := by omega
  have hc := Nat.le_trans hcodes (Nat.pow_le_pow_right (by omega : n > 0)
    (by omega : 24 * (k + 1) ≤ 48 * (k + 1) + 24))
  have he := Nat.le_trans hentries (Nat.pow_le_pow_right (by omega : n > 0) hminor)
  have htotal : Fintype.card (Entry.Code n α k) + P.entryCount k + P.updateCount k ≤
      n ^ (48 * (k + 1) + 24 + 2) := by
    rw [Nat.pow_add]
    exact Nat.le_trans (by omega : _ ≤ n ^ (48 * (k + 1) + 24) * 3)
      (Nat.mul_le_mul_left _ (by omega))
  have hcub := Nat.pow_le_pow_left (by omega : n + 1 ≤ n ^ 2) 3
  rw [← Nat.pow_mul] at hcub
  have hk : k + 1 ≤ n ^ (k + 1) := Nat.le_of_lt (Nat.lt_pow_self hn)
  exact Nat.le_trans (mul_powers htotal (mul_powers hcub hk))
    (Nat.pow_le_pow_right (by omega) (by omega))

/-- Doubling the exponent of the basic search budget still fits below
the stated outer bound. This covers the two-bag capacity. -/
theorem tableWork_le (P : Tests n α) (k : ℕ) (hn : 2 ≤ n)
    (hk : k ≤ 2 * (width n + 1) - 1) (ha : Fintype.card α ≤ n ^ 20) :
    P.tableWork k ≤ 2 ^ (2 ^ (110 * scale n)) := by
  have hbudget : n ^ ((width n + 1) * 100) ≤ 2 ^ (2 ^ (100 * scale n)) :=
    budget_le n hn
  have hs := scale_pos n
  calc
    P.tableWork k ≤ n ^ (49 * (k + 1) + 32) := P.tableWork_le_pow k hn ha
    _ ≤ n ^ (((width n + 1) * 100) * 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (n ^ ((width n + 1) * 100)) ^ 2 := Nat.pow_mul _ _ _
    _ ≤ (2 ^ (2 ^ (100 * scale n))) ^ 2 := Nat.pow_le_pow_left hbudget 2
    _ = 2 ^ (2 ^ (100 * scale n + 1)) := by rw [← Nat.pow_mul, Nat.pow_succ]
    _ ≤ 2 ^ (2 ^ (110 * scale n)) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))

theorem testCounts_le_tableWork (P : Tests n α) (k : ℕ) :
    Fintype.card (Entry.Code n α k) + P.entryCount k + P.updateCount k ≤ P.tableWork k := by
  unfold tableWork
  exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _))

theorem updateCount_le (P : Tests n α) (k : ℕ) (hn : 2 ≤ n)
    (hk : k ≤ 2 * (width n + 1) - 1) (ha : Fintype.card α ≤ n ^ 20) :
    P.updateCount k ≤ 2 ^ (2 ^ (110 * scale n)) := by
  exact Nat.le_trans (Nat.le_add_left _ _)
    (Nat.le_trans (P.testCounts_le_tableWork k) (P.tableWork_le k hn hk ha))

end Tests
end BDR
