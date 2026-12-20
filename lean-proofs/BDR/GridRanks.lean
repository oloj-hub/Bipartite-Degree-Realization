import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-!
# Exceptional children in the interval construction

Call a child exceptional in a ranking only if at most four children,
including itself, have at least its score. This treats tied children
symmetrically. A nonexceptional child has four other witnesses.
-/

namespace BDR.Sharp
open Finset

variable {A : ℕ}

def AmongFour (score : Fin A → ℕ) (j : Fin A) : Prop :=
  (univ.filter fun k => score j ≤ score k).card ≤ 4

instance (score : Fin A → ℕ) (j : Fin A) : Decidable (AmongFour score j) := by
  unfold AmongFour
  infer_instance

def RankBad (P : ℕ → Fin A → ℕ) (H i : ℕ) (j : Fin A) : Prop :=
  0 < i ∧ i+1 < H ∧ (AmongFour (P (i-1)) j ∨ AmongFour (P (i+1)) j ∨
    AmongFour (fun k => min (P (i-1) k) (P (i+1) k)) j)

instance (P : ℕ → Fin A → ℕ) (H i : ℕ) (j : Fin A) : Decidable (RankBad P H i j) := by
  unfold RankBad
  infer_instance

def qualifying (P : ℕ → Fin A → ℕ) (i Z : ℕ) : Finset (Fin A) :=
  univ.filter fun k => Z ≤ P (i-1) k ∧ Z ≤ P (i+1) k

def Isolated (P : ℕ → Fin A → ℕ) (i Z : ℕ) (j : Fin A) : Prop :=
  j ∈ qualifying P i Z ∧ (((qualifying P i Z).filter (· < j)).card < 2 ∨
    ((qualifying P i Z).filter (j < ·)).card < 2)

instance (P : ℕ → Fin A → ℕ) (i Z : ℕ) (j : Fin A) : Decidable (Isolated P i Z j) := by
  unfold Isolated
  infer_instance

private theorem amongFour_bound (score : Fin A → ℕ) :
    (univ.filter (AmongFour score)).card ≤ 4 := by
  let F := univ.filter (AmongFour score)
  rcases F.eq_empty_or_nonempty with e | h
  · change F.card ≤ _
    simp [e]
  obtain ⟨j, hj, min⟩ := F.exists_min_image score h
  have le : (univ.filter fun k => score j ≤ score k).card ≤ 4 := (mem_filter.mp hj).2
  exact (card_le_card fun k hk => mem_filter.mpr ⟨mem_univ _, min k hk⟩).trans le

theorem rankBad_bound (P : ℕ → Fin A → ℕ) (H i : ℕ) :
    (univ.filter (RankBad P H i)).card ≤ 12 := by
  let L := univ.filter (AmongFour (P (i-1)))
  let R := univ.filter (AmongFour (P (i+1)))
  let M := univ.filter (AmongFour fun k => min (P (i-1) k) (P (i+1) k))
  have sub : univ.filter (RankBad P H i) ⊆ L ∪ (R ∪ M) := by
    intro j hj
    simpa only [L, R, M, mem_union, mem_filter, mem_univ, true_and] using
      (mem_filter.mp hj).2.2.2
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (amongFour_bound _) ((card_union_le _ _).trans
    (Nat.add_le_add (amongFour_bound _) (amongFour_bound _)))

private theorem first_two {α : Type*} [LinearOrder α] (S : Finset α) :
    (S.filter fun j => (S.filter (· < j)).card < 2).card ≤ 2 := by
  let L := S.filter fun j => (S.filter (· < j)).card < 2
  change L.card ≤ 2
  rcases L.eq_empty_or_nonempty with e | h
  · simp [e]
  have hj := L.max'_mem h
  have few := (mem_filter.mp hj).2
  have sub : L.erase (L.max' h) ⊆ S.filter (· < L.max' h) := by
    intro k hk
    obtain ⟨ne, mem⟩ := mem_erase.mp hk
    exact mem_filter.mpr ⟨(mem_filter.mp mem).1, lt_of_le_of_ne (L.le_max' k mem) ne⟩
  rw [← card_erase_add_one hj]
  exact Nat.succ_le_of_lt ((card_le_card sub).trans_lt few)

theorem isolated_bound (P : ℕ → Fin A → ℕ) (i Z : ℕ) :
    (univ.filter (Isolated P i Z)).card ≤ 4 := by
  let S := qualifying P i Z
  let L := S.filter fun j => (S.filter (· < j)).card < 2
  let R := S.filter fun j => (S.filter (j < ·)).card < 2
  have sub : univ.filter (Isolated P i Z) ⊆ L ∪ R := by
    intro j hj
    obtain ⟨mem, h|h⟩ := (mem_filter.mp hj).2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,h⟩)
  have last : R.card ≤ 2 := first_two (α := (Fin A)ᵒᵈ) S
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (first_two S) last))

/-- Four witnesses in increasing column order, excluding the selected child. -/
theorem four_of_not_amongFour {score : Fin A → ℕ} {j : Fin A}
    (h : ¬ AmongFour score j) : ∃ f : Fin 4 ↪o Fin A, ∀ t, score j ≤ score (f t) := by
  let F := univ.filter fun k => score j ≤ score k
  have hj : j ∈ F := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
  have many : 4 < F.card := lt_of_not_ge h
  have enough : 4 ≤ (F.erase j).card := by
    have := card_erase_add_one hj
    omega
  let e := Fin.castLEOrderEmb enough
  refine ⟨e.trans ((F.erase j).orderEmbOfFin rfl), fun t => ?_⟩
  exact (mem_filter.mp (mem_of_mem_erase ((F.erase j).orderEmbOfFin_mem rfl (e t)))).2

end BDR.Sharp
