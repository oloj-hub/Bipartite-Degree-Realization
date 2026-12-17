import BDR.Flanks

/-!
# The input occurrences as tokens of the ordered grid

A vertex with input index `i : Fin n` becomes the token `i.val`. Thus
equal degrees keep their separate occurrences when assigned to the two
sides. Extending the grade function by zero is harmless, since every
token in the two sides belongs to the range of the original indices.
-/

namespace BDR

open Finset

variable {n : ℕ}

def extendGrades (d : Fin n → ℕ) (v : ℕ) : ℕ :=
  if h : v < n then d ⟨v, h⟩ else 0

def occurrences (s : Finset (Fin n)) : Finset ℕ :=
  s.map Fin.valEmbedding

@[simp] theorem extendGrades_val (d : Fin n → ℕ) (i : Fin n) :
    extendGrades d i.val = d i := by
  simp [extendGrades, i.isLt]

theorem extendGrades_le (d : Fin n → ℕ) (hd : ∀ i, d i ≤ n) :
    ∀ v, extendGrades d v ≤ n := by
  intro v
  unfold extendGrades
  split
  · exact hd _
  · exact Nat.zero_le _

@[simp] theorem occurrences_map (d : Fin n → ℕ) (s : Finset (Fin n)) :
    (occurrences s).val.map (extendGrades d) = s.val.map d := by
  have h : extendGrades d ∘ Fin.valEmbedding = d := funext (extendGrades_val d)
  rw [occurrences, map_val, Multiset.map_map, h]

@[simp] theorem mem_occurrences (s : Finset (Fin n)) (i : Fin n) :
    i.val ∈ occurrences s ↔ i ∈ s := by
  unfold occurrences
  rw [mem_map]
  constructor
  · rintro ⟨j, hj, e⟩
    exact Fin.ext (show j.val = i.val from e) ▸ hj
  · exact fun h => ⟨i, h, rfl⟩

theorem occurrences_lt {s : Finset (Fin n)} {v : ℕ} (hv : v ∈ occurrences s) :
    v < n := by
  obtain ⟨i, _, rfl⟩ := mem_map.mp hv
  exact i.isLt

theorem occurrences_disjoint (s : Finset (Fin n)) :
    Disjoint (occurrences s) (occurrences sᶜ) :=
  (Finset.disjoint_map Fin.valEmbedding).mpr disjoint_compl_right

theorem occurrences_union (s : Finset (Fin n)) :
    occurrences s ∪ occurrences sᶜ = range n := by
  unfold occurrences
  rw [← map_union, union_compl]
  ext v
  rw [mem_range, mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact i.isLt
  · intro h
    exact ⟨⟨v,h⟩, mem_univ _, rfl⟩

open OrderedGrid OrderedGrid.Grid

variable {N h r : ℕ} {d : Fin n → ℕ} {s : Finset (Fin n)} {G : Grid N h r}
    {isX : ℕ → Bool} {x y : ℕ → ℕ → ℕ}

/-- Normal orientation, with the row-side token set assigned to the first coordinate. -/
theorem brackets_of_contacts
    (C : G.ContactData n (extendGrades d) (occurrences s) (occurrences sᶜ) isX x y)
    (rows : ∀ b ≤ n, ∃ a ≤ n, 0 ≤ rankSlack d s a b)
    (cols : ∀ a ≤ n, ∃ b ≤ n, 0 ≤ rankSlack d s a b)
    (contacts : ∀ i j, i+1 < h → j < r → GreedyContact n (rankSlack d s) (x i j) (y i j)) :
    Brackets h r (extendGrades d) (occurrences s) (occurrences sᶜ) x y :=
  C.brackets rows cols (occurrences_map d s) (occurrences_map d sᶜ) contacts

/-- Opposite orientation, using the same contacts with their coordinates exchanged. -/
theorem brackets_of_contacts_swap
    (C : G.ContactData n (extendGrades d) (occurrences sᶜ) (occurrences s) isX x y)
    (rows : ∀ b ≤ n, ∃ a ≤ n, 0 ≤ rankSlack d s a b)
    (cols : ∀ a ≤ n, ∃ b ≤ n, 0 ≤ rankSlack d s a b)
    (contacts : ∀ i j, i+1 < h → j < r → GreedyContact n (rankSlack d s) (y i j) (x i j)) :
    Brackets h r (extendGrades d) (occurrences sᶜ) (occurrences s) x y :=
  C.brackets_swap rows cols (occurrences_map d sᶜ) (occurrences_map d s) contacts

end BDR
