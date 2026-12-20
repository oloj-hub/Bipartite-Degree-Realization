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

end BDR
