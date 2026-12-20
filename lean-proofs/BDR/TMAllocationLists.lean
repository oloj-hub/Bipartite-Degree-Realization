import BDR.TMPacket

/-!
# A list implementation of the allocation recursion

For a list without repeated vertices, adding the next vertex on either
side gives two disjoint lists. This lets the cardinality bound for the
abstract family control the actual stored list at every stage.
-/

namespace BDR.Machine
open Sharp Finset

variable {n : ℕ} {d : Fin n → ℕ}

def allocationList (d : Fin n → ℕ) : List (Fin n) → List (Finset (Fin n))
  | [] => [∅]
  | x :: xs =>
    let l := allocationList d xs
    (l ++ l.map (insert x)).filter (fun s => decide (Listed d (insert x xs.toFinset) s))

theorem allocationList_eq (d : Fin n → ℕ) (xs : List (Fin n)) :
    (allocationList d xs).toFinset = buildAllocations d xs := by
  induction xs with
  | nil => simp [allocationList,buildAllocations]
  | cons x xs ih =>
    rw [allocationList,buildAllocations,extendAllocations,← ih]
    ext s
    simp [or_and_right]

theorem mem_allocationList {xs : List (Fin n)} {s : Finset (Fin n)} :
    s ∈ allocationList d xs ↔ Listed d xs.toFinset s := by
  rw [← List.mem_toFinset,allocationList_eq,mem_buildAllocations]

theorem allocationList_nodup (d : Fin n → ℕ) {xs : List (Fin n)} (nd : xs.Nodup) :
    (allocationList d xs).Nodup := by
  induction xs with
  | nil => simp [allocationList]
  | cons x xs ih =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp nd
    have h := ih hd
    have no (s) (hs : s ∈ allocationList d xs) : x ∉ s := by
      intro m
      exact hx (List.mem_toFinset.mp ((mem_allocationList.mp hs).1 m))
    rw [allocationList]
    apply List.Nodup.filter
    refine List.nodup_append.mpr ⟨h,h.map_on ?_,?_⟩
    · intro s hs t ht eq
      simpa only [erase_insert (no s hs),erase_insert (no t ht)] using
        congrArg (fun z : Finset (Fin n) => z.erase x) eq
    · intro s hs t ht eq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
      exact no s hs (eq.symm ▸ mem_insert_self _ _)

theorem mask_bound (s : Finset (Fin n)) : (mask s).length ≤ 3*n := by
  apply (vec_bound _ (u := 1) ?_).trans
  · rw [List.length_ofFn]
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  by_cases h : i ∈ s <;> simp [h]

theorem allocationList_length (hn : 2 ≤ n) (hd : ∀ i, d i < n)
    {xs : List (Fin n)} (nd : xs.Nodup) :
    (serial mask (allocationList d xs)).length ≤
      (2 * (3*n) + 1) * n ^ (32 * (Nat.log 2 n + 1)) := by
  apply (serial_bound _ _ (fun x _ => mask_bound x)).trans
  rw [← List.toFinset_card_of_nodup (allocationList_nodup d nd),allocationList_eq]
  exact Nat.mul_le_mul_left _ (buildAllocations_card_le xs hn hd)

end BDR.Machine
