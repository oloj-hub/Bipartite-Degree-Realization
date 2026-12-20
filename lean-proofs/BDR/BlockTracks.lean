import BDR.MarkedRows
import BDR.NoExchange
import BDR.Structure

/-!
# Excluding tracks of blocks

Lift the tracks once, then read their contacts in the orientation given
by the first family. In the transposed case the reversed path has the
same visits and the sides exchange their roles. The allocation on either
side gives one occurrence per input vertex chosen for that side.
-/

namespace BDR.Sharp
open Layout Exchange Finset

private theorem occurrence_bounds {n : ℕ} (s : Finset (Fin n)) :
    Disjoint (occurrences sᶜ) (occurrences s) ∧
      (occurrences sᶜ ∪ occurrences s).card ≤ n := by
  have h : Disjoint (occurrences sᶜ) (occurrences s) := by
    apply disjoint_left.mpr
    intro v hv hu
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
    obtain ⟨j,hj,he⟩ := mem_map.mp hu
    exact mem_compl.mp hi ((Fin.valEmbedding.injective he) ▸ hj)
  refine ⟨h,?_⟩
  rw [card_union_of_disjoint h]
  simp [occurrences, card_compl]
  have bound : s.card ≤ n := by simpa using card_le_univ s
  omega

/-- The balanced grid property rules out a grid of tracks on any
partition whose adjacent blocks supply packets away from the separator. -/
theorem block_no_tracks {n m H q : ℕ} {d : Fin n → ℕ} {s : Finset (Fin n)} {M : ℤ}
    {t : Grade n} {b : Grade n → Grade m} {l u : Grade m → Grade n}
    (hn : 2 ≤ n) (hd : ∀ i, d i < n) (hm : Maximizing n M (s.val.map d) (sᶜ.val.map d))
    (hb : Monotone b) (onto : Function.Surjective b)
    (sep : ∀ i j : Grade n, GreedyContact n (rankSlack d s) i.val j.val →
      min i j ≤ t ∧ t ≤ max i j)
    (fibers : ∀ i y, b y = i ↔ l i ≤ y ∧ y ≤ u i)
    (packets : ∀ i j : Grade m, i.val+1 = j.val → i ≠ b t → j ≠ b t →
      HasSmallPacket d (vertices d (l i) (u j)) (s ∩ vertices d (l i) (u j)))
    (grid : ∀ K : MarkedGrid n H q, K.HasExchange)
    (A : Tracks (blockX b) (blockY b) (@Turn.tag n (rankSlack d s) t) H (4*(q+2))) :
    False := by
  obtain ⟨W,_,_,_,lo⟩ := expand_tracks hb A
  have hs (e : Turn n (rankSlack d s) t) : Turn.low e ≤ t ∧ t ≤ Turn.high e :=
    sep _ _ e.property.1
  have disj := Turn.separate hn hs
  have input := extendGrades_le d (fun i => (hd i).le)
  obtain ⟨hD,hcard⟩ := occurrence_bounds s
  obtain ⟨rows,cols,⟨_,walk⟩,best⟩ := hm.greedy hd
  have hc := W.contacts n (GreedyContact n (rankSlack d s)) Turn.contact
  cases hf : W.family
  · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hc
    have C := W.contactData (extendGrades d) (occurrences sᶜ) (occurrences s) disj
      fun v _ => input v
    have B := C.brackets_swap rows cols (occurrences_map d _) (occurrences_map d _) hc
    have path := (Visited.contact_path walk hc).transpose
    have pack := local_balance hb onto sep fibers packets A W lo (.inr ⟨rfl,rfl⟩) disj
    rw [union_comm] at hcard
    let K := makeMarked _ C B hD.symm hcard (fun v _ => input v) pack
    exact no_exchange (M := M) C B path (by rw [occurrences_map,occurrences_map]; exact best.transpose)
      K (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl (grid K)
  · simp only [hf, ↓reduceIte] at hc
    have C := W.contactData (extendGrades d) (occurrences s) (occurrences sᶜ) disj
      fun v _ => input v
    have B := C.brackets rows cols (occurrences_map d _) (occurrences_map d _) hc
    have path := Visited.contact_path walk hc
    have pack := local_balance hb onto sep fibers packets A W lo (.inl ⟨rfl,rfl⟩) disj
    let K := makeMarked _ C B hD hcard (fun v _ => input v) pack
    exact no_exchange (M := M) C B path (by rw [occurrences_map,occurrences_map]; exact best)
      K (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl (grid K)

end BDR.Sharp
