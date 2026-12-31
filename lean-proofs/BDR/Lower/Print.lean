import BDR.Lower.PrintOrder

/-! # Printing the multiset of degrees -/

namespace BDR.Lower
open BDR.Machine Multiset

theorem entries_get (l : List ℕ) : entries l.get Finset.univ = (l : Multiset ℕ).map Int.ofNat := by
  unfold entries
  rw [Finset.val_univ_fin,← show ((List.finRange l.length : Multiset _).map l.get) =
    (l : Multiset ℕ) by rw [map_coe,List.map_get_finRange],map_map]
  rfl

theorem Boards.Valid.output_size {w : Boards} (h : w.Valid) :
    2 ≤ num w.output ∧ ∀ x ∈ w.output, 0 ≤ x ∧ x < num w.output := by
  obtain ⟨u,v,_,hu,hv,_⟩ := h.info
  have q := h.tips.1.capacity
  have t := h.sizes.1
  simp only [output,degrees,num_add,num_rev,u,v]
  refine ⟨by omega,?_⟩
  intro x hx
  rcases mem_add.mp hx with a|b
  · obtain ⟨y,hy,rfl⟩ := mem_map.mp a
    have := hu y hy
    omega
  · obtain ⟨y,hy,rfl⟩ := mem_map.mp b
    have := hv y hy
    omega

/-- The construction uses integer coordinates. Every output entry
is nonnegative, so conversion to natural numbers loses nothing. -/
def Boards.degreesFor (w : Boards) : Multiset ℕ := w.output.map Int.toNat

theorem Boards.Valid.list_spec {w : Boards} (h : w.Valid) {l : List ℕ}
    (hl : (l : Multiset ℕ) = w.degreesFor) :
    entries l.get Finset.univ = w.output ∧ valid l.get := by
  obtain ⟨n,b⟩ := h.output_size
  have e : entries l.get Finset.univ = w.output := by
    rw [entries_get, hl, degreesFor, map_map]
    exact (map_congr rfl (fun x hx => show (x.toNat : ℤ) = id x from
      Int.toNat_of_nonneg (b x hx).1)).trans (map_id _)
  rw [← e, num_entries, Finset.card_univ, Fintype.card_fin] at b n
  refine ⟨e, by omega, ?_, Boards.output_graphical h e⟩
  intro i
  have m := b (l.get i) (mem_map.mpr ⟨i, by simp, rfl⟩)
  omega

/-- Give the machine a specified output order. The preliminary
enumeration of the multiset may have any order. -/
theorem print_boards (w : Source → Boards) (cw : GenBoards source w)
    (hw : ∀ i, (w i).Valid) :
    prints (fun i => (w i).degreesFor.sort (· ≤ ·)) := by
  obtain ⟨d,h,e⟩ := cw.output
  have m := h.map (fun _ => BDR.Machine.num) (fun _ => Int.toNat)
    (fun _ _ _ a => (ZVal.of_can a).pos.can)
  have eq (i : Source) : ((d i).map Int.toNat : Multiset ℕ) = (w i).degreesFor := by
    exact congrArg (Multiset.map Int.toNat) (e i)
  have sorted := sort_degrees m (fun i => ((hw i).list_spec (eq i)).2.2.1)
  apply print_list
  · exact sorted.congr (fun i => congrArg (fun b : Multiset ℕ => b.sort (· ≤ ·)) (eq i))
  · exact fun i => ((hw i).list_spec (Multiset.sort_eq _ _)).2.2.1

end BDR.Lower
