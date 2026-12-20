import BDR.VisitData

namespace BDR.Sharp

open Finset

/-- Collect disjoint sets of occurrences before mapping them to grades.
This preserves multiplicities when different visits use equal grades. -/
private theorem split_visits {V : Finset GridVisit} {f : GridVisit → Finset ℕ}
    {S : Finset ℕ} (d : ℕ → ℕ) (inside : ∀ w ∈ V, f w ⊆ S)
    (sep : (V : Set GridVisit).PairwiseDisjoint f) :
    ∃ U T : Multiset ℕ, S.val.map d = U + T ∧
      ∀ z, Exchange.excess U z = ∑ w ∈ V, Exchange.excess ((f w).val.map d) z := by
  have sub : (V.biUnion f).val.map d ≤ S.val.map d :=
    Multiset.map_le_map (val_le_iff.mpr (biUnion_subset.mpr inside))
  obtain ⟨T, hT⟩ := exists_add_of_le sub
  refine ⟨_, T, hT, fun z => ?_⟩
  simp only [Exchange.excess, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
  exact sum_biUnion sep

/-- Swap all the selected occurrences at once. At every threshold the two
changes in excess have opposite signs. -/
theorem visit_swap {V : Finset GridVisit} {p : GridVisit → GridSelection}
    {R S : Finset ℕ} {d : ℕ → ℕ}
    (inside : ∀ w ∈ V, (p w).up ⊆ S ∧ (p w).down ⊆ R)
    (sep : ∀ w ∈ V, ∀ v ∈ V, w ≠ v →
      Disjoint ((p w).up ∪ (p w).down) ((p v).up ∪ (p v).down)) :
    ∃ A B : Multiset ℕ, A + B = R.val.map d + S.val.map d ∧
      (∀ z, Exchange.excess A z - Exchange.excess (R.val.map d) z = ∑ w ∈ V, delta d (p w) z) ∧
      (∀ z, Exchange.excess B z - Exchange.excess (S.val.map d) z = -(∑ w ∈ V, delta d (p w) z)) := by
  obtain ⟨U, S', hS, hu⟩ := split_visits (V := V) (f := fun w => (p w).up) d
    (fun w hw => (inside w hw).1) (fun w hw v hv hne =>
      (sep w hw v hv hne).mono subset_union_left subset_union_left)
  obtain ⟨D, R', hR, hd⟩ := split_visits (V := V) (f := fun w => (p w).down) d
    (fun w hw => (inside w hw).2) (fun w hw v hv hne =>
      (sep w hw v hv hne).mono subset_union_right subset_union_right)
  refine ⟨U + R', D + S', ?_, ?_, ?_⟩
  · rw [hR, hS]
    ac_rfl
  · intro z
    rw [hR, Exchange.excess_add, Exchange.excess_add, hu, hd]
    simp only [delta, sum_sub_distrib]
    omega
  · intro z
    rw [hS, Exchange.excess_add, Exchange.excess_add, hu, hd]
    simp only [delta, sum_sub_distrib]
    omega

end BDR.Sharp
