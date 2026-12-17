import BDR.Pathwidth

/-!
# Contracting bags and restoring the diagonal grade

The union of the bag intervals of a connected set of vertices is an
interval. Apply this separately to the fibers over the non-diagonal
grades. Grades outside the image use a single additional bag each.
-/

namespace BDR

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ}

/-- If two adjacent vertices both miss a particular bag, they occur
on the same side of that bag. -/
private theorem adjacent_same_side {bags : Fin m → Finset V}
    (dec : IsPathDecomposition G bags) (j : Fin m) {a b : V}
    (ha : a ∉ bags j) (hb : b ∉ bags j) (hab : G.Adj a b) :
    (∃ i, i ≤ j ∧ a ∈ bags i) ↔ (∃ i, i ≤ j ∧ b ∈ bags i) := by
  obtain ⟨l, hla, hlb⟩ := dec.edge hab
  rcases le_total l j with h | h
  · exact iff_of_true ⟨l, h, hla⟩ ⟨l, h, hlb⟩
  · constructor
    · rintro ⟨i, hi, hai⟩
      exact (ha (dec.interval hi h hai hla)).elim
    · rintro ⟨i, hi, hbi⟩
      exact (hb (dec.interval hi h hbi hlb)).elim

/-- Map the bags along `f`, add `t` throughout, and make one private bag
for each missing vertex. Connectivity of each fiber other than the one
over `t` is expressed by constancy of predicates along its edges. -/
theorem HasPathwidthAtMost.contract [Fintype V] [Fintype W]
    (hw : HasPathwidthAtMost G k) (f : V → W) (t : W)
    (fiber : ∀ (v w : V), f v = f w → f v ≠ t → ∀ P : V → Prop,
      (∀ a b, f a = f v → f b = f v → G.Adj a b → (P a ↔ P b)) → (P v ↔ P w))
    (edges : ∀ u v, H.Adj u v → u = t ∨ v = t ∨
      ∃ a b, f a = u ∧ f b = v ∧ G.Adj a b) : HasPathwidthAtMost H (k+1) := by
  classical
  obtain ⟨m,bags,dec,bound⟩ := hw
  let e := Fintype.equivFin W
  let extra (j : ℕ) := Finset.univ.filter fun v => m + (e v).val = j ∧ v ∉ Set.range f
  let core (j : Fin (m + Fintype.card W)) :=
    if hj : j.val < m then (bags ⟨j.val,hj⟩).image f else extra j.val
  let out (j : Fin (m + Fintype.card W)) := insert t (core j)
  have fixed (j) : t ∈ out j := Finset.mem_insert_self _ _
  have lift {a : V} {i : Fin m} (ha : a ∈ bags i) : f a ∈ out (i.castAdd (Fintype.card W)) := by
    apply Finset.mem_insert_of_mem
    simp only [core, Fin.val_castAdd, dif_pos i.isLt]
    exact Finset.mem_image.mpr ⟨a,ha,rfl⟩
  have cover (v : W) : ∃ j, v ∈ out j := by
    by_cases h : v ∈ Set.range f
    · obtain ⟨a,rfl⟩ := h
      obtain ⟨j,hj⟩ := dec.cover a
      exact ⟨_,lift hj⟩
    · refine ⟨⟨m+(e v).val, Nat.add_lt_add_left (e v).isLt m⟩,
        Finset.mem_insert_of_mem ?_⟩
      simp only [core, dif_neg (not_lt_of_ge (Nat.le_add_right m (e v).val))]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,h⟩
  have original {v : W} {j : Fin (m + Fintype.card W)}
      (hv : v ∈ Set.range f) (hj : v ∈ core j) :
      ∃ hj' : j.val < m, ∃ a ∈ bags ⟨j.val,hj'⟩, f a = v := by
    unfold core at hj
    split at hj
    · exact ⟨by assumption,Finset.mem_image.mp hj⟩
    · exact ((Finset.mem_filter.mp hj).2.2 hv).elim
  have unique {v : W} {j : Fin (m + Fintype.card W)}
      (hv : v ∉ Set.range f) (hj : v ∈ core j) : m + (e v).val = j.val := by
    unfold core at hj
    split at hj
    · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hj
      exact (hv ⟨a,ha⟩).elim
    · exact (Finset.mem_filter.mp hj).2.1
  refine ⟨_,out,⟨cover,?_,?_⟩,?_⟩
  · intro u v huv
    rcases edges u v huv with rfl | rfl | ⟨a,b,rfl,rfl,hab⟩
    · obtain ⟨j,hj⟩ := cover v
      exact ⟨j,fixed j,hj⟩
    · obtain ⟨j,hj⟩ := cover u
      exact ⟨j,hj,fixed j⟩
    · obtain ⟨j,hja,hjb⟩ := dec.edge hab
      exact ⟨_,lift hja,lift hjb⟩
  · intro v i j l hij hjl hi hl
    by_cases vt : v = t
    · exact vt.symm ▸ fixed j
    have hi' : v ∈ core i := (Finset.mem_insert.mp hi).resolve_left vt
    have hl' : v ∈ core l := (Finset.mem_insert.mp hl).resolve_left vt
    by_cases hv : v ∈ Set.range f
    · obtain ⟨i₀,a,hai,ha⟩ := original hv hi'
      obtain ⟨l₀,b,hbl,hb⟩ := original hv hl'
      have j₀ : j.val < m := lt_of_le_of_lt (Fin.le_def.mp hjl) l₀
      let mid : Fin m := ⟨j.val,j₀⟩
      apply Finset.mem_insert_of_mem
      unfold core
      rw [dif_pos j₀]
      by_contra absent
      have missing (x : V) (hx : f x = f a) : x ∉ bags mid :=
        fun hm => absent (Finset.mem_image.mpr ⟨x,hm,hx.trans ha⟩)
      let left (x : V) := ∃ s, s ≤ mid ∧ x ∈ bags s
      have agree : left a ↔ left b := by
        apply fiber a b (ha.trans hb.symm) (ha.symm ▸ vt) left
        intro p q hp hq hpq
        exact adjacent_same_side dec mid (missing p hp) (missing q hq) hpq
      have before : left a := ⟨⟨i.val,i₀⟩, Fin.le_def.mpr (Fin.le_def.mp hij),hai⟩
      obtain ⟨s,hs,hbs⟩ := agree.mp before
      exact missing b (hb.trans ha.symm)
        (dec.interval hs (Fin.le_def.mpr (Fin.le_def.mp hjl)) hbs hbl)
    · have il : i = l := Fin.ext ((unique hv hi').symm.trans (unique hv hl'))
      have ij := le_antisymm hij (hjl.trans il.ge)
      exact ij ▸ hi
  · intro j
    apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add_right
    unfold core
    split
    · exact Finset.card_image_le.trans (bound _)
    · apply le_trans _ (Nat.le_add_left 1 k)
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have := (Finset.mem_filter.mp ha).2.1
      have := (Finset.mem_filter.mp hb).2.1
      exact e.injective (Fin.ext (by omega))

end BDR
