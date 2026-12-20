import BDR.GridSigns
import BDR.GridDeterminants

/-!
# Independent sign and triple choices

Each signed entry belongs to one of four lists. Within a list its two
tokens are disjoint from those of the other entries. The entries meeting
either token form its conflict neighborhood. Selecting a free set thus
gives a valid correction with the sum of the individual costs.
-/

namespace BDR.Sharp
open Finset

variable {n H q : ℕ} {G : MarkedGrid n H q} {I U : Type*}
  {row lo hi : U → ℕ}

structure TerminalEntries (G : MarkedGrid n H q) (row lo hi : U → ℕ) (I : Type*) where
  vertex : I → U
  value : I → ℤ
  piece : I → GridSelection
  valid : ∀ j, (piece j).Funded (G.pos (row (vertex j))) (G.up (row (vertex j)))
    (G.down (row (vertex j))) (lo (vertex j)) (hi (vertex j))
    (value j) |(value j : ℝ)|
  small : ∀ j, (piece j).support.card ≤ 2
  group : I → Fin 4
  separate : ∀ j k, group j = group k → j ≠ k → Disjoint (piece j).support (piece k).support

namespace TerminalEntries

variable [Fintype I] [DecidableEq I] (E : TerminalEntries G row lo hi I)

def owners (v : ℕ) := univ.filter fun j => v ∈ (E.piece j).support

def bad (j : I) := insert j ((E.piece j).support.biUnion E.owners)

theorem bad_self (j : I) : j ∈ E.bad j := mem_insert_self _ _

theorem bad_symm (j k : I) (h : j ∈ E.bad k) : k ∈ E.bad j := by
  rcases mem_insert.mp h with rfl|h
  · exact E.bad_self _
  obtain ⟨v,hv,hj⟩ := mem_biUnion.mp h
  exact mem_insert_of_mem (mem_biUnion.mpr
    ⟨v,(mem_filter.mp hj).2,mem_filter.mpr ⟨mem_univ _,hv⟩⟩)

theorem bad_bound (j : I) : (E.bad j).card ≤ 21 := by
  have count (v) : (E.owners v).card ≤ 4 := by
    have inj : Set.InjOn E.group (E.owners v) := by
      intro j hj k hk he
      by_contra ne
      exact disjoint_left.mp (E.separate j k he ne) (mem_filter.mp hj).2 (mem_filter.mp hk).2
    rw [← card_image_of_injOn inj]
    exact (card_le_univ _).trans (by simp)
  have cover : ((E.piece j).support.biUnion E.owners).card ≤ (E.piece j).support.card * 4 :=
    card_biUnion_le.trans (by simpa using sum_le_sum (s := (E.piece j).support) (fun v _ => count v))
  unfold bad
  exact (card_insert_le _ _).trans (by have := E.small j; omega)

theorem free_disjoint {S : Finset I} (free : Free E.bad S) {j k : I}
    (hj : j ∈ S) (hk : k ∈ S) (ne : j ≠ k) :
    Disjoint (E.piece j).support (E.piece k).support := by
  refine disjoint_left.mpr fun v hv hw => ?_
  exact free j hj k hk ne (mem_insert_of_mem
    (mem_biUnion.mpr ⟨v,hw,mem_filter.mpr ⟨mem_univ _,hv⟩⟩))

theorem available [DecidableEq U] {S : Finset I} (free : Free E.bad S) :
    Available G row lo hi
      (fun u => ∑ j ∈ S with E.vertex j = u, E.value j)
      (fun u => ∑ j ∈ S with E.vertex j = u, |(E.value j : ℝ)|) := by
  intro u
  let T := S.filter fun j => E.vertex j = u
  have inside (j) (hj : j ∈ T) : (E.piece j).Funded (G.pos (row u)) (G.up (row u))
      (G.down (row u)) (lo u) (hi u) (E.value j) |(E.value j : ℝ)| := by
    rw [← (mem_filter.mp hj).2]
    exact E.valid j
  obtain ⟨p,_,funded⟩ := GridSelection.bundle T (g := E.value)
    (w := fun j => |(E.value j : ℝ)|) (W := fun j => (E.piece j).support)
    (fun j hj => ⟨_,Subset.rfl,inside j hj⟩)
    (fun j hj k hk => E.free_disjoint free (mem_filter.mp hj).1 (mem_filter.mp hk).1)
  exact ⟨p,funded⟩

end TerminalEntries
