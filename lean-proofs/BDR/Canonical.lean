import BDR.PacketList
import BDR.NoGrid

/-!
# Canonical maximizing splits

On each grade, assign the first available occurrences to the first
side. The potential and all the feasibility conditions depend only
on the two multisets of degrees, so this choice preserves a maximum.
-/

open Finset

namespace BDR.Sharp

variable {n : ℕ} {d : Fin n → ℕ} {s B : Finset (Fin n)}

def Canonical (d : Fin n → ℕ) (s : Finset (Fin n)) : Prop :=
  ∀ i, ∀ j ∈ s, d i = d j → i < j → i ∈ s

theorem Canonical.listed_of_no_packet (hs : Canonical d s)
    (h : ¬ HasSmallPacket d B (s ∩ B)) : Listed d B (s ∩ B) := by
  refine ⟨inter_subset_right, ?_, h⟩
  intro i hi j hj eq lt
  exact mem_inter.mpr ⟨hs i j (mem_inter.mp hj).1 eq lt, hi⟩

theorem Canonical.listed_of_constant (hs : Canonical d s)
    (h : ∀ i ∈ B, ∀ j ∈ B, d i = d j) : Listed d B (s ∩ B) := by
  apply hs.listed_of_no_packet
  rintro ⟨t,x,y,⟨i,hi⟩,side,_⟩
  obtain ⟨hx,_,hy,_,ne⟩ := side i hi
  exact ne (h _ hx _ hy)

theorem listed_empty (d : Fin n → ℕ) (B : Finset (Fin n)) : Listed d B ∅ := by
  refine ⟨empty_subset _, by simp, ?_⟩
  rintro ⟨t,x,y,⟨i,hi⟩,side,_⟩
  exact notMem_empty _ (side i hi).2.1

/-- Among splits realizing the same degree multiset, a minimum sum
of occurrence indices forces initial segments at every grade. -/
theorem exists_canonical_maximizing (h : Realizable d) :
    ∃ (s : Finset (Fin n)) (M : ℤ),
      Canonical d s ∧ Exchange.Maximizing n M (s.val.map d) (sᶜ.val.map d) := by
  obtain ⟨t,hm⟩ := Exchange.exists_maximizing_split h
  let F := univ.filter (fun s : Finset (Fin n) => s.val.map d = t.val.map d)
  obtain ⟨s,hs,hmin⟩ := F.exists_min_image (fun s => ∑ i ∈ s, i.val)
    ⟨t, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have eq := (mem_filter.mp hs).2
  refine ⟨s, (∑ i ∈ t, d i : ℕ), ?_, ?_⟩
  · intro i j hj he hij
    by_contra hi
    have hi' : i ∉ s.erase j := fun h' => hi (mem_of_mem_erase h')
    have swap : (insert i (s.erase j)).val.map d = (insert j (s.erase j)).val.map d := by
      rw [insert_val_of_notMem hi', insert_val_of_notMem (notMem_erase _ _),
        Multiset.map_cons, Multiset.map_cons, he]
    rw [insert_erase hj] at swap
    have bound := hmin (insert i (s.erase j)) (mem_filter.mpr ⟨mem_univ _, swap.trans eq⟩)
    rw [sum_insert hi', ← sum_erase_add s Fin.val hj] at bound
    omega
  · have total (u : Finset (Fin n)) :
        u.val.map d + uᶜ.val.map d = (univ : Finset (Fin n)).val.map d := by
      rw [← Multiset.map_add, show uᶜ = univ \ u by rfl, sdiff_val, add_comm,
        Multiset.sub_add_cancel (Finset.val_le_iff.mpr (subset_univ u))]
    have other : sᶜ.val.map d = tᶜ.val.map d := by
      apply add_left_cancel (a := s.val.map d)
      rw [total s, eq, total t]
    rw [eq, other]
    exact hm

end BDR.Sharp
