import BDR.Lower.Rectangles
import BDR.Lower.Statement
import BDR.Realization

/-!
# From the inequalities to graphs on the specified vertices

We keep the vertex labels when cutting the multiset of occurrences.
The incidence relation comes from the same Hall proof as the upper bound.
-/
namespace BDR.Lower

open Finset SimpleGraph

variable {α β : Type} {n : ℕ}

def entries (f : α → ℕ) (s : Finset α) : Bag := s.val.map fun i => (f i : ℤ)

@[simp] theorem num_entries (f : α → ℕ) (s : Finset α) : num (entries f s) = s.card :=
  num_map _ _

@[simp] theorem mass_entries (f : α → ℕ) (s : Finset α) :
    (entries f s).sum = (∑ i ∈ s, f i : ℕ) := by
  push_cast
  rfl

theorem entries_sides [Fintype α] [DecidableEq α] (f : α → ℕ) (s : Finset α) :
    entries f s + entries f sᶜ = entries f univ := by
  rw [← union_compl s, ← disjUnion_eq_union _ _ disjoint_compl_right]
  exact (Multiset.map_add _ _ _).symm

theorem whole [Fintype α] (s : Finset α) (f : α → ℕ) :
    entries (fun x : s => f x.val) univ = entries f s := by
  classical
  unfold entries
  have e := univ_val_map_subtype_val (fun x => x ∈ s)
  rw [show univ.filter (fun x => x ∈ s) = s by ext; simp] at e
  rw [← e, Multiset.map_map]
  rfl

theorem sides [Fintype α] [DecidableEq α] {r c : Bag} {f : α → ℕ}
    (h : r + c = entries f univ) :
    ∃ s : Finset α, entries f s = r ∧ entries f sᶜ = c := by
  obtain ⟨t, ht, rfl⟩ := fromMap ((Multiset.le_add_right r c).trans_eq h)
  let s : Finset α := ⟨t, Multiset.nodup_of_le ht univ.nodup⟩
  refine ⟨s, rfl, ?_⟩
  exact add_left_cancel ((entries_sides f s).trans h.symm)

variable [Fintype α] [Fintype β] [DecidableEq β]

theorem matrix_cuts {f : α → ℕ} {g : β → ℕ} :
    Gale (entries f univ) (entries g univ) ↔
    (∑ x, f x) = ∑ y, g y ∧ ∀ (I : Finset α) (J : Finset β),
      ∑ x ∈ I, f x ≤ I.card * J.card + ∑ y ∈ Jᶜ, g y := by
  have len (J : Finset β) : (↑(univ : Finset β).card : ℤ) - ↑Jᶜ.card = ↑J.card := by
    have q := card_add_card_compl J
    rw [card_univ]
    omega
  constructor
  · intro h
    refine ⟨by simpa only [mass_entries, Int.ofNat_inj] using h.balance, ?_⟩
    intro I J
    have hI : entries f I ≤ entries f univ := Multiset.map_le_map (Finset.val_le_iff.mpr (subset_univ I))
    have hJ : entries g Jᶜ ≤ entries g univ := Multiset.map_le_map (Finset.val_le_iff.mpr (subset_univ Jᶜ))
    have q := h.cut hI hJ
    rw [mass_entries, mass_entries, num_entries, num_entries, num_entries, len] at q
    exact_mod_cast q
  · rintro ⟨he,h⟩
    refine ⟨by simp [he], ?_⟩
    intro i j hi hj
    obtain ⟨a,ha,rfl⟩ := fromMap hi
    obtain ⟨b,hb,rfl⟩ := fromMap hj
    let I : Finset α := ⟨a, Multiset.nodup_of_le ha univ.nodup⟩
    let J : Finset β := ⟨b, Multiset.nodup_of_le hb univ.nodup⟩
    change (entries f I).sum ≤ num (entries f I) * (num (entries g univ) - num (entries g J)) +
      (entries g J).sum
    have t := len Jᶜ
    rw [compl_compl] at t
    rw [mass_entries, mass_entries, num_entries, num_entries, num_entries, t]
    specialize h I Jᶜ
    rw [compl_compl] at h
    exact_mod_cast h

theorem incidence {f : α → ℕ} {g : β → ℕ} (h : Gale (entries f univ) (entries g univ)) :
    ∃ A : α → β → Prop, (∀ i, {j | A i j}.ncard = f i) ∧
      ∀ j, {i | A i j}.ncard = g j := by
  obtain ⟨e,c⟩ := matrix_cuts.mp h
  obtain ⟨m,hm,em⟩ := hall_injection f g c
  exact matrix_of_injection f g e m hm em

theorem divides_iff (d : Fin n → ℕ) : dividesBDR (entries d univ) ↔ bipartite d := by
  constructor
  · rintro ⟨r,c,he,h⟩
    obtain ⟨s, rfl, rfl⟩ := sides he
    rw [← whole s d, ← whole sᶜ d] at h
    obtain ⟨A, hr, hc⟩ := incidence h
    exact realizable_of_incidence s A hr hc
  · intro h
    obtain ⟨s,hs,hr⟩ := Realizable.row_admissible (d := d) h
    refine ⟨_, _, entries_sides d s, ?_⟩
    rw [← whole s d, ← whole sᶜ d]
    exact matrix_cuts.mpr ⟨by simpa only [sum_coe_sort] using hs, cuts_of_row_admissible s hs hr⟩


/-- Add a complete bipartite graph inside the high set, independently of
the edges crossing to its complement. -/
private theorem fillHigh (d : Fin n → ℕ) (s : Finset (Fin n)) (q : ℕ)
    (hs : s.card = 2*q)
    (h : Gale (entries (fun v => d v - q) s) (entries d sᶜ))
    (hd : ∀ v ∈ s, q ≤ d v) : graphical d := by
  rw [← whole s, ← whole sᶜ] at h
  obtain ⟨A, hr, hc⟩ := incidence h
  obtain ⟨a, ha, hq⟩ := exists_subset_card_eq (s := s) (n := q) (by omega)
  let b := s \ a
  have hb : b ⊆ s := sdiff_subset
  have hbq : b.card = q := by unfold b; rw [card_sdiff_of_subset ha]; omega
  have hp (v : Fin n) : v ∈ b ↔ v ∈ s ∧ v ∉ a := mem_sdiff
  let R : Fin n → Fin n → Prop := fun i j =>
    (i ∈ a ∧ j ∈ b) ∨ ∃ (hi : i ∈ s) (hj : j ∈ sᶜ), A ⟨i, hi⟩ ⟨j, hj⟩
  let G := SimpleGraph.fromRel R
  refine ⟨G, fun v => ?_⟩
  by_cases hv : v ∈ s
  · let T := if v ∈ a then b else a
    have ht : T ⊆ s := by unfold T; split <;> assumption
    have htq : T.card = q := by unfold T; split <;> assumption
    have ev : v ∉ T := by
      unfold T
      split
      · exact fun h => ((hp _).mp h).2 (by assumption)
      · assumption
    have hneigh : G.neighborSet v = (T : Set (Fin n)) ∪
        Subtype.val '' {j | A ⟨v, hv⟩ j} := by
      ext w
      rw [mem_neighborSet, SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨_, (⟨va, wb⟩ | ⟨hi,hj,u⟩) | (⟨wa,vb⟩ | ⟨hi,hj,u⟩)⟩
        · left; simpa [T, va] using wb
        · right; exact ⟨⟨w,hj⟩, u, rfl⟩
        · left; simpa [T, (hp v).mp vb |>.2] using wa
        · exact (mem_compl.mp hj hv).elim
      · rintro (hw | ⟨j, hj, rfl⟩)
        · have hw' : w ∈ T := hw
          refine ⟨fun e => ev (e ▸ hw'), ?_⟩
          unfold T at hw'
          split at hw'
          · exact Or.inl (Or.inl ⟨by assumption, hw'⟩)
          · exact Or.inr (Or.inl ⟨hw', (hp v).mpr ⟨hv, by assumption⟩⟩)
        · exact ⟨fun e => mem_compl.mp j.property (e ▸ hv),
            Or.inl (Or.inr ⟨hv, j.property, hj⟩)⟩
    have dis : Disjoint (T : Set (Fin n)) (Subtype.val '' {j | A ⟨v,hv⟩ j}) := by
      rw [Set.disjoint_left]
      rintro _ hT ⟨j, _, rfl⟩
      exact mem_compl.mp j.property (ht hT)
    rw [hneigh, Set.ncard_union_eq dis, Set.ncard_coe_finset, htq,
      Set.ncard_image_of_injective _ Subtype.coe_injective, hr]
    exact Nat.add_sub_of_le (hd v hv)
  · have hv' : v ∈ sᶜ := mem_compl.mpr hv
    have hneigh : G.neighborSet v = Subtype.val '' {i | A i ⟨v, hv'⟩} := by
      ext w
      rw [mem_neighborSet, SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨_, (⟨va, _⟩ | ⟨vi,_,_⟩) | (⟨_,vb⟩ | ⟨hi,_,u⟩)⟩
        · exact (hv (ha va)).elim
        · exact (hv vi).elim
        · exact (hv (hb vb)).elim
        · exact ⟨⟨w, hi⟩, u, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨fun e => hv (e.symm ▸ i.property), Or.inr (Or.inr ⟨i.property, hv', hi⟩)⟩
    rw [hneigh, Set.ncard_image_of_injective _ Subtype.coe_injective, hc]

theorem graphical_degrees {Q : ℤ} {u v : Bag} {d : Fin n → ℕ}
    (hu : num u = 2*Q) (hv : num v = 2*Q) (he : u.sum = v.sum)
    (ru : ∀ x ∈ u, 1 ≤ x ∧ x ≤ Q) (rv : ∀ x ∈ v, 1 ≤ x ∧ x ≤ Q)
    (pad : copies Q 1 ≤ v) (hd : entries d univ = degrees Q u v) : graphical d := by
  obtain ⟨s, h, g⟩ := sides (r := rev (2*Q) u) (c := rev Q v) hd.symm
  have hQ : 0 ≤ Q := by have := num_nn u; omega
  have cnt := congrArg num h
  rw [num_entries, num_rev, hu] at cnt
  have hh (i : Fin n) (hi : i ∈ s) : Q.toNat ≤ d i := by
    have t : (d i : ℤ) ∈ entries d s := Multiset.mem_map.mpr ⟨i, hi, rfl⟩
    rw [h] at t
    obtain ⟨y, hy, hy'⟩ := Multiset.mem_map.mp t
    have := ru y hy
    omega
  apply fillHigh d s Q.toNat (by omega) _ hh
  have h' : entries (fun i => d i - Q.toNat) s = rev Q u := by
    calc
      _ = shift (-Q) (entries d s) := by
        unfold entries shift
        rw [Multiset.map_map]
        apply Multiset.map_congr rfl
        intro i hi
        have := hh i hi
        simp only [Function.comp_apply]
        omega
      _ = rev Q u := by rw [h, shift_rev, show -Q+2*Q=Q by ring]
  rw [h', g]
  exact graphical_margins hu hv he ru rv pad

end BDR.Lower
