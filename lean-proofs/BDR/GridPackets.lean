import BDR.MarkedGrid
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max

/-!
# Choosing the sign of a gain

An ordered packet has at most one more up token than down tokens
in every prefix. This property is preserved by concatenating two
packets. Removing the first up token and last down token leaves a
selection with nonincreasing profile and the opposite total gain.
-/

open Finset
namespace BDR.Sharp
namespace GridSelection

def single (x y : ℕ) : GridSelection :=
  ⟨{x}, {y}, by simp⟩

theorem single_gain (pos : ℕ → ℕ) (x y : ℕ) :
    (single x y).gain pos = (pos y : ℤ) - pos x := by simp [gain, single]

theorem single_profile_mono {pos : ℕ → ℕ} {x y : ℕ} (h : pos x ≤ pos y) :
    Monotone ((single x y).profile pos) := by
  intro s t hst
  simp only [profile, single, sum_singleton]
  omega

/-- The discrete derivative counts the excess of up tokens in the prefix. -/
theorem profile_step (p : GridSelection) (pos : ℕ → ℕ) (s : ℕ) :
    p.profile pos (s+1) - p.profile pos s =
      ((p.up.filter (fun v => pos v ≤ s)).card : ℤ) -
      ((p.down.filter (fun v => pos v ≤ s)).card : ℤ) := by
  have step (A : Finset ℕ) :
      (∑ v ∈ A, ((s + 1 - pos v : ℕ) : ℤ)) - (∑ v ∈ A, ((s - pos v : ℕ) : ℤ)) =
      ((A.filter (fun v => pos v ≤ s)).card : ℤ) := by
    rw [← sum_sub_distrib]
    calc
      _ = ∑ v ∈ A, if pos v ≤ s then (1 : ℤ) else 0 := by
        refine sum_congr rfl fun v _ => ?_
        split <;> omega
      _ = _ := by rw [← sum_filter]; simp
  unfold profile
  rw [← step p.up, ← step p.down]
  ring

theorem profile_zero (p : GridSelection) (pos : ℕ → ℕ) :
    p.profile pos 0 = 0 := by simp [profile]

theorem profile_end (p : GridSelection) (pos : ℕ → ℕ) {s : ℕ}
    (h : ∀ v ∈ p.up ∪ p.down, pos v ≤ s) :
    p.profile pos s = p.gain pos := by
  have eq (V : Finset ℕ) (sub : V ⊆ p.up ∪ p.down) :
      (∑ v ∈ V, ((s - pos v : ℕ) : ℤ)) =
      V.card • (s : ℤ) - (∑ v ∈ V, (pos v : ℤ)) := by
    rw [← sum_const, ← sum_sub_distrib]
    exact sum_congr rfl fun v hv => Int.ofNat_sub (h _ (sub hv))
  unfold profile gain
  rw [eq p.up subset_union_left, eq p.down subset_union_right, p.equal]
  ring

end GridSelection

variable {pos : ℕ → ℕ} {U D : Finset ℕ} {a b c d : ℕ}

private structure PacketWitness (pos : ℕ → ℕ) (U D : Finset ℕ) (a b : ℕ)
    (p : GridSelection) : Prop where
  up : p.up ⊆ U
  down : p.down ⊆ D
  ne : p.up.Nonempty
  bounds : ∀ v ∈ p.up ∪ p.down, a < pos v ∧ pos v < b
  zero : p.gain pos = 0
  balance : ∀ s, (p.up.filter (fun v => pos v ≤ s)).card ≤
    (p.down.filter (fun v => pos v ≤ s)).card + 1

private theorem GridPacket.witness (h : GridPacket pos U D a b) :
    ∃ p, PacketWitness pos U D a b p := by
  obtain ⟨m,t,x,y,ne,mem,sep,eq⟩ := h
  have xi : Set.InjOn x t := by
    intro i hi j hj he
    rcases lt_trichotomy i j with lt | rfl | gt
    · have := sep i hi j hj lt
      rw [he] at this
      omega
    · rfl
    · have := sep j hj i hi gt
      rw [he] at this
      omega
  have yi : Set.InjOn y t := by
    intro i hi j hj he
    rcases lt_trichotomy i j with lt | rfl | gt
    · have := sep i hi j hj lt
      rw [he] at this
      omega
    · rfl
    · have := sep j hj i hi gt
      rw [he] at this
      omega
  let p : GridSelection := ⟨t.image x, t.image y, by
    rw [card_image_of_injOn xi, card_image_of_injOn yi]⟩
  refine ⟨p, ?_, ?_, ne.image x, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact (mem i hi).1
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact (mem i hi).2.1
  · intro v hv
    rcases mem_union.mp hv with hx|hy
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have := mem i hi
      omega
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      have := mem i hi
      omega
  · simp only [GridSelection.gain, p, sum_image xi, sum_image yi]
    have eq' : ∑ i ∈ t, (pos (x i) : ℤ) = ∑ i ∈ t, (pos (y i) : ℤ) := by
      exact_mod_cast eq
    rw [eq', sub_self]
  · intro s
    simp only [p, filter_image]
    let A := t.filter (fun i => pos (x i) ≤ s)
    let B := t.filter (fun i => pos (y i) ≤ s)
    have xi' : Set.InjOn x A := xi.mono (show A ⊆ t from filter_subset _ _)
    have yi' : Set.InjOn y B := yi.mono (show B ⊆ t from filter_subset _ _)
    rw [card_image_of_injOn xi', card_image_of_injOn yi']
    by_cases ha : A.Nonempty
    · obtain ⟨j,hj,maxj⟩ := exists_max_image A id ha
      have sub : A.erase j ⊆ B := by
        intro i hi
        obtain ⟨ne,him⟩ := mem_erase.mp hi
        have lt : i < j := lt_of_le_of_ne (maxj i him) ne
        have hj' := mem_filter.mp hj
        have := sep i (mem_filter.mp him).1 j hj'.1 lt
        exact mem_filter.mpr ⟨(mem_filter.mp him).1, by omega⟩
      exact (card_erase_add_one hj).symm.le.trans (Nat.add_le_add_right (card_le_card sub) _)
    · change A.card ≤ B.card + 1
      simp [not_nonempty_iff_eq_empty.mp ha]

private theorem PacketWitness.join {p q : GridSelection}
    (hp : PacketWitness pos U D a b p) (hq : PacketWitness pos U D c d q)
    (hbc : b ≤ c) :
    ∃ r, PacketWitness pos U D a d r ∧ r.up = p.up ∪ q.up ∧ r.down = p.down ∪ q.down := by
  have disj : Disjoint (p.up ∪ p.down) (q.up ∪ q.down) := by
    refine disjoint_left.mpr fun v h₁ h₂ => ?_
    have := hp.bounds v h₁
    have := hq.bounds v h₂
    omega
  have hu : Disjoint p.up q.up := disj.mono subset_union_left subset_union_left
  have hd : Disjoint p.down q.down := disj.mono subset_union_right subset_union_right
  let r : GridSelection := ⟨p.up ∪ q.up, p.down ∪ q.down, by
    rw [card_union_of_disjoint hu, card_union_of_disjoint hd, p.equal, q.equal]⟩
  refine ⟨r, ⟨union_subset hp.up hq.up, union_subset hp.down hq.down,
    hp.ne.mono subset_union_left, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro v hv
    obtain ⟨x,hx⟩ := hp.ne
    obtain ⟨y,hy⟩ := hq.ne
    have := hp.bounds x (mem_union_left _ hx)
    have := hq.bounds y (mem_union_left _ hy)
    have h : v ∈ p.up ∪ p.down ∨ v ∈ q.up ∪ q.down := by
      simp only [r, mem_union] at hv ⊢
      tauto
    rcases h with h|h
    · have := hp.bounds v h
      omega
    · have := hq.bounds v h
      omega
  · have hz := hp.zero
    have hw := hq.zero
    simp only [r, GridSelection.gain, sum_union hu, sum_union hd] at hz hw ⊢
    omega
  · intro s
    have hu' := hu.mono (filter_subset (fun v => pos v ≤ s) p.up)
      (filter_subset (fun v => pos v ≤ s) q.up)
    have hd' := hd.mono (filter_subset (fun v => pos v ≤ s) p.down)
      (filter_subset (fun v => pos v ≤ s) q.down)
    simp only [r, filter_union, card_union_of_disjoint hu', card_union_of_disjoint hd']
    by_cases hs : s < b
    · have emp : q.up.filter (fun v => pos v ≤ s) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
        have := hq.bounds v (mem_union_left _ (mem_filter.mp hv).1)
        have := (mem_filter.mp hv).2
        omega
      rw [emp, card_empty]
      have := hp.balance s
      omega
    · have full : p.down.filter (fun v => pos v ≤ s) = p.down := by
        refine filter_true_of_mem ?_
        intro v hv
        have := hp.bounds v (mem_union_right _ hv)
        omega
      rw [full, ← p.equal]
      have := card_filter_le p.up (fun v => pos v ≤ s)
      have := hq.balance s
      omega

/-- If at most one extra up token occurs in any prefix, removing the
first up token and last down token makes every prefix excess nonpositive. -/
private theorem PacketWitness.remove {r : GridSelection}
    (h : PacketWitness pos U D a d r) {x y : ℕ} (hx : x ∈ r.up) (hy : y ∈ r.down)
    (first : ∀ v ∈ r.up, pos x ≤ pos v) (last : ∀ v ∈ r.down, pos v ≤ pos y) :
    ∃ q : GridSelection, q.up = r.up.erase x ∧ q.down = r.down.erase y ∧
      q.gain pos = (pos x : ℤ) - pos y ∧ Antitone (q.profile pos) := by
  let q : GridSelection := ⟨r.up.erase x, r.down.erase y, by
    rw [card_erase_of_mem hx, card_erase_of_mem hy, r.equal]⟩
  refine ⟨q, rfl, rfl, ?_, ?_⟩
  · have h₁ := r.up.sum_erase_add (fun v => (pos v : ℤ)) hx
    have h₂ := r.down.sum_erase_add (fun v => (pos v : ℤ)) hy
    have hz := h.zero
    simp only [GridSelection.gain, q] at hz ⊢
    omega
  · refine antitone_nat_of_succ_le fun s => ?_
    rw [← sub_nonpos, GridSelection.profile_step, sub_nonpos, Int.ofNat_le]
    by_cases h₁ : s < pos x
    · have emp : q.up.filter (fun v => pos v ≤ s) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
        obtain ⟨hm,hle⟩ := mem_filter.mp hv
        have := first v (mem_erase.mp hm).2
        omega
      rw [emp, card_empty]
      exact Nat.zero_le _
    by_cases h₂ : pos y ≤ s
    · have full : q.down.filter (fun v => pos v ≤ s) = q.down := by
        refine filter_true_of_mem ?_
        intro v hv
        exact (last v (mem_erase.mp hv).2).trans h₂
      rw [full, ← q.equal]
      exact card_filter_le _ _
    simp only [q, filter_erase]
    have hu := card_erase_add_one (mem_filter.mpr ⟨hx, le_of_not_gt h₁⟩ :
      x ∈ r.up.filter (fun v => pos v ≤ s))
    have hd : y ∉ r.down.filter (fun v => pos v ≤ s) := fun hm => h₂ (mem_filter.mp hm).2
    rw [erase_eq_of_notMem hd]
    have := h.balance s
    omega

/-- Two packets realize either sign of the same nonzero gain. Both
choices use only the two open gaps. The negative choice uses exactly
the tokens left after removing the positive choice from the packets. -/
theorem GridPacket.reversible (h₁ : GridPacket pos U D a b)
    (h₂ : GridPacket pos U D c d) (hbc : b ≤ c) :
    ∃ (x y : ℕ) (q : GridSelection),
      x ∈ U ∧ y ∈ D ∧ a < pos x ∧ pos x < b ∧ c < pos y ∧ pos y < d ∧
      0 < (GridSelection.single x y).gain pos ∧
      Monotone ((GridSelection.single x y).profile pos) ∧
      q.up ⊆ U ∧ q.down ⊆ D ∧ x ∉ q.up ∧ y ∉ q.down ∧
      (∀ v ∈ q.up ∪ q.down, (a < pos v ∧ pos v < b) ∨ (c < pos v ∧ pos v < d)) ∧
      q.gain pos = -(GridSelection.single x y).gain pos ∧ Antitone (q.profile pos) := by
  obtain ⟨p,hp⟩ := h₁.witness
  obtain ⟨p',hp'⟩ := h₂.witness
  obtain ⟨r,hr,hu,hd⟩ := hp.join hp' hbc
  obtain ⟨x,hx,hxmin⟩ := exists_min_image p.up pos hp.ne
  have ne : p'.down.Nonempty := by
    rw [← card_pos, ← p'.equal]
    exact card_pos.mpr hp'.ne
  obtain ⟨y,hy,hymax⟩ := exists_max_image p'.down pos ne
  have bx := hp.bounds x (mem_union_left _ hx)
  have by' := hp'.bounds y (mem_union_right _ hy)
  have first : ∀ v ∈ r.up, pos x ≤ pos v := by
    rw [hu]
    intro v hv
    rcases mem_union.mp hv with h|h
    · exact hxmin v h
    · have := hp'.bounds v (mem_union_left _ h)
      omega
  have last : ∀ v ∈ r.down, pos v ≤ pos y := by
    rw [hd]
    intro v hv
    rcases mem_union.mp hv with h|h
    · have := hp.bounds v (mem_union_right _ h)
      omega
    · exact hymax v h
  have hxr : x ∈ r.up := hu.symm ▸ mem_union_left _ hx
  have hyr : y ∈ r.down := hd.symm ▸ mem_union_right _ hy
  obtain ⟨q,hqu,hqd,hg,hm⟩ := hr.remove hxr hyr first last
  refine ⟨x, y, q, hp.up hx, hp'.down hy, bx.1, bx.2, by'.1, by'.2, ?_,
    GridSelection.single_profile_mono (by omega), ?_, ?_, ?_, ?_, ?_, ?_, hm⟩
  · rw [GridSelection.single_gain]
    omega
  · rw [hqu]
    exact (erase_subset _ _).trans hr.up
  · rw [hqd]
    exact (erase_subset _ _).trans hr.down
  · simp [hqu]
  · simp [hqd]
  · intro v hv
    have h : v ∈ p.up ∪ p.down ∨ v ∈ p'.up ∪ p'.down := by
      simp only [hqu, hqd, hu, hd, mem_union, mem_erase] at hv ⊢
      tauto
    exact h.imp (hp.bounds v) (hp'.bounds v)
  · rw [hg, GridSelection.single_gain]
    omega

end BDR.Sharp
