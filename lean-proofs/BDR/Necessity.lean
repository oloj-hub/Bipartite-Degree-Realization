import BDR.Decision

/-!
# The row inequalities for a realized degree sequence

Fix a bipartition into a left side and a right side. On row y take x to be
the number of right vertices of degree larger than y. Removing these x
vertices deletes at most x edges at each left vertex. The remaining edges
therefore cover the left excess at x. The degrees of the removed vertices
sum to x * y plus the right excess at y.
-/

open Finset SimpleGraph

namespace BDR

variable {n : ℕ} {d : Fin n → ℕ}

/-- The sum of the amounts by which the entries on one side exceed a cutoff. -/
def excess (d : Fin n → ℕ) (s : Finset (Fin n)) (x : ℕ) : ℕ :=
  ∑ i ∈ s, (d i - x)

/-- Double-count the edges between s and the vertices of t outside u. -/
theorem excess_le_remaining {G : SimpleGraph (Fin n)} {s t : Finset (Fin n)}
    (hb : G.IsBipartiteWith s t) (hd : ∀ v, (G.neighborSet v).ncard = d v)
    (u : Finset (Fin n)) : excess d s u.card ≤ ∑ j ∈ t \ u, d j := by
  classical
  calc
    excess d s u.card ≤ ∑ i ∈ s, ((t \ u).bipartiteAbove G.Adj i).card := by
      refine sum_le_sum fun i hi => ?_
      have hcard : (t.bipartiteAbove G.Adj i).card = d i := by
        rw [← hd i, isBipartiteWith_neighborSet hb hi,
          ← Set.ncard_coe_finset, coe_bipartiteAbove]
        rfl
      rw [← hcard]
      apply (le_card_sdiff u _).trans
      apply card_le_card
      intro j hj
      simp only [mem_sdiff, mem_bipartiteAbove] at hj ⊢
      exact ⟨⟨hj.1.1, hj.2⟩, hj.1.2⟩
    _ = ∑ j ∈ t \ u, (s.bipartiteBelow G.Adj j).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
    _ = ∑ j ∈ t \ u, d j := by
      refine sum_congr rfl fun j hj => ?_
      have hj' : j ∈ t := (mem_sdiff.mp hj).1
      rw [← hd j, isBipartiteWith_neighborSet' hb hj',
        ← Set.ncard_coe_finset, coe_bipartiteBelow]
      rfl

/-- All the excess above y lies in the entries strictly larger than y. -/
theorem sum_above_eq (d : Fin n → ℕ) (t : Finset (Fin n)) (y : ℕ) :
    (∑ j ∈ t.filter (fun i => y < d i), d j) =
      (t.filter (fun i => y < d i)).card * y + excess d t y := by
  let u := t.filter (fun i => y < d i)
  have he : (∑ i ∈ u, (d i - y)) = excess d t y := by
    apply sum_filter_of_ne
    intro j _ hj
    omega
  calc
    (∑ j ∈ u, d j) = ∑ j ∈ u, (y + (d j - y)) := by
      refine sum_congr rfl fun j hj => ?_
      exact (Nat.add_sub_of_le (mem_filter.mp hj).2.le).symm
    _ = u.card * y + excess d t y := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, he]

/-- Each witness supplies a single split which works for all rows. -/
theorem Realizable.row_admissible (h : Realizable d) :
    ∃ s : Finset (Fin n), (∑ i ∈ s, d i) = (∑ i ∈ sᶜ, d i) ∧
      ∀ y : ℕ, y ≤ n → ∃ x : ℕ, x ≤ n ∧
        x * y + excess d s x + excess d sᶜ y ≤ ∑ i ∈ s, d i := by
  obtain ⟨G, ⟨c⟩, hd⟩ := h
  let s := univ.filter (fun v => c v = 0)
  have hb : G.IsBipartiteWith s (sᶜ : Finset (Fin n)) := by
    refine ⟨by rw [coe_compl]; exact disjoint_compl_right, ?_⟩
    intro v w hvw
    have hne := c.valid hvw
    simp [s]
    omega
  have hsum : (∑ i ∈ s, d i) = ∑ i ∈ sᶜ, d i := by
    apply le_antisymm
    · simpa [excess] using excess_le_remaining hb hd ∅
    · simpa [excess] using excess_le_remaining hb.symm hd ∅
  refine ⟨s, hsum, ?_⟩
  intro y _
  let u := sᶜ.filter (fun i => y < d i)
  have hsub : u ⊆ sᶜ := filter_subset _ _
  refine ⟨u.card, by simpa using card_le_univ u, ?_⟩
  have hl := excess_le_remaining hb hd u
  have hr : (∑ j ∈ u, d j) = u.card * y + excess d sᶜ y := sum_above_eq d sᶜ y
  have htotal := sum_sdiff (f := d) hsub
  omega

end BDR

