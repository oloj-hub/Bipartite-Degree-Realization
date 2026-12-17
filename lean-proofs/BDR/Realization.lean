import BDR.Necessity
import BDR.Hall
import BDR.Matrix

/-!
# From admissible rows to a bipartite realization

For a set I of left vertices we use the comparison on row |I|. Charging
the cutoff separately for each member of I bounds their degree sum.
Applying the same bound on the right gives every rectangular cut
inequality. The resulting incidence matrix has its rows and columns
indexed by complementary subsets of the original vertices.
-/

open Finset SimpleGraph

namespace BDR

variable {n : ℕ} {d : Fin n → ℕ}

private theorem side_sum (s : Finset (Fin n)) (r : Fin n → ℕ) :
    (∑ i : ↥s, r i) = ∑ i ∈ s, r i :=
  (Finset.sum_subtype s (fun _ => Iff.rfl) r).symm

/-- A subset can contribute at most the cutoff per vertex plus all
the excess on its side. -/
theorem sum_le_charge_excess (d : Fin n → ℕ) (s : Finset (Fin n))
    (I : Finset ↥s) (x : ℕ) :
    (∑ i ∈ I, d i) ≤ x * I.card + excess d s x := by
  calc
    (∑ i ∈ I, d i) ≤ ∑ i ∈ I, (x + (d i - x)) := by
      exact sum_le_sum fun i _ => by omega
    _ = x * I.card + ∑ i ∈ I, (d i - x) := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm I.card]
    _ ≤ x * I.card + ∑ i : ↥s, (d i - x) :=
      Nat.add_le_add_left (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) _
    _ = x * I.card + excess d s x := by
      rw [side_sum s (fun i => d i - x)]
      rfl

/-- Row admissibility implies all the cut inequalities required by Hall's
theorem. The complement of J is taken within the right side. -/
theorem cuts_of_row_admissible (s : Finset (Fin n))
    (hsum : (∑ i ∈ s, d i) = ∑ i ∈ sᶜ, d i)
    (hrow : ∀ y : ℕ, y ≤ n → ∃ x : ℕ, x ≤ n ∧
      x * y + excess d s x + excess d sᶜ y ≤ ∑ i ∈ s, d i)
    (I : Finset ↥s) (J : Finset ↥(sᶜ : Finset (Fin n))) :
    (∑ i ∈ I, d i) ≤ I.card * J.card + ∑ j ∈ Jᶜ, d j := by
  have hi : I.card ≤ n := by
    have h₁ : I.card ≤ s.card := by simpa using card_le_univ I
    exact h₁.trans (by simpa using card_le_univ s)
  obtain ⟨x, _, hx⟩ := hrow I.card hi
  have hleft := sum_le_charge_excess d s I x
  have hright := sum_le_charge_excess d sᶜ J I.card
  have htotal := sum_add_sum_compl J (fun j => d j.val)
  rw [side_sum sᶜ d, ← hsum] at htotal
  omega

/-- Read an incidence relation as a graph on the original vertex set.
The two embeddings into Fin n preserve the neighbor counts. -/
theorem realizable_of_incidence (s : Finset (Fin n))
    (A : ↥s → ↥(sᶜ : Finset (Fin n)) → Prop)
    (hr : ∀ i, {j | A i j}.ncard = d i)
    (hc : ∀ j, {i | A i j}.ncard = d j) : Realizable d := by
  let R : Fin n → Fin n → Prop := fun i j =>
    ∃ (hi : i ∈ s) (hj : j ∈ sᶜ), A ⟨i, hi⟩ ⟨j, hj⟩
  let G := SimpleGraph.fromRel R
  have hb : G.IsBipartiteWith s (sᶜ : Finset (Fin n)) := by
    refine ⟨by rw [coe_compl]; exact disjoint_compl_right, ?_⟩
    intro i j hij
    rcases (SimpleGraph.fromRel_adj R i j).mp hij with ⟨_, ⟨hi, hj, _⟩ | ⟨hj, hi, _⟩⟩
    · exact .inl ⟨hi, hj⟩
    · exact .inr ⟨hi, hj⟩
  refine ⟨G, hb.isBipartite, ?_⟩
  intro v
  by_cases hv : v ∈ s
  · have hneigh : G.neighborSet v = Subtype.val '' {j | A ⟨v, hv⟩ j} := by
      ext w
      rw [mem_neighborSet, SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨_, ⟨_, hw, hA⟩ | ⟨_, hv', _⟩⟩
        · exact ⟨⟨w, hw⟩, hA, rfl⟩
        · exact (mem_compl.mp hv' hv).elim
      · rintro ⟨w, hA, rfl⟩
        exact ⟨fun e => mem_compl.mp w.property (e ▸ hv), .inl ⟨hv, w.property, hA⟩⟩
    rw [hneigh, Set.ncard_image_of_injective _ Subtype.coe_injective, hr]
  · have hv' : v ∈ sᶜ := mem_compl.mpr hv
    have hneigh : G.neighborSet v = Subtype.val '' {i | A i ⟨v, hv'⟩} := by
      ext w
      rw [mem_neighborSet, SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨_, ⟨hs, _, _⟩ | ⟨hw, _, hA⟩⟩
        · exact (hv hs).elim
        · exact ⟨⟨w, hw⟩, hA, rfl⟩
      · rintro ⟨w, hA, rfl⟩
        exact ⟨fun e => hv (e.symm ▸ w.property), .inr ⟨w.property, hv', hA⟩⟩
    rw [hneigh, Set.ncard_image_of_injective _ Subtype.coe_injective, hc]

/-- The cut inequalities supply the injection and equal total degree
allows it to be converted to a matrix with the exact row and column sums. -/
theorem realizable_of_row_admissible (s : Finset (Fin n))
    (hsum : (∑ i ∈ s, d i) = ∑ i ∈ sᶜ, d i)
    (hrow : ∀ y : ℕ, y ≤ n → ∃ x : ℕ, x ≤ n ∧
      x * y + excess d s x + excess d sᶜ y ≤ ∑ i ∈ s, d i) : Realizable d := by
  let r : ↥s → ℕ := fun i => d i
  let c : ↥(sᶜ : Finset (Fin n)) → ℕ := fun j => d j
  have htotal : ∑ i, r i = ∑ j, c j :=
    (side_sum s d).trans (hsum.trans (side_sum sᶜ d).symm)
  obtain ⟨f, hinj, hedge⟩ := hall_injection r c (cuts_of_row_admissible s hsum hrow)
  obtain ⟨A, hr, hc⟩ := matrix_of_injection r c htotal f hinj hedge
  exact realizable_of_incidence s A hr hc

/-- The same bipartition must work for all row comparisons. -/
theorem realizable_iff_row_admissible :
    Realizable d ↔ ∃ s : Finset (Fin n), (∑ i ∈ s, d i) = (∑ i ∈ sᶜ, d i) ∧
      ∀ y : ℕ, y ≤ n → ∃ x : ℕ, x ≤ n ∧
        x * y + excess d s x + excess d sᶜ y ≤ ∑ i ∈ s, d i := by
  refine ⟨Realizable.row_admissible, ?_⟩
  rintro ⟨s, hsum, hrow⟩
  exact realizable_of_row_admissible s hsum hrow

end BDR
