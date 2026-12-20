import BDR.GridScales
import BDR.GridPrefixes

/-!
# Reserving disjoint packet pairs

Greedily fill the slots of all bins. Earlier slots reserve at most
two gaps each. At any one scale a gap rules out at most one candidate.
It is harmless to reserve the same column indices even on other rows.
-/

open Finset
namespace BDR.Sharp

private theorem choose_pairs {ι : Type*} [Fintype ι] {count : ℕ}
    (d : ι → Fin count → Finset ℕ) (enough : 2 * Fintype.card ι < count)
    (size : ∀ t j, (d t j).card ≤ 2)
    (sep : ∀ t i j, i ≠ j → Disjoint (d t i) (d t j)) :
    ∃ f : ι → Fin count, ∀ x y, x ≠ y → Disjoint (d x (f x)) (d y (f y)) := by
  classical
  suffices ∀ A : Finset ι, ∃ f : ι → Fin count,
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (d x (f x)) (d y (f y)) by
    obtain ⟨f, hf⟩ := this univ
    exact ⟨f, fun x y => hf x (mem_univ _) y (mem_univ _)⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
  | @insert t A ht ih =>
    obtain ⟨f, hf⟩ := ih
    let used := A.biUnion fun x => d x (f x)
    have small : used.card ≤ 2 * Fintype.card ι := by
      calc
        _ ≤ ∑ x ∈ A, (d x (f x)).card := card_biUnion_le
        _ ≤ ∑ _ ∈ A, 2 := sum_le_sum (fun x _ => size _ _)
        _ ≤ _ := by
          rw [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
          exact Nat.mul_le_mul_left _ (card_le_univ _)
    let blocked (v : ℕ) := univ.filter (fun j => v ∈ d t j)
    have single (v : ℕ) : (blocked v).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      by_contra ne
      exact disjoint_left.mp (sep t i j ne) (mem_filter.mp hi).2 (mem_filter.mp hj).2
    have few : (used.biUnion blocked).card < (univ : Finset (Fin count)).card := by
      calc
        _ ≤ ∑ v ∈ used, (blocked v).card := card_biUnion_le
        _ ≤ ∑ _ ∈ used, 1 := sum_le_sum (fun v _ => single v)
        _ < _ := by simpa using small.trans_lt enough
    obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card few
    have ok (x : ι) (hx : x ∈ A) : Disjoint (d t j) (d x (f x)) := by
      refine disjoint_left.mpr fun v hv hv' => hj (mem_biUnion.mpr
        ⟨v, mem_biUnion.mpr ⟨x,hx,hv'⟩, mem_filter.mpr ⟨mem_univ _,hv⟩⟩)
    let g := Function.update f t j
    have same (x) (hx : x ∈ A) : g x = f x :=
      Function.update_of_ne (show x ≠ t by rintro rfl; contradiction) _ _
    refine ⟨g, ?_⟩
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl | hxA <;> rcases mem_insert.mp hy with rfl | hyA
    · exact (ne rfl).elim
    · rw [same y hyA, show g x = j by simp [g]]
      exact ok y hyA
    · rw [same x hxA, show g y = j by simp [g]]
      exact (ok x hxA).symm
    · rw [same x hxA, same y hyA]
      exact hf x hxA y hyA ne

namespace MarkedGrid
variable {n H q m count k T Z : ℕ} {G : MarkedGrid n H q}
  {row a b u : Fin m → ℕ}

def Reversal.gapPair {i : ℕ} (r : G.Reversal i) : Finset ℕ := {r.left,r.right}

theorem Repeated.gapPair_disjoint {i l h P : ℕ} {r : Fin count → G.Reversal i}
    (family : G.Repeated i l h count P r) {j k : Fin count} (ne : j ≠ k) :
    Disjoint (r j).gapPair (r k).gapPair := by
  obtain ⟨ll,rr⟩ := family.distinct j k ne
  have lr := family.across j k
  have rl := family.across k j
  simp [Reversal.gapPair, disjoint_left]
  grind

/-- Reserve k packet pairs in each of m separated bins, including when
several bins occur at the same visit. -/
theorem select_reversals (r : ∀ i, Fin count → G.Reversal (row i))
    (family : ∀ i, G.Repeated (row i) (a i) (b i) count (2^u i) (r i))
    (room : 2 * (m*k) < count) (small : 2 * (m*k) ≤ 2^T)
    (sep : ∀ i j, i < j → u i + T ≤ u j) (top : ∀ i, u i ≤ Z) :
    ∃ f : Fin m × Fin k → Fin count,
      (∀ x y, x ≠ y → Disjoint (r x.1 (f x)).gapPair (r y.1 (f y)).gapPair) ∧
      Packet.Bins T Z u (fun t => (r t.1 (f t)).gain) := by
  let d (t : Fin m × Fin k) (j : Fin count) := (r t.1 j).gapPair
  have size (t j) : (d t j).card ≤ 2 := by
    unfold d Reversal.gapPair
    exact (card_insert_le _ _).trans (by simp)
  obtain ⟨f, hf⟩ := choose_pairs d (by simpa using room) size
    (fun t _ _ ne => (family t.1).gapPair_disjoint ne)
  exact ⟨f, hf, small, sep, top, fun t => (family t.1).gains _⟩

end MarkedGrid
end BDR.Sharp
