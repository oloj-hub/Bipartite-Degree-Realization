import BDR.Tests
import BDR.Necessity

open Finset
namespace BDR

variable {n : ℕ}

/-- At cutoff i, c i counts the selected degrees strictly over i,
and e i is their total excess. All consistency checks are local. -/
def ProfileOK (d : Fin n → ℕ) (c e : Grade n → ℕ) : Prop :=
  c (Fin.last n) = 0 ∧ e (Fin.last n) = 0 ∧
    ∀ i j : Grade n, i.val + 1 = j.val →
      c j ≤ c i ∧
      c i ≤ c j + (univ.filter (fun v => d v = j.val)).card ∧
      e i = e j + c i

variable {d : Fin n → ℕ} {c e : Grade n → ℕ}

/-- Lowering the cutoff by one admits exactly one degree class. -/
theorem count_gt_step (d : Fin n → ℕ) (s : Finset (Fin n)) (i : ℕ) :
    (s.filter (fun v => i < d v)).card =
      (s.filter (fun v => i+1 < d v)).card + (s.filter (fun v => d v = i+1)).card := by
  simp only [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  split <;> split <;> split <;> omega

private theorem excess_gt_step (d : Fin n → ℕ) (s : Finset (Fin n)) (i : ℕ) :
    excess d s i = excess d s (i+1) + (s.filter (fun v => i < d v)).card := by
  rw [excess, excess, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  split <;> omega

theorem profileOK_of_subset (hd : ∀ v, d v < n) (s : Finset (Fin n)) :
    ProfileOK d (fun z => (s.filter (fun v => z.val < d v)).card)
      (fun z => excess d s z.val) := by
  constructor
  · have h : ∀ v, ¬ n < d v := fun v => (hd v).le.not_gt
    simp [h]
  constructor
  · exact sum_eq_zero fun v _ => Nat.sub_eq_zero_of_le (hd v).le
  · intro i j hij
    simp only [← hij]
    have h := count_gt_step d s i.val
    have hle := card_le_card (filter_subset_filter (fun v => d v = i.val + 1)
      (subset_univ s))
    exact ⟨by omega, by omega, excess_gt_step d s i.val⟩

/-- Choose the required multiplicity independently within each positive
degree class. A vertex in the union belongs to a unique such class. -/
private theorem select_profile_classes (p : ProfileOK d c e) :
    ∃ s : Finset (Fin n), ∀ i : Fin n,
      (s.filter (fun v => d v = i.val+1)).card = c i.castSucc - c i.succ := by
  have h : ∀ i : Fin n, ∃ t : Finset (Fin n),
      t ⊆ univ.filter (fun v => d v = i.val+1) ∧ t.card = c i.castSucc - c i.succ := by
    intro i
    apply exists_subset_card_eq
    have hle := (p.2.2 i.castSucc i.succ rfl).2.1
    rw [Fin.val_succ] at hle
    omega
  obtain ⟨t, ht⟩ := Classical.axiomOfChoice h
  refine ⟨univ.biUnion t, fun i => ?_⟩
  have heq : (univ.biUnion t).filter (fun v => d v = i.val+1) = t i := by
    ext v
    constructor
    · intro hv
      obtain ⟨hm, hi⟩ := mem_filter.mp hv
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hm
      have hd := (mem_filter.mp ((ht j).1 hj)).2
      have hji : j = i := Fin.ext (by omega)
      exact hji ▸ hj
    · intro hv
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, hv⟩,
        (mem_filter.mp ((ht i).1 hv)).2⟩
  exact heq ▸ (ht i).2

/-- The local threshold tests are exactly the profiles of allocations to
one side. The witnessing subset can omit all vertices of degree zero. -/
theorem profileOK_iff (hd : ∀ v, d v < n) :
    ProfileOK d c e ↔ ∃ s : Finset (Fin n),
      (∀ z : Grade n, c z = (s.filter (fun v => z.val < d v)).card) ∧
      (∀ z : Grade n, e z = excess d s z.val) := by
  constructor
  · intro p
    obtain ⟨s, hs⟩ := select_profile_classes p
    have actual := profileOK_of_subset hd s
    have both : ∀ z : Grade n,
        c z = (s.filter (fun v => z.val < d v)).card ∧ e z = excess d s z.val := by
      intro z
      induction z using Fin.reverseInduction with
      | last => exact ⟨p.1.trans actual.1.symm, p.2.1.trans actual.2.1.symm⟩
      | cast i ih =>
        obtain ⟨hle, _, he⟩ := p.2.2 i.castSucc i.succ rfl
        have hc := count_gt_step d s i.val
        rw [hs i] at hc
        have hc' : c i.castSucc = (s.filter (fun v => i.val < d v)).card := by
          rw [hc, ← Fin.val_succ, ← ih.1]
          exact (Nat.add_sub_of_le hle).symm
        refine ⟨hc', ?_⟩
        rw [he, ih.2, hc']
        exact (excess_gt_step d s i.val).symm
    exact ⟨s, fun z => (both z).1, fun z => (both z).2⟩
  · rintro ⟨s, hc, he⟩
    rw [funext hc, funext he]
    exact profileOK_of_subset hd s

end BDR
