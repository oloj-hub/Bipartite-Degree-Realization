import BDR.PacketList

/-!
# Packing disjoint groups with the same gain

Suppose that at most K disjoint sets of at most h indices attain
any one sum at any fixed positive size. A maximal packing for a
given size and sum uses at most hK indices. Every other set for the
same size and sum meets these indices, so we can remove one of
them and count smaller sets inductively. Counting all sets of size h
then gives a contradiction when the number of possible sums is small.
-/
open Finset
namespace BDR.Sharp
namespace Groups

variable {ι : Type*} [DecidableEq ι] (A : Finset ι) (d : ι → ℕ)

def fiber (j s : ℕ) := (A.powersetCard j).filter fun P => ∑ i ∈ P, d i = s

omit [DecidableEq ι] in
theorem mem_fiber {j s : ℕ} {P : Finset ι} :
    P ∈ fiber A d j s ↔ (P ⊆ A ∧ P.card = j) ∧ ∑ i ∈ P, d i = s := by
  simp only [fiber, mem_filter, mem_powersetCard]

private lemma maximal (j s : ℕ) :
    ∃ F ⊆ fiber A d (j+1) s, (F : Set (Finset ι)).PairwiseDisjoint id ∧
      ∀ P ∈ fiber A d (j+1) s, ∃ i ∈ F.biUnion id, i ∈ P := by
  classical
  let fs := (fiber A d (j+1) s).powerset.filter (fun F : Finset (Finset ι) => (F : Set (Finset ι)).PairwiseDisjoint id)
  have z : ∅ ∈ fs := by simp [fs]
  obtain ⟨F,hF,mx⟩ := fs.exists_max_image card ⟨_,z⟩
  obtain ⟨sub,disj⟩ := mem_filter.mp hF
  have inc := mem_powerset.mp sub
  refine ⟨F,inc,disj,?_⟩
  intro P hP
  by_contra! miss
  have free (Q) (hQ : Q ∈ F) : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro i hp hq
    exact miss i (mem_biUnion.mpr ⟨Q,hQ,hq⟩) hp
  have fresh : P ∉ F := by
    intro h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by rw [((mem_fiber A d).mp hP).1.2]; omega)
    exact Finset.disjoint_left.mp (free P h) hx hx
  have add : insert P F ∈ fs := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hP inc), ?_⟩
    rw [coe_insert,Set.pairwiseDisjoint_insert_of_notMem (by simpa using fresh)]
    exact ⟨disj,free⟩
  have e := mx _ add
  rw [card_insert_of_notMem fresh] at e
  omega

private lemma fiber_bound {h K : ℕ}
    (few : ∀ j, 0 < j → j ≤ h → ∀ s, ∀ F ⊆ fiber A d j s,
      (F : Set (Finset ι)).PairwiseDisjoint id → F.card ≤ K) :
    ∀ j, j ≤ h → ∀ s, (fiber A d j s).card ≤ (K*h)^j := by
  intro j
  induction j with
  | zero =>
    intro _ s
    simpa [fiber] using card_le_card (filter_subset (fun P => ∑ i ∈ P, d i = s) (A.powersetCard 0))
  | succ j ih =>
    intro hj s
    obtain ⟨F,hF,disj,hit⟩ := maximal A d j s
    let B := F.biUnion id
    have hb : B.card ≤ K*h := by
      refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _ ∈ F, h := sum_le_sum fun P hp =>
          (((mem_fiber A d).mp (hF hp)).1.2.le.trans hj)
        _ = F.card*h := by simp
        _ ≤ K*h := Nat.mul_le_mul_right h (few _ (by omega) hj _ F hF disj)
    let cover (i : ι) := (fiber A d j (s - d i)).image (insert i)
    have sub : fiber A d (j+1) s ⊆ B.biUnion cover := by
      intro P hp
      obtain ⟨i,hi,hip⟩ := hit _ hp
      obtain ⟨⟨sub,sz⟩,val⟩ := (mem_fiber A d).mp hp
      refine mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨P.erase i, (mem_fiber A d).mpr ?_,
        insert_erase hip⟩⟩
      refine ⟨⟨(erase_subset _ _).trans sub,by rw [card_erase_of_mem hip,sz]; omega⟩,?_⟩
      have eq := sum_erase_add _ d hip
      omega
    calc
      _ ≤ ∑ i ∈ B, (cover i).card := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _ ∈ B, (K*h)^j := sum_le_sum fun _ _ => card_image_le.trans (ih (by omega) _)
      _ = B.card * (K*h)^j := by simp
      _ ≤ (K*h)^(j+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ hb

/-- All groups have the same cardinality as well as the same sum.
Multiplicity of equal entries in the input is preserved by using indices. -/
theorem pack {h K M : ℕ} (hh : 0 < h) (hd : ∀ i ∈ A, d i ≤ M)
    (hs : h*M + 1 < 2^h) (many : 2*K*h*h + h ≤ A.card) :
    ∃ j, 0 < j ∧ j ≤ h ∧ ∃ s, ∃ F ⊆ fiber A d j s,
      (F : Set (Finset ι)).PairwiseDisjoint id ∧ K < F.card := by
  by_contra! few
  have upper : A.card.choose h ≤ (K*h)^h * (h*M+1) := by
    rw [← card_powersetCard, ← card_range (h*M+1)]
    refine card_le_mul_card_image_of_maps_to (f := fun P => ∑ i ∈ P, d i)
      ?_ _ (fun s _ => fiber_bound A d few h le_rfl s)
    intro P hp
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hp
    apply mem_range.mpr
    have := sum_le_sum (s := P) (f := d) (g := fun _ => M) fun i hi => hd i (sub hi)
    simpa [sz, Nat.lt_succ_iff] using this
  have contradiction : (A.card+1-h)^h ≤ (2*K*h*h)^h := by
    apply (Nat.pow_sub_le_descFactorial _ _).trans
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    refine (Nat.mul_le_mul (Nat.factorial_le_pow h) (upper.trans (Nat.mul_le_mul_left _ hs.le))).trans ?_
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact le_of_eq (congrArg (· ^ h) (by ac_rfl))
  have := (Nat.pow_le_pow_iff_left hh.ne').mp contradiction
  omega

end Groups
end BDR.Sharp
