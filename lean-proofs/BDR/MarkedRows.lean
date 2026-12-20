import BDR.Expanded
import BDR.MarkedGrid
import BDR.PacketList
import BDR.BlockProfile
import Mathlib.Data.Fin.Rev

/-!
# Packets in the gaps between marks

Use the two consecutive blocks supplied by the gap lemma. Maximality
gives pairs of occurrences with equal degree sums there. On a decreasing
row, reversing the order of pairs restores their order in positions.
Equality of sums survives because both sides contain the same number
of occurrences.
-/

namespace BDR.Sharp
open Finset Layout

variable {n m H q : ℕ} {T : ℕ → ℕ → ℤ} {t : Grade n}
  {b : Grade n → Grade m} {l u : Grade m → Grade n}
  {d : Fin n → ℕ} {s : Finset (Fin n)} {R S : Finset ℕ}

private theorem swap_packet {p : ℕ → ℕ} {a c : ℕ}
    (h : GridPacket p R S a c) : GridPacket p S R a c := by
  obtain ⟨k,I,x,y,ne,side,ord,eq⟩ := h
  refine ⟨k,I,y,x,ne,?_,?_,eq.symm⟩
  · intro i hi
    obtain ⟨hx,hy,hne,hl,hu⟩ := side i hi
    rw [min_comm, max_comm]
    exact ⟨hy,hx,hne.symm,hl,hu⟩
  · intro i hi j hj hij
    rw [max_comm,min_comm]
    exact ord i hi j hj hij

private theorem reverse_packet {p : ℕ → ℕ} {a c k : ℕ}
    {I : Finset (Fin k)} {x y : Fin k → ℕ} (ne : I.Nonempty)
    (side : ∀ i ∈ I, x i ∈ R ∧ y i ∈ S ∧ p (x i) ≠ p (y i) ∧
      a < min (p (x i)) (p (y i)) ∧ max (p (x i)) (p (y i)) < c)
    (ord : ∀ i ∈ I, ∀ j ∈ I, i < j →
      max (p (x j)) (p (y j)) < min (p (x i)) (p (y i)))
    (eq : ∑ i ∈ I, p (x i) = ∑ i ∈ I, p (y i)) :
    GridPacket p R S a c := by
  refine ⟨k,I.image Fin.rev,fun i => x i.rev,fun i => y i.rev,ne.image _,?_,?_,?_⟩
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    simpa only [Fin.rev_rev] using side u hu
  · intro i hi j hj hij
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    simpa only [Fin.rev_rev] using ord v hv u hu (Fin.rev_lt_rev.mp hij)
  · rw [sum_image Fin.rev_injective.injOn, sum_image Fin.rev_injective.injOn]
    simpa only [Fin.rev_rev] using eq

private theorem packet_in_gap {L U : Grade n} {a c : ℕ} {X : Bool}
    (h : HasSmallPacket d (vertices d L U) (s ∩ vertices d L U))
    (gap : ∀ y : Grade n, L ≤ y → y ≤ U →
      a < (if X then n-y.val else y.val) ∧ (if X then n-y.val else y.val) < c) :
    GridPacket (fun v => if X then n - extendGrades d v else extendGrades d v)
      (occurrences s) (occurrences sᶜ) a c := by
  obtain ⟨I,x,y,ne,side,ord,eq⟩ := h
  have in_gap (v : Fin n) (hv : v ∈ vertices d L U) :
      d v ≤ n ∧ a < (if X then n-d v else d v) ∧ (if X then n-d v else d v) < c := by
    obtain ⟨hl,hu⟩ := (mem_filter.mp hv).2
    have hU := U.isLt
    exact ⟨by omega, gap ⟨d v,by omega⟩ (Fin.le_def.mpr hl) (Fin.le_def.mpr hu)⟩
  have occ (s' : Finset (Fin n)) (i : Fin n) (hi : i ∈ s') : i.val ∈ occurrences s' :=
    mem_map.mpr ⟨i,hi,rfl⟩
  let p (v : ℕ) := if X then n - extendGrades d v else extendGrades d v
  have positions (i) (hi : i ∈ I) :
      (x i).val ∈ occurrences s ∧ (y i).val ∈ occurrences sᶜ ∧
        p (x i).val ≠ p (y i).val ∧ a < min (p (x i).val) (p (y i).val) ∧
        max (p (x i).val) (p (y i).val) < c := by
    obtain ⟨hx,hxs,hy,hys,hne⟩ := side i hi
    refine ⟨occ s _ (mem_inter.mp hxs).1,occ sᶜ _
      (mem_compl.mpr (fun h' => hys (mem_inter.mpr ⟨h',hy⟩))),?_⟩
    have hx' := in_gap _ hx
    have hy' := in_gap _ hy
    cases hX : X <;> simp [p,hX] at hx' hy' ⊢ <;> omega
  have total : ∑ i ∈ I, p (x i).val = ∑ i ∈ I, p (y i).val := by
    cases hX : X
    · simpa [p,hX] using eq
    · simp [p,hX]
      have hx (i) (hi : i ∈ I) := (in_gap _ (side i hi).1).1
      have hy (i) (hi : i ∈ I) := (in_gap _ (side i hi).2.2.1).1
      rw [sum_tsub_distrib I hx, sum_tsub_distrib I hy, eq]
  by_cases hX : X = true
  · apply reverse_packet (p := p) (x := fun i => (x i).val) (y := fun i => (y i).val)
      ne positions _ total
    intro i hi j hj hij
    have hsep := ord i hi j hj hij
    have := (in_gap _ (side j hj).1).1
    have := (in_gap _ (side j hj).2.2.1).1
    simp [p,hX]
    omega
  · refine ⟨_,I,fun i => (x i).val,fun i => (y i).val,ne,positions,?_,total⟩
    intro i hi j hj hij
    simpa [hX] using ord i hi j hj hij

/-- Every pair of successive marks encloses a packet in the original
occurrences, including in the transposed orientation. -/
theorem local_balance (hb : Monotone b) (onto : Function.Surjective b)
    (sep : ∀ i j : Grade n, GreedyContact n T i.val j.val → min i j ≤ t ∧ t ≤ max i j)
    (fibers : ∀ i y, b y = i ↔ l i ≤ y ∧ y ≤ u i)
    (packets : ∀ i j : Grade m, i.val+1 = j.val → i ≠ b t → j ≠ b t →
      HasSmallPacket d (vertices d (l i) (u j)) (s ∩ vertices d (l i) (u j)))
    (A : Tracks (blockX b) (blockY b) (@Turn.tag n T t) H (4*(q+2)))
    (W : Tracks Turn.X Turn.Y (@Turn.tag n T t) H (4*(q+2)))
    (lo : ∀ i j, i < H → j < 4*(q+2) → ∃ z : Grade n,
      W.lo i j = (if W.isX i then n-z.val else z.val) ∧
      A.lo i j = (if W.isX i then m-(b z).val else (b z).val))
    (sides : (R = occurrences s ∧ S = occurrences sᶜ) ∨ (R = occurrences sᶜ ∧ S = occurrences s))
    (disj : ∀ a c : Turn n T t, Turn.X a + Turn.Y c < n) :
    ∀ i j, i < H → j+1 < q →
      GridPacket ((W.grid (extendGrades d) R S disj).pos i) S R
        (W.lo i (4*j+4)) (W.lo i (4*(j+1)+4)) := by
  intro i j hi hj
  obtain ⟨a,c,hac,ha,hc,gap⟩ := mark_gap hb onto sep fibers A W lo i (4*j+4) hi (by omega)
  rw [show 4*(j+1)+4 = 4*j+4+4 by omega]
  have pack := packet_in_gap (X := W.isX i) (packets a c hac ha hc) gap
  rcases sides with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact swap_packet pack
  · exact pack

end BDR.Sharp
