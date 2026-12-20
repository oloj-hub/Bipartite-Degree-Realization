import BDR.GridSupply
import BDR.MarkedGrid

/-!
# From contact tracks to marks

Keep the left endpoint of every fourth track. For two marks, the
window from the first track through the last has width at least their
distance. Enlarging that window by two tracks on each side still keeps
it between the two neighboring marks.
-/

namespace BDR.Sharp
open OrderedGrid

variable {n h q : ℕ} {d : ℕ → ℕ} {R S : Finset ℕ} {isX : ℕ → Bool} {f g : ℕ → ℕ → ℕ}

private theorem marked_interface {G : Grid n h (4*(q+2))}
    (T : G.TokenData n d R S isX) {i l a b : ℕ} {u v : ℕ → ℕ} {D : Finset ℕ}
    (hi : i < h) (hl : l < h) (ha : 0 < a) (hab : a < b) (hb : b+1 < q)
    (hd : D ⊆ G.up i ∪ G.down i)
    (hu : ∀ j, j < 4*(q+2) → G.low n isX i j 1 ≤ u j ∧ u j ≤ G.high n isX i j 1)
    (hv : ∀ j, j < 4*(q+2) → G.low n isX l j 1 ≤ v j ∧ v j ≤ G.high n isX l j 1)
    (hc : ∀ j, 0 < j → j+1 < 4*(q+2) →
      Grid.Bracket (D.val.map d) (u j) (v (j-1)) (v (j+1))) :
    G.lo l (4*b+4) - G.lo l (4*a+4) ≤
      (D.filter (fun x => G.lo i (4*(a-1)+4) ≤ G.pos i x ∧ G.pos i x ≤ G.lo i (4*(b+1)+4))).card := by
  let A := 4*a+4
  let s := 4*(b-a)+1
  have endTrack : A+s = 4*b+4+1 := by unfold A s; omega
  have H := (T.interface (a := A) (s := s) hi hl (by unfold A; omega)
    (by unfold s; omega) (by omega) hd hu hv hc).1
  have width : G.lo l (4*b+4) - G.lo l (4*a+4) ≤ G.span l A s := by
    unfold Grid.span
    rw [endTrack]
    exact Nat.sub_le_sub_right (G.track l _ hl (by omega)).1.le _
  apply (width.trans H).trans
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hx, h₁, h₂⟩ := Finset.mem_filter.mp hx
  have left : G.lo i (4*(a-1)+4) < G.lo i (A-2) :=
    (G.track i _ hi (by omega)).1.trans_le
      (G.ordered i _ _ hi (by omega) (by unfold A; omega) (by unfold A; omega))
  have right : G.hi i (A-2+(s+4)) ≤ G.lo i (4*(b+1)+4) :=
    G.ordered i _ _ hi (by omega) (by unfold A s; omega) (by omega)
  exact Finset.mem_filter.mpr ⟨hx, left.le.trans h₁, h₂.le.trans right⟩

/-- Obtain a marked grid from the two contact coordinates on each
interface, including those next to the first and last rows. -/
def makeMarked (G : Grid n h (4*(q+2))) (C : G.ContactData n d R S isX f g)
    (B : Grid.Brackets h (4*(q+2)) d R S f g)
    (hD : Disjoint S R) (hcard : (S ∪ R).card ≤ n)
    (hgrade : ∀ v ∈ S ∪ R, d v ≤ n)
    (pack : ∀ i j, i < h → j+1 < q →
      GridPacket (G.pos i) S R (G.lo i (4*j+4)) (G.lo i (4*(j+1)+4))) :
    MarkedGrid n h q where
  mark i j := G.lo i (4*j+4)
  up _ := S
  down _ := R
  pos := G.pos
  strict i a b hi hab hb :=
    (G.track i _ hi (by omega)).1.trans_le (G.ordered i _ _ hi (by omega) (by omega) (by omega))
  mark_le i a hi ha := by
    obtain ⟨hl, hu⟩ := G.track i (4*a+4) hi (by omega)
    exact hl.le.trans hu
  disjoint _ _ := hD
  card_le _ _ := hcard
  pos_le i v hi hv := by
    have hv' : v ∈ G.up i ∪ G.down i := by
      rw [C.tokens.up i hi, C.tokens.down i hi]
      exact hv
    cases e : isX i with
    | false => rw [C.tokens.inc i v hi e hv']; exact hgrade v hv
    | true =>
      have := C.tokens.dec i v hi e hv'
      omega
  supply i a b hi ha hab hb := by
    constructor
    · apply marked_interface C.tokens (u := f i) (v := g i) (by omega) hi ha hab hb
      · rw [C.tokens.down i (by omega)]
        exact Finset.subset_union_right
      · exact fun j => C.first i j hi
      · exact fun j => C.second i j hi
      · exact fun j => B.first i j hi
    · apply marked_interface C.tokens (u := g i) (v := f i) hi (by omega) ha hab hb
      · rw [C.tokens.up (i+1) hi]
        exact Finset.subset_union_left
      · exact fun j => C.second i j hi
      · exact fun j => C.first i j hi
      · exact fun j => B.second i j hi
  localBalance := pack

end BDR.Sharp
