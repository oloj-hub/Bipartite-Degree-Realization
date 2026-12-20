import BDR.GridPacketTotals
import BDR.GridFunding

/-! Implement the signed corrections in the additional family by
choosing the appropriate direction for each reserved pair of gaps. -/
open Finset
namespace BDR.Sharp
variable {n H q i : ℕ} {G : MarkedGrid n H q} {I U : Type*}

def Available (G : MarkedGrid n H q) (row lo hi : U → ℕ)
    (e : U → ℤ) (b : U → ℝ) : Prop :=
  ∀ u, ∃ p : GridSelection, p.Funded (G.pos (row u)) (G.up (row u)) (G.down (row u))
    (lo u) (hi u) (e u) (b u)

theorem available_zero (G : MarkedGrid n H q) (row lo hi : U → ℕ) :
    Available G row lo hi (fun _ => 0) (fun _ => 0) :=
  fun _ => ⟨_,GridSelection.empty_funded _ _ _ _ _⟩

namespace MarkedGrid.Reversal

theorem realize (r : G.Reversal i) {l h : ℕ} (hi : i < H)
    (hr : r.right+1 < q) (hl : l ≤ G.mark i r.left) (hu : G.mark i (r.right+1) ≤ h)
    {e : ℤ} (hc : e = 0 ∨ e = r.gain ∨ e = -(r.gain : ℤ)) :
    ∃ p : GridSelection, p.support ⊆ r.support ∧
      p.Funded (G.pos i) (G.up i) (G.down i) l h e |(e : ℝ)| := by
  have bounds (v) (hv : v ∈ r.support) : l ≤ G.pos i v ∧ G.pos i v ≤ h := by
    have ord := G.mark_mono hi r.ordered.le hr.le
    rcases r.in_gap v hv with h|h
    · have := G.mark_mono hi (show r.left+1 ≤ r.right+1 from Nat.succ_le_succ r.ordered.le) hr
      unfold InGap at h
      omega
    · unfold InGap at h
      omega
  obtain ⟨_,eq,hmono⟩ := r.positive hi hr.le
  rcases hc with rfl|rfl|rfl
  · refine ⟨GridSelection.empty,by simp [GridSelection.empty, GridSelection.support],?_⟩
    simpa using GridSelection.empty_funded (G.pos i) (G.up i) (G.down i) l h
  · have sub : (GridSelection.single r.x r.y).support ⊆ r.support := by
      simp [GridSelection.single,GridSelection.support,support]
    refine ⟨_,sub,?_⟩
    rw [← eq]
    exact GridSelection.funded_of_mono ⟨by simpa [GridSelection.single] using r.up,
      by simpa [GridSelection.single] using r.down, fun v hv => bounds v (sub hv)⟩ (.inl hmono)
  · have sub : r.neg.support ⊆ r.support := subset_union_right
    refine ⟨r.neg,sub,?_⟩
    rw [← eq, ← r.opposite]
    exact GridSelection.funded_of_mono ⟨r.negUp,r.negDown,fun v hv => bounds v (sub hv)⟩
      (.inr r.antitone)

end MarkedGrid.Reversal

theorem packet_available [Fintype I] [DecidableEq U]
    (v : I → U) (row lo hi : U → ℕ) (r : ∀ t, G.Reversal (row (v t)))
    (inside : ∀ t, row (v t) < H ∧ (r t).right+1 < q ∧
      lo (v t) ≤ G.mark (row (v t)) (r t).left ∧
      G.mark (row (v t)) ((r t).right+1) ≤ hi (v t))
    (sep : ∀ t t', t ≠ t' → Disjoint (r t).gapPair (r t').gapPair)
    (c : I → ℤ) (hc : ∀ t, c t = 0 ∨ c t = (r t).gain ∨ c t = -((r t).gain : ℤ)) :
    Available G row lo hi (Packet.gain v c) (Packet.cost v c) := by
  intro u
  let S := univ.filter fun t => v t = u
  have dis (t) (ht : t ∈ S) (j) (hj : j ∈ S) (ne : t ≠ j) :
      Disjoint (r t).support (r j).support := by
    have eq := (mem_filter.mp ht).2.trans (mem_filter.mp hj).2.symm
    have aux : ∀ (k : ℕ) (s : G.Reversal k), k = row (v t) →
        s.right+1 < q → Disjoint (r t).gapPair s.gapPair → Disjoint (r t).support s.support := by
      rintro k s rfl hk h
      exact MarkedGrid.Reversal.support_disjoint (inside t).1
        (by have := (inside t).2.1; omega) (by omega) h
    exact aux _ (r j) (congrArg row eq.symm) (inside j).2.1 (sep _ _ ne)
  have parts (t) (ht : t ∈ S) :
      ∃ p : GridSelection, p.support ⊆ (r t).support ∧
        p.Funded (G.pos (row u)) (G.up (row u)) (G.down (row u))
          (lo u) (hi u) (c t) |(c t : ℝ)| := by
    rw [← (mem_filter.mp ht).2]
    obtain ⟨a,b,l,h⟩ := inside t
    exact (r t).realize a b l h (hc t)
  obtain ⟨p,_,hp⟩ := GridSelection.bundle (g := c) (w := fun t => |(c t : ℝ)|)
    (W := fun t => (r t).support) S parts dis
  exact ⟨p,hp⟩

end BDR.Sharp
