import BDR.Lower.Inventory

/-! # Separating the even and odd edges -/
namespace BDR.Lower
open Multiset

theorem share_inside {p q : Stock} {x y : Bag} {b : ℤ}
    (h : Share p q x y) (a : Inside (full p) b) (c : Inside (full q) b) :
    Inside x b ∧ Inside y b := by
  have e : Inside (full p + full q) b :=
    fun _ hu => (mem_add.mp hu).elim (a _) (c _)
  exact ⟨e.sub h.left,e.sub h.right⟩

namespace Plan
variable (p : Plan) {v : Margins}

structure Division (v : Margins) : Prop where
  first : v.ax 0 = full (p.AX 0)
  last : v.ay p.f = full (p.AY p.f)
  X : ∀ i, 0 < i → i ≤ p.f → Share (p.AX i) (p.BX i) (v.ax i) (v.bx i)
  Y : ∀ i < p.f, Share (p.AY i) (p.BY i) (v.ay i) (v.byCol i)

theorem regularX {i : ℕ} (hi : 0 < i) (h : i ≤ p.f) :
    Bounded p.L (p.AX i) ∧ Bounded p.L (p.BX i) := by
  have a := (p.aReg h).tile
  have b := (p.bReg (show i-1 < p.f by omega)).tile
  rw [Nat.sub_add_cancel hi] at b
  exact ⟨⟨a.left,a.rows.le⟩,⟨b.right,b.cols.le⟩⟩

theorem regularY {i : ℕ} (h : i < p.f) :
    Bounded p.L (p.AY i) ∧ Bounded p.L (p.BY i) :=
  ⟨⟨(p.aReg h.le).tile.right,(p.aReg h.le).tile.cols.le⟩,
    ⟨(p.bReg h).tile.left,(p.bReg h).tile.rows.le⟩⟩

theorem sized_of_counts (h : p.Division v)
    (a : ∀ i ≤ p.f, num (v.ax i) = p.L ∧ num (v.ay i) = p.L)
    (b : ∀ i < p.f, num (v.bx (i+1)) = p.L ∧ num (v.byCol i) = p.L) : p.Distributed v := by
  have r (i) (hi : 0 < i) (m : i ≤ p.f) :=
    share_inside (h.X i hi m) (p.regularX hi m).1.range (p.regularX hi m).2.range
  have c (i) (m : i < p.f) :=
    share_inside (h.Y i m) (p.regularY m).1.range (p.regularY m).2.range
  refine ⟨⟨?_,?_⟩,h.first,h.last,h.X,h.Y⟩
  · intro i hi
    refine ⟨(a i hi).1,(a i hi).2,?_,?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl|m
      · rw [h.first]; exact (p.aReg hi).tile.left
      · exact (r i m hi).1
    · rcases hi.eq_or_lt with rfl|m
      · rw [h.last]; exact (p.aReg le_rfl).tile.right
      · exact (c i m).1
  · intro i hi
    exact ⟨(b i hi).1,(b i hi).2,(r (i+1) (Nat.succ_pos _) hi).2,(c i hi).2⟩

def parallel (d : ℤ) : Prop :=
  ∃ (v : Margins) (a b : ℕ → ℤ), p.Distributed v ∧
    a 0 = d ∧ b 0 = d ∧ a (p.f+1) = d ∧ b p.f = d ∧
    (∀ i ≤ p.f, Pass (v.ax i) (v.ay i) (a i) (a (i+1))) ∧
    (∀ i < p.f, Pass (v.bx (i+1)) (v.byCol i) (b i) (b (i+1)))

theorem separate {d : ℤ} (h : feasible p.f p.L p.J d) : p.parallel d := by
  obtain ⟨x,y,c,e,l,r,g,k,u⟩ := h
  let v : Margins := ⟨fun i => x (2*i),fun i => y (2*i),fun i => y (2*(i-1)+1),
    fun i => x (2*i+1)⟩
  have z : p.Division v := by
    refine ⟨e.first,e.last,?_,?_⟩
    · intro i hi m
      have s := e.share (2*(i-1)+1) (by omega)
      rw [show 2*(i-1)+1+1 = 2*i by omega] at s
      exact s
    · intro i hi
      exact (e.share (2*i) (by omega)).symm
  refine ⟨v,fun i => c (2*i),fun i => c (2*i+1),
    p.sized_of_counts z (fun i hi => e.counts _ (by omega)) ?_,l,r,
    by dsimp only; rw [show 2*(p.f+1) = 2*p.f+2 by omega,k],g,?_,?_⟩
  · intro i hi
    exact (e.counts (2*i+1) (by omega)).symm
  · intro i hi
    dsimp only
    rw [show 2*(i+1) = 2*i+2 by omega]
    exact u _ (by omega : 2*i ≤ 2*p.f)
  · intro i hi
    dsimp only
    rw [show 2*(i+1)+1 = 2*i+1+2 by omega]
    exact (u (2*i+1) (by omega)).symm

end Plan
end BDR.Lower
