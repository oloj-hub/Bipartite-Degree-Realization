import BDR.Lower.Unweave

/-! # Reassembling the chain from the two paths -/
namespace BDR.Lower.Plan

def weave {α : Type} (x y : ℕ → α) (i : ℕ) := if i%2 = 0 then x (i/2) else y (i/2)

@[simp] theorem weave_even {α : Type} (x y : ℕ → α) (i : ℕ) :
    weave x y (2*i) = x i := by simp [weave]
@[simp] theorem weave_odd {α : Type} (x y : ℕ → α) (i : ℕ) :
    weave x y (2*i+1) = y i := by
  rw [weave,if_neg (by omega),show (2*i+1)/2=i by omega]

theorem parity (i : ℕ) : (∃ j, i = 2*j) ∨ (∃ j, i = 2*j+1) := by
  by_cases h : i%2 = 0
  · exact .inl ⟨i/2,by omega⟩
  · exact .inr ⟨i/2,by omega⟩

variable (p : Plan)

theorem interleave {d : ℤ} (h : p.parallel d) : feasible p.f p.L p.J d := by
  obtain ⟨v,a,b,g,l,r,y,z,u,w⟩ := h
  refine ⟨weave v.ax v.byCol,weave v.ay (fun i => v.bx (i+1)),weave a b,
    ⟨g.first,?_,?_,?_⟩,l,r,?_,?_,?_⟩
  · rw [weave_even]
    exact g.last
  · intro i hi
    rcases parity i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [weave_odd,weave_even]
      exact (g.Y j (by omega)).symm
    · rw [show 2*j+1+1 = 2*(j+1) by omega,weave_even,weave_odd]
      exact g.X (j+1) (by omega) (by omega)
  · intro i hi
    rcases parity i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [weave_even,weave_even]
      have t := g.A j (by omega)
      exact ⟨t.rows,t.cols⟩
    · rw [weave_odd,weave_odd]
      have t := g.B j (by omega)
      exact ⟨t.cols,t.rows⟩
  · rw [weave_odd,z]
  · rw [show 2*p.f+2 = 2*(p.f+1) by omega,weave_even,y]
  · intro i hi
    rcases parity i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [show 2*j+2=2*(j+1) by omega,weave_even,weave_even,weave_even,weave_even]
      exact u j (by omega)
    · rw [show 2*j+1+2=2*(j+1)+1 by omega,weave_odd,weave_odd,weave_odd,weave_odd]
      exact (w j (by omega)).symm

theorem allocated {v : Margins} (h : p.Distributed v) :
    Allot (p.f+1) p.supplyA p.supplyB (p.pathA v) (p.pathB v) := by
  constructor
  · intro i hi
    rcases Nat.eq_zero_or_pos i with rfl|e
    · simp only [supplyA,supplyB,pathA,pathB,lt_self_iff_false,if_false,rowBlock,h.first]
      simpa only [full_zero,full_shift,Guard.full_stockX] using
        Share.refl (shiftStock (p.left 0) (p.frame.stockX (p.V 0+p.half) p.rest (p.AX 0))) 0
    · simp only [supplyA,supplyB,pathA,pathB,if_pos e]
      exact (p.frame.stockX_share (h.X _ e (by omega)) _ _ _ _).shifted _
  · intro i _
    have u := Share.refl (p.supplyA.P i) (p.supplyB.P i)
    simp only [supplyA,supplyB,pathA,pathB,apply_ite full,stake_all,full_zero] at u ⊢
    exact u
  · intro i hi
    have u := Share.refl ((0,p.gapA i) : Stock) ((0,p.gapB i) : Stock)
    rw [full_pair,full_pair,zero_add,zero_add] at u
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|d
    · simp only [supplyA,supplyB,pathA,pathB,lt_self_iff_false,if_false,colBlock,h.last]
      have e := Share.refl (shiftStock (p.baseY p.f) (p.frame.stockY (p.AY p.f))) 0
      rw [full_shift,Guard.full_stockY,full_zero] at e
      exact e.add u
    · simp only [supplyA,supplyB,pathA,pathB,if_pos d]
      exact ((p.frame.stockY_share (h.Y _ d)).shifted _).add u

end BDR.Lower.Plan
