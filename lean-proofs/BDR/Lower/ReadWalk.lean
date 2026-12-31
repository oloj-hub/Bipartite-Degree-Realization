import BDR.Lower.Trace

/-! # Reading the circuit back from any choice of signs -/
namespace BDR.Lower.Ticks

variable {xs : List Stroke} {f q : ℕ}

theorem backward (hq : xs.length+2 ≤ q) (hs : ∀ p ∈ xs, p.Bound (2*f))
    (h : (build f q xs).Possible) : ∃ s t, Runs xs s t := by
  obtain ⟨y,v⟩ := h
  let z (j : ℕ) : State := fun i =>
    if i < 2*f then color (y (i+1) (4*(j+1))) else 0
  refine ⟨_,_,states_run xs z ?_⟩
  intro j p hp
  have hj : j < xs.length := by
    by_contra hn
    simp [List.getElem?_eq_none (by omega : xs.length ≤ j)] at hp
  have bp := hs p (List.mem_of_getElem? hp)
  have up : 4*(j+1)+3 < (build f q xs).p := by dsimp [build]; omega
  constructor
  · intro i
    by_cases hi : i < 2*f
    · have step (r : ℕ) (hr : r < 4) :
          EitherSign (y (i+1) (4*(j+1)+r+1)-y (i+1) (4*(j+1)+r))
            (length (mode (some p) i) r) := by
        have e := v.step (i+1) (by simp [Walk.last,build]; omega)
          (4*(j+1)+r) (by omega)
        simpa [build,show i+1 ≤ 2*f by omega,show (4*(j+1)+r)/4 = j+1 by omega,
          show (4*(j+1)+r)%4 = r by omega,hp] using e
      simp only [z,if_pos hi,← accepts_rule]
      rw [show 4*(j+1+1) = 4*(j+1)+3+1 by omega]
      exact decode (step 0 (by decide)) (step 1 (by decide)) (step 2 (by decide)) (step 3 (by decide))
    · have out : ¬p.moves i := by unfold Stroke.moves; have := bp.1; omega
      simp [Stroke.rule,out,z,hi]
  · intro i hi
    have b : i+1 < 2*f := by have := bp.2; unfold Stroke.joins at hi; omega
    have e := v.join (i+1) (by simp [Walk.last,build]; omega) _ up (by
      simp [build,b,show (4*(j+1)+3)/4 = j+1 by omega,
        show (4*(j+1)+3)%4 = 3 by omega,hp,links,hi])
    simp [z,b,show i < 2*f by omega,show 4*(j+1+1) = 4*(j+1)+3+1 by omega,e]

end BDR.Lower.Ticks
