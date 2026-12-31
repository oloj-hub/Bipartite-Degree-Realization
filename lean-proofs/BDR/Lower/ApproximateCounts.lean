import BDR.Lower.Halving

/-!
# Approximate counts

At every split with nontrivial children the bounds at the new
ends are as good as at the old ones. At the last split it is enough
to count the probes of a single group. This last step is the only
one that needs the larger constant in Rough.
-/
namespace BDR.Lower.Plan
namespace Validated
variable {p : Plan} {a b : Layout} (h : p.Validated a b p.g)
include h

theorem subdivision {t i j : ℕ} (e : Aligned p.d i j t) (v : j ≤ p.f)
    (u : Close (a.turn i) (p.A₀.turn i) (10*p.W))
    (w : Close (a.before j) (p.A₀.before j) (10*p.W))
    (s : ℕ) (l : i ≤ s) (q : s < j) :
    Close (a.turn s) (p.A₀.turn s) (20*p.W) ∧
      Close (a.before (s+1)) (p.A₀.before (s+1)) (20*p.W) := by
  have z := p.coarse
  have c : 10*p.W ≤ 20*p.W := by omega
  induction t generalizing i j with
  | zero =>
    have k := e.length
    rw [pow_zero] at k
    rw [show s = i by omega, k]
    exact ⟨u.mono c,w.mono c⟩
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl|t₀
    · have k := e.length
      change i+2 = j at k
      have x := h.central e (k := i+1) rfl v u w
      have y : |dx (a.turn (i+1)) (p.A₀.turn (i+1))| ≤ 2*p.W := x
      rcases (show s = i ∨ s = i+1 by omega) with g|g
      · subst s
        refine ⟨u.mono c,⟨?_,x.trans (by omega)⟩⟩
        have := abs_le.mp (h.one_group (i := i) (by omega))
        have := abs_le.mp u.row
        rw [abs_le]
        omega
      · subst s
        rw [show i+1+1 = j from k]
        refine ⟨⟨?_,y.trans (by omega)⟩,w.mono c⟩
        have b := abs_le.mp (h.one_group (i := i+1) (by omega))
        rw [show i+1+1 = j from k] at b
        have := abs_le.mp w.row
        rw [abs_le]
        omega
    · let k := i+2^t
      obtain ⟨L,H,_⟩ := e.halves (i := k) rfl
      obtain ⟨U,V⟩ := h.propagate e (k := k) rfl v t₀ u w
      rcases lt_or_ge s k with a₁|a₂
      · have := H.length
        exact ih L (by omega) u U l a₁
      · exact ih H v V w a₂ q

theorem left_bound : Close (a.turn 0) (p.A₀.turn 0) (10*p.W) := by
  have := p.wp
  rw [h.init_eq.1]
  constructor <;> simp [dx,dy] <;> omega

theorem right_bound : Close (a.before p.f) (p.A₀.before p.f) (10*p.W) := by
  have u := h.final_turn
  have m := y_shift (a.turn p.f) (p.A₀.turn p.f)
  rw [Groups.y_turn,Groups.y_turn,y_shift (a.before p.f) (p.A₀.before p.f),u.2] at m
  have b := h.includedA.rows (i := p.f) le_rfl
  have d := p.xA_count (i := p.f) le_rfl
  rw [Vend] at b d
  have := p.coarse
  have := p.gp
  have := num_nn (a.X p.f)
  refine ⟨?_,?_⟩
  · rw [abs_le]
    omega
  · have z : dx (a.before p.f) (p.A₀.before p.f) = 0 := u.1
    rw [z,abs_zero]
    omega

theorem rough : p.Rough a := by
  have e : Aligned p.d 0 p.f p.d :=
    ⟨le_rfl,dvd_zero _,(zero_add _).trans p.depth.symm⟩
  have u := h.subdivision e le_rfl h.left_bound h.right_bound
  exact ⟨fun i hi => (u i (Nat.zero_le _) hi).1,fun i hi => (u i (Nat.zero_le _) hi).2⟩

end Validated

theorem recovered (p : Plan) (e : p.boards.accepts (Boards.slack p.g)) :
    feasible p.f p.L p.J p.g := by
  obtain ⟨_,_,h⟩ := p.unpack e
  exact h.recover h.rough

end BDR.Lower.Plan
