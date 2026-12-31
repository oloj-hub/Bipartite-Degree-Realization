import BDR.Lower.Along

/-!
# The two paths

In A, the extra vertical rows precede a rectangle and the probes
follow it. In B, the probes precede a rectangle and the extra
vertical rows follow it. Thus an A step goes from one 'before'
cut to the next. A B step joins consecutive 'turn' cuts.
-/
namespace BDR.Lower
namespace Groups
variable (a : Layout)

def stepA (i : ℕ) : Selection := (a.X i+a.P i,a.Y i)
def stepB (i : ℕ) : Selection := (a.P i+a.X (i+1),a.Y i)

theorem a_next (i : ℕ) : a.before (i+1) = a.before i + a.stepA i := by
  simp only [before,stepA,rows_step,cols_step,Prod.mk_add_mk,add_assoc]
theorem b_next (i : ℕ) : a.turn (i+1) = a.turn i + a.stepB i := by
  simp only [turn,stepB,rows_step,cols_step,Prod.mk_add_mk,add_assoc]

end Groups
namespace Plan
variable (p : Plan) {v : Margins} {i : ℕ}

def posA (i : ℕ) : Point :=
  if i ≤ p.f then (p.left i,p.bottom i-p.V i) else (p.m,p.ra)
def posB (i : ℕ) : Point := if i = 0 then (p.start,0) else (p.right i,p.low i)

@[simp] theorem posA_zero : p.posA 0 = (0,0) := by simp [posA]
@[simp] theorem posB_zero : p.posB 0 = (p.start,0) := rfl
@[simp] theorem posA_end : p.posA (p.f+1) = (p.m,p.ra) := by simp [posA]
@[simp] theorem posB_end : p.posB p.f = (p.m,p.rb) := by
  rw [posB,if_neg (by have := p.many; omega)]
  simp [m,low,p.last_gap]

theorem atA (h : p.Sized v) (hi : i ≤ p.f) :
    Along (p.posA i) (p.right i,p.top i)
      ((p.pathA v).X i,p.colBlock i (v.ay i)) (v.ax i) (v.ay i) := by
  have a := p.space
  have b := p.Vbound i
  have c := p.height
  have d := p.sizes
  have e := p.surround (h.A i hi) (l := p.V i+p.half) (by omega) a.1 i i
  rw [posA,if_pos hi]
  rw [show p.baseY i-(p.V i+p.half) = p.bottom i-p.V i by rw [baseY]; omega,
    show p.baseY i+p.h+p.rest = p.top i by rw [baseY,top]; omega] at e
  exact e

theorem atB (h : p.Sized v) (hi : i < p.f) :
    Along (p.left (i+1),p.bottom i) (p.posB (i+1))
      ((p.pathB v).X (i+1),p.colBlock i (v.byCol i)) (v.bx (i+1)) (v.byCol i) := by
  have a := p.space
  have b := p.Vbound (i+1)
  have c := p.height
  have d := p.sizes
  have e := p.surround (h.B i hi) (l := p.half) (r := p.rest+p.V (i+1))
    (by omega) (by omega) (i+1) i
  rw [show p.baseY i-p.half = p.bottom i by rw [baseY,add_sub_cancel_right],
    show p.baseY i+p.h+(p.rest+p.V (i+1)) = p.low (i+1) by
      rw [baseY,low,bottom_next,top]; omega] at e
  simp only [pathB,if_pos (Nat.succ_pos _),posB,Nat.succ_ne_zero,if_false]
  exact e

theorem gap_a {v : Margins} (hi : i ≤ p.f) :
    Clear (p.right i,p.top i) (p.posA (i+1)) ((p.pathA v).P i,p.gapA i) := by
  rcases hi.eq_or_lt with rfl|e
  · simp only [posA_end,pathA,gapA,lt_self_iff_false,if_false,ra,m]
    exact Clear.nil _
  · simp only [pathA,gapA,if_pos e,posA,if_pos (show i+1 ≤ p.f from e),bottom_next,
      add_sub_cancel_right]
    exact p.across_link _ _

theorem gap_b {v : Margins} (hi : i < p.f) :
    Clear (p.posB i) (p.left (i+1),p.bottom i) ((p.pathB v).P i,p.gapB i) := by
  rcases Nat.eq_zero_or_pos i with rfl|e
  · simp only [pathB,gapB,posB_zero,start,bottom_zero,lt_self_iff_false,false_and,if_false]
    exact Clear.nil _
  · have h := p.across_link i (p.low i)
    rw [show p.low i+p.g = p.bottom i by rw [low,sub_add_cancel]] at h
    simp only [pathB,gapB,posB,if_neg e.ne',if_pos (And.intro e hi)]
    exact h

theorem alongA (h : p.Sized v) (hi : i ≤ p.f) :
    Along (p.posA i) (p.posA (i+1)) ((p.pathA v).stepA i) (v.ax i) (v.ay i) :=
  (p.atA h hi).append (p.gap_a (v := v) hi)

theorem alongB (h : p.Sized v) (hi : i < p.f) :
    Along (p.posB i) (p.posB (i+1)) ((p.pathB v).stepB i) (v.bx (i+1)) (v.byCol i) := by
  have e := (p.atB h hi).prepend (p.gap_b (v := v) hi)
  simp only [Groups.stepB,pathB,Prod.mk_add_mk,if_pos hi] at e ⊢
  rwa [add_comm (p.colBlock _ _)]

@[simp] theorem initialB (v : Margins) : (p.pathB v).turn 0 = 0 := by
  simp [Groups.turn_eq,pathB]

theorem endB (v : Margins) : (p.pathB v).before (p.f+1) = (p.pathB v).turn p.f := by
  rw [Groups.next]
  simp [pathB,gapB]

end Plan
end BDR.Lower
