import BDR.Lower.WingCuts

/-!
# Propagating the estimate to the new end

Apply the shortage argument to each of the two boards. Their
changes in row count are opposite, so the two lower bounds give
the desired absolute bound in either direction.
-/
namespace BDR.Lower.Plan
variable {p : Plan} {c : Wing} {a b z : Layout} {o : ℤ}

theorem Model.read (m : p.Model c z o) (e : p.Ranked c) (i : p.Included a)
    (w : Window p.g o (a.turn c.lo) (a.before (c.hi+1)) (c.body a))
    (u : Close (c.start a) (c.start z) (10*p.W))
    (v : |dx (c.stop a) (c.stop z)| ≤ 2*p.W)
    (l : slackAt p.g o (c.start a) ≤ p.R^2) (r : slackAt p.g o (c.stop a) ≤ p.R^2)
    (k : yAt (c.start a) ≤ p.R ∧ yAt (c.stop a) ≤ p.R) :
    p.Reading c a o := by
  refine ⟨e,i,w,l,r,k.1,k.2,?_,?_,?_⟩
  · have h := m.y₀
    unfold Band at h
    have := abs_le.mp u.row
    rw [y_shift (c.start a) (c.start z)]
    omega
  · obtain ⟨j,hj,t⟩ := m.x₀
    have := abs_le.mp u.col
    apply p.x_near _ hj
    rw [x_shift _ _ (c.start z)]
    omega
  · have := m.x₁
    rw [abs_le] at v
    rw [x_shift _ _ (c.stop z)]
    omega

theorem Validated.new_end (h : p.Validated a b p.g) (e : p.Ranked c)
    (u : Close (c.start a) (c.start p.A₀) (10*p.W))
    (v : |dx (c.stop a) (c.stop p.A₀)| ≤ 2*p.W) :
    Close (c.stop a) (c.stop p.A₀) (10*p.W) := by
  have l := h.cap_start e u
  have r := h.cap_stop e v
  have q := e.bound
  have g : c.lo < c.hi+1 := Nat.lt_succ_of_lt e.lt
  have d := opposite (h.sum_stop e)
  have x := e.modelA.read e h.includedA (h.windowA g q) u v l.1 r.1 (h.heightsA e)
  have y := e.modelB.read e h.includedB (h.windowB g q) (u.other (h.sum_start e))
    (by rwa [d.1,abs_neg]) l.2 r.2 (h.heightsB e)
  have f := h.old_parts x y
  have a₁ := x.no_shortage f.1 (z := p.A₀) e.modelA.y₁
  have b₁ := y.no_shortage f.2 (z := p.B₀) e.modelB.y₁
  rw [d.2] at b₁
  refine ⟨?_,v.trans (by have := p.wp; omega)⟩
  rw [abs_le]
  rcases c.sign with t|t <;> rw [t] at a₁ b₁ <;> omega

end BDR.Lower.Plan
