import BDR.TMLocal

/-! # Checking a table transition on the machine -/

namespace BDR.Machine.LocalTests

variable {E : Env} {m k : E → ℕ} {A : E → Type} {e : ∀ i, A i → Word}
  {P : ∀ i, Tests (m i) (A i)} [∀ i, Inhabited (A i)]
  {s t : ∀ i, Entry (m i) (A i) (k i)}

theorem update (h : LocalTests E P e) (u : HasEntry E e s) (v : HasEntry E e t)
    {z : ∀ i, Grade (m i)} {a : ∀ i, A i}
    (hz : Val E (fun i => (z i).val)) (ha : Can E (fun i => e i (a i))) :
    Check E (fun i => (P i).Update (s i) (t i) (z i) (a i)) := by
  have n := h.count.succ
  have X := u.W.insert n hz
  simp only [Tests.Update]
  refine (u.U.mem hz).not.and ((v.U.eq (u.U.insert n hz)).and
    ((v.W.subset X n).and (Check.and ?_ (Check.and ?_ (Check.and ?_ ?_)))))
  · apply n.allFin
    intro D r x hx
    have g := (u.pull r).write (hz.pull r) (ha.pull r) hx
    apply ((v.W.pull r).mem hx).imp
    exact (((v.pull r).read hx).eq g).iff (fun i => (h.inj (r i)).eq_iff)
  · apply n.allFin
    intro D r x hx
    have g := (u.pull r).write (hz.pull r) (ha.pull r) hx
    apply ((X.pull r).mem hx).imp
    apply (n.pull r).allFin
    intro F p y hy
    let q := r.thenDo p
    have f := (u.pull q).write (hz.pull q) (ha.pull q) hy
    apply ((X.pull q).mem hy).imp
    exact (h.needs q (hx.pull p) (g.pull p) hy).imp
      (h.check q _ _ _ _ (hx.pull p) (g.pull p) hy f)
  · apply n.allFin
    intro D r y hy
    have g := u.write hz ha hz
    exact ((u.U.pull r).mem hy).imp
      ((h.needs r (hz.pull r) (g.pull r) hy).imp ((u.W.pull r).mem hy))
  · apply n.allFin
    intro D r x hx
    have g := (u.pull r).write (hz.pull r) (ha.pull r) hx
    apply ((X.pull r).mem hx).imp
    apply ((v.W.pull r).mem hx).not.imp
    apply (n.pull r).allFin
    intro F p y hy
    exact (h.needs (r.thenDo p) (hx.pull p) (g.pull p) hy).imp
      ((v.U.pull (r.thenDo p)).mem hy)

theorem step (h : LocalTests E P e) (u : HasEntry E e s) (v : HasEntry E e t) :
    Check E (fun i => (P i).Step (s i) (t i)) := by
  unfold Tests.Step
  apply h.count.succ.anyFin
  intro D r z hz
  apply (h.pool.pull r).any
  intro F p a ha
  let q := r.thenDo p
  exact (h.pull q).update (u.pull q) (v.pull q) (hz.pull p) ha

end BDR.Machine.LocalTests
