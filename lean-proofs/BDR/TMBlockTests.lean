import BDR.TMProfiles

/-! # Implementing the two directed block tests -/

namespace BDR.Machine
open Sharp

variable {E : Env} {n m : E → ℕ} {d : ∀ i, Fin (n i) → ℕ}
  {i j : ∀ z, Grade (m z)} {A B : ∀ z, Data (n z) (m z)}

theorem HasData.check (a : HasData E A) (b : HasData E B) (h : Degrees E d)
    (v : Val E m) (u : Val E (fun z => (i z).val)) (w : Val E (fun z => (j z).val)) :
    Check E (fun z => Sharp.Check (d z) (i z) (j z) (A z) (B z)) := by
  simp only [Sharp.check_iff]
  have zero : Val E (fun z => (0 : Grade (n z)).val) := Val.const _ 0
  have last : Val E (fun z => (Fin.last (n z)).val) := h.count
  have two := Val.const E 2
  have first := (u.finEq (y := fun _ => 0) (Val.const E 0)).imp
    ((a.lo.finEq zero).and ((two.mul (a.exc h zero)).eq h.sum))
  have top := (u.finEq (y := fun z => Fin.last (m z)) v).imp
    ((a.hi.finEq last).and ((a.a.eq (Val.const E 0)).and (a.e.eq (Val.const E 0))))
  have next := (u.succ.eq w).imp ((a.hi.succ.eq b.lo).and (a.link b h))
  have left := (w.finEq a.p).imp (a.L.finEq b.lo)
  have right := (w.finEq a.q).imp (a.U.finEq b.hi)
  refine (a.lo.le a.hi).and ((a.p.le a.q).and ((a.L.le a.U).and (first.and
    (top.and (next.and (left.and (right.and ?_)))))))
  apply (a.p.le w).imp
  apply (w.le a.q).imp
  apply h.count.succ.allFin
  intro D r y hy
  apply (h.count.pull r).succ.allFin
  intro F p x hx
  let q := r.thenDo p
  have s := a.pull q
  have t := b.pull q
  have deg := h.pull q
  have f := hy.pull p
  have two' := Val.const F 2
  have lhs := two'.mul (((hx.mul f).add (t.exc deg hx)).add
    (deg.excess (Mask.full deg.count) f))
  have rhs := deg.sum.add (two'.mul (s.exc deg f))
  exact (s.lo.le f).imp ((f.le s.hi).imp ((t.lo.le hx).imp ((hx.le t.hi).imp
    ((s.peak t deg hx f).imp (lhs.le rhs)))))

theorem Degrees.blockTests (h : Degrees E d) (budget : ShortLists E n) (v : Val E m) :
    LocalTests E (fun z => Sharp.blockTests (d z) (m z))
      (fun z => @blockWord (n z) (m z) (d z)) := by
  refine ⟨v,h.blocks budget v,fun _ => block_injective,?_,?_⟩
  · intro D r i A j _ ha hj
    have a : HasData D (fun z => (A z).val) := ha
    exact ((a.p.le hj).and (hj.le a.q)).iff (fun _ => decide_eq_true_iff.symm)
  · intro D r i A j B hi ha hj hb
    have a : HasData D (fun z => (A z).val) := ha
    have b : HasData D (fun z => (B z).val) := hb
    exact (a.check b (h.pull r) (v.pull r) hi hj).iff (fun _ => decide_eq_true_iff.symm)

end BDR.Machine
