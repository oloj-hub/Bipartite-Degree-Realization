import BDR.Lower.ReadWalk

/-! # Computing walk lengths and meetings -/
namespace BDR.Lower
open BDR.Machine

structure GenWalk (E : Env) (w : E → Walk) : Prop where
  f : Val E (fun i => (w i).f)
  p : Val E (fun i => (w i).p)
  len : ∀ {D : Env} (r : Into D E) {i t : D → ℕ}, Val D i → Val D t →
    ZVal D (fun j => (w (r j)).len (i j) (t j))
  meet : ∀ {D : Env} (r : Into D E) {i t : D → ℕ}, Val D i → Val D t →
    Check D (fun j => (w (r j)).meet (i j) (t j) = true)

theorem GenWalk.pull {D E : Env} {w : E → Walk} (v : GenWalk E w) (r : Into D E) :
    GenWalk D (fun i => w (r i)) :=
  ⟨v.f.pull r,v.p.pull r,fun s => v.len (r.thenDo s),fun s => v.meet (r.thenDo s)⟩

namespace Ticks

variable {E : Env} {p : E → Stroke} {i j k f q : E → ℕ} {xs : E → List Stroke}

def report (p : Option Stroke) (i j : ℕ) :=
  pair (signed (length (mode p i) j)) (flag (links p i))

theorem report_yes (c : Can E (fun a => strokeWord (p a))) (v : Val E i) (u : Val E j) :
    Can E (fun a => report (some (p a)) (i a) (j a)) := by
  have lo := c.left.nat
  have hi := c.right.left.nat
  have ch := c.right.right.left.bool
  have l := c.right.right.right.left.nat
  have r := c.right.right.right.right.nat
  have m := (lo.le v).and (v.lt hi)
  have join : Check E (fun a => links (some (p a)) (i a) = true) :=
    ((l.le v).and (v.lt r)).iff (by simp [links,Stroke.joins])
  have one := ZVal.const E 1
  have three := ZVal.const E 3
  have z := ZVal.ite m (ZVal.ite ch (ZVal.ite u.zero one three) one) three
  apply (z.can.join join.flagCan).congr
  intro a
  by_cases h : (p a).lo ≤ i a ∧ i a < (p a).hi <;> cases d : (p a).change <;>
    by_cases e : j a = 0 <;> simp [report,mode,Stroke.moves,length,first,rest,h,d,e]

theorem report_gen (h : Script E xs) (v : Val E i) (u : Val E j) (b : Val E k) :
    Can E (fun a => report (instr (xs a) (k a)) (i a) (j a)) := by
  apply (b.zero.not.and (b.pred.lt h.length)).split
  · intro D r hr
    let z (a : D) : Fin (xs (r a)).length := ⟨k (r a)-1,(hr a).2⟩
    apply (report_yes ((h.pull r).get z (b.pred.pull r)) (v.pull r) (u.pull r)).congr
    intro a
    simp [instr,(hr a).1,List.getElem?_eq_getElem (hr a).2,z]
  · intro D r hr
    apply (Can.fixed D (pair (signed 1) (flag false))).congr
    intro a
    have e : instr (xs (r a)) (k (r a)) = none := by
      specialize hr a
      unfold instr
      split
      · rfl
      · apply List.getElem?_eq_none
        omega
    rw [e]
    simp [report,mode,length,first,rest,links]

theorem gen (h : Script E xs) (vf : Val E f) (vq : Val E q) :
    GenWalk E (fun a => build (f a) (q a) (xs a)) := by
  have width := (Val.const E 2).mul vf
  refine ⟨vf,(Val.const E 4).mul vq,?_,?_⟩
  · intro D r i t vi vt
    have four := Val.const D 4
    have z := report_gen (h.pull r) vi.pred (vt.rem four (fun _ => by decide))
      (vt.quot four (fun _ => by decide))
    exact ZVal.ite (((Val.const D 1).le vi).and (vi.le (width.pull r)))
      (ZVal.of_can z.left) (ZVal.const D 0)
  · intro D r i t vi vt
    have four := Val.const D 4
    have rem := vt.rem four (fun _ => by decide)
    have z := report_gen (h.pull r) vi.pred rem (vt.quot four (fun _ => by decide))
    have m := ((Val.const D 1).le vi).and ((vi.lt (width.pull r)).and (rem.eq (Val.const D 3)))
    apply (m.and z.right.bool).iff
    intro a
    dsimp only [build]
    split <;> simp_all only [and_self,true_and,false_and,Bool.false_eq_true]

end Ticks
end BDR.Lower
