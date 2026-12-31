import BDR.Lower.Compare

/-! # Computing the signed changes, including the comparison coefficients -/
namespace BDR.Lower
open BDR.Machine

variable {E : Env} {w : E → Walk} {i k t : E → ℕ}

theorem val_eps (a : Val E i) : ZVal E (fun x => eps (i x)) :=
  ZVal.ite (a.rem (Val.const _ 2) (fun _ => by decide)).zero
    (ZVal.const _ 1) (ZVal.const _ (-1))

theorem val_past (v : Val E i) (f : E → ℕ → ℤ)
    (body : ∀ {D : Env} (r : Into D E) (j : D → ℕ), Val D j → (∀ x, j x < i (r x)) →
      ZVal D (fun x => f (r x) (j x))) : ZVal E (fun x => past (f x) (i x)) := by
  have two := Val.const E 2
  apply ZVal.prefixSum (v.quot two (fun _ => by decide))
    (fun x j => f x (2*j + i x%2))
  intro D r j h b
  exact body r _ (((Val.const _ 2).mul h).add ((v.rem two (fun _ => by decide)).pull r))
    (fun x => by specialize b x; omega)

namespace GenWalk

theorem last (a : GenWalk E w) : Val E (fun x => (w x).last) :=
  ((Val.const _ 2).mul a.f).succ

theorem base (a : GenWalk E w) : ZVal E (fun x => (w x).B) :=
  (ZVal.const _ 100).mul (((ZVal.nat a.last).add (ZVal.nat a.p)).add (ZVal.const _ 10))

theorem g (a : GenWalk E w) : ZVal E (fun x => (w x).g) := a.base.pow 10
theorem N (a : GenWalk E w) : ZVal E (fun x => (w x).N) := a.base.pow 20

theorem req (a : GenWalk E w) (u : Val E i) (v : Val E t) :
    Check E (fun x => needed (w x) (i x) (t x)) :=
  (v.succ.eq a.p).or (a.meet ⟨id,fun _ => rfl,Can.arg _⟩ u v)

theorem hit (u : Val E i) (v : Val E t) {j : E → ℕ} (p : Val E j) (q : Val E k) :
    ZVal E (fun x => pulse (i x) (t x) (j x) (k x)) :=
  ZVal.ite ((u.eq p).and (v.eq q)) (ZVal.const _ 1) (ZVal.const _ 0)

theorem level (a : GenWalk E w) (u : Val E i) (v : Val E t) {j : E → ℕ}
    (p : Val E j) (q : Val E k) :
    ZVal E (fun x => BDR.Lower.level (w x) (pulse (i x) (t x)) (j x) (k x)) := by
  apply ZVal.add (val_past p (fun x => mass (w x) (pulse (i x) (t x))) ?_)
    (ZVal.prefixSum q (fun x => pulse (i x) (t x) (j x))
      (fun r _ h _ => hit (u.pull r) (v.pull r) (p.pull r) h))
  intro D r l h _
  exact ZVal.prefixSum (a.p.pull r) (fun x => pulse (i (r x)) (t (r x)) (l x))
    (fun s _ b _ => hit (u.pull (r.thenDo s)) (v.pull (r.thenDo s)) (h.pull s) b)

theorem freq (a : GenWalk E w) (u : Val E i) (v : Val E t) :
    ZVal E (fun x => BDR.Lower.freq (w x) (i x) (t x)) := by
  refine (val_eps u).mul (ZVal.prefixSum a.last
    (fun x j => pref (w x).p (testValue (w x) (pulse (i x) (t x)) j)) ?_)
  intro D r j p _
  refine ZVal.prefixSum (a.p.pull r)
    (fun x => testValue (w (r x)) (pulse (i (r x)) (t (r x))) (j x)) ?_
  intro F s k q _
  have b := a.pull (r.thenDo s)
  have U := u.pull (r.thenDo s)
  have V := v.pull (r.thenDo s)
  exact ZVal.ite (b.req (p.pull s) q)
    ((b.level U V (p.pull s) q.succ).sub (b.level U V (p.pull s).succ q.succ)) (ZVal.const _ 0)

theorem pay (a : GenWalk E w) (u : Val E i) (v : Val E t) :
    ZVal E (fun x => BDR.Lower.pay (w x) (w x).len (i x) (t x)) :=
  (a.g.mul (((ZVal.const _ 4).mul a.N).add (a.freq u v))).mul
    (a.len ⟨id,fun _ => rfl,Can.arg _⟩ u v)

theorem reserve (a : GenWalk E w) (u : Val E i) :
    ZVal E (fun x => BDR.Lower.reserve (w x) (i x)) :=
  ZVal.ite ((u.lt (Val.const _ 2)).or (a.last.le u)) (ZVal.const _ 0) (a.g.mul a.N)

theorem pad (a : GenWalk E w) (u : Val E i) (v : Val E t) :
    ZVal E (fun x => BDR.Lower.pad (w x) (i x) (t x)) :=
  ZVal.ite v.zero (a.reserve u) (ZVal.ite (v.eq a.p) (a.reserve u.succ.succ)
    (ZVal.ite (a.req u v.pred) (a.g.mul a.N) (a.g.mul (a.N.pow 2))))

theorem adjust (a : GenWalk E w) (u : Val E i) (v : Val E t) :
    ZVal E (fun x => BDR.Lower.adjust (w x) (i x) (t x)) :=
  (a.pad u v.succ).sub (a.pad u v)

end GenWalk
end BDR.Lower
