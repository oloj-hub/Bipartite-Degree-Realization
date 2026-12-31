import BDR.Lower.Generate
import BDR.Lower.Boards

/-! # Generating both squares and the final sequence of degrees -/

namespace BDR.Lower
open BDR.Machine

variable {E D : Env} {T k s Q : E → ℤ}

structure GenBatch (E : Env) (p : E → Batch) : Prop where
  a : Gen E (fun i => (p i).a)
  b : Gen E (fun i => (p i).b)
  f : Gen E (fun i => (p i).f)

structure GenTip (E : Env) (a : E → Tip) : Prop where
  target : ZVal E (fun i => (a i).target)
  fee : ZVal E (fun i => (a i).fee)
  label : ZVal E (fun i => (a i).label)

variable {p : E → Batch} {a b : E → Tip}

theorem GenBatch.all (h : GenBatch E p) : Gen E (fun i => (p i).all) :=
  (h.a.add h.b).add h.f

theorem GenBatch.code (h : GenBatch E p) (v : ZVal E T) (u : ZVal E k) (w : ZVal E s) :
    Gen E (fun i => (p i).code (T i) (k i) (s i)) := by
  have base := (ZVal.const E 1).add v
  exact (((h.a.shiftBy (base.add w)).add (h.b.shiftBy (base.add (w.mul u)))).add
    (h.f.shiftBy base))

theorem GenTip.top (h : GenTip E a) (u : ZVal E Q) (v : ZVal E T) :
    Gen E (fun i => (a i).top (Q i) (T i)) :=
  (Gen.rep (ZVal.const E 1) ((u.sub (v.mul h.label)).sub h.fee)).add
    (Gen.rep v ((((ZVal.const E 1).add v).add h.target).add h.label))

theorem gen_axis (h : GenBatch E p) (u : ZVal E Q) (v : ZVal E T) (l : ZVal E k)
    (w : ZVal E s) (A : GenTip E a) (B : GenTip E b) :
    Gen E (fun i => axis (Q i) (T i) (k i) (s i) (a i) (b i) (p i)) := by
  have t := ZVal.const E 2
  have j := ZVal.const E 1
  have z := ((t.mul u).sub (t.mul (j.add v))).sub h.all.size
  exact (((A.top u v).add (B.top u v)).add (h.code v l w)).add (Gen.rep z j)

structure GenBoards (E : Env) (w : E → Boards) : Prop where
  row : GenBatch E (fun i => (w i).p.row)
  col : GenBatch E (fun i => (w i).p.col)
  ra : ZVal E (fun i => (w i).ra)
  ca : ZVal E (fun i => (w i).ca)
  rb : ZVal E (fun i => (w i).rb)
  cb : ZVal E (fun i => (w i).cb)
  g : ZVal E (fun i => (w i).g)

theorem GenBoards.output {w : E → Boards} (h : GenBoards E w) :
    Gen E (fun i => (w i).output) := by
  have red := h.row.a.size.add h.col.a.size
  have blue := h.row.b.size.add h.col.b.size
  have one := ZVal.const E 1
  have key := red.add one
  have fee := red.add (key.mul blue)
  have t := (((((ZVal.const E 10).add h.ra).add h.ca).add h.rb).add h.cb).add h.g
  have m := (ZVal.const E 100).mul (t.pow 2)
  have q := (m.pow 5).add one
  have a : GenTip E (fun i => (w i).A) := ⟨h.ca,red,m⟩
  have b : GenTip E (fun i => (w i).B) := ⟨h.cb,fee.add one,m.pow 2⟩
  have c : GenTip E (fun i => (w i).C) := ⟨h.ra,ZVal.const E 0,m.pow 3⟩
  have d : GenTip E (fun i => (w i).D) := ⟨h.rb,key,m.pow 4⟩
  have u := gen_axis h.row q t key one a b
  have v := gen_axis h.col q t key (ZVal.const E (-1)) c d
  exact (u.reverse ((ZVal.const E 2).mul q)).add (v.reverse q)

end BDR.Lower
