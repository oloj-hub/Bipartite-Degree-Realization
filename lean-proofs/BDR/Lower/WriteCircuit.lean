import BDR.Lower.Route

/-! # A polynomial-time generator for the circuit -/
namespace BDR.Lower
open BDR.Machine Stroke
def strokeWord (p : Stroke) :=
  pair (Machine.num p.lo) (pair (Machine.num p.hi) (pair (flag p.change) (pair (Machine.num p.left) (Machine.num p.right))))

abbrev Script (E : Env) := Series E (fun _ => strokeWord)

namespace Script
variable {E : Env} {a b k n : E → ℕ} {l : E → List Stroke}

theorem item {p : E → Stroke} (c : Can E (fun i => strokeWord (p i))) :
    Script E (fun i => [p i]) := (Series.nil E _).cons (x := p) c

theorem select (v : Val E a) (d : Bool) : Script E (fun i => [Stroke.choose (a i) d]) :=
  item (v.can.join (v.succ.can.join (Can.fixed E (pair (flag d) (pair [] [])))))

theorem dup (v : Val E a) (w : Val E b) : Script E (fun i => [copy (a i) (b i)]) :=
  item (v.succ.can.join (w.succ.can.join ((Can.fixed _ _).join (v.can.join w.can))))

theorem compare (v : Val E a) (w : Val E b) : Script E (fun i => check (a i) (b i)) := by
  have q : Script E (fun i => [⟨b i-1,b i,true,b i-1,b i⟩]) :=
    item (w.pred.can.join (w.can.join ((Can.fixed _ _).join (w.pred.can.join w.can))))
  exact (dup v w.pred).append q

theorem micro (v : Val E a) (q : Switch.Op) :
    Script E (fun i => Switch.code (a i) q) := by
  have y := v.add (Val.const E 2)
  have z := v.add (Val.const E 5)
  cases q
  · exact select v _
  · exact select y _
  · exact select z _
  · exact compare v y
  · exact compare y z

theorem microList (v : Val E a) (l : List Switch.Op) :
    Script E (fun i => l.flatMap (Switch.code (a i))) := by
  induction l with
  | nil => exact Series.nil E _
  | cons q l ih => exact (micro v q).append ih

theorem swap (v : Val E k) : Script E (fun i => exchange (k i)) := by
  have a := (Val.const E 3).mul v
  have y := a.add (Val.const E 2)
  have z := a.add (Val.const E 5)
  exact ((select a false).append (microList a Switch.program)).append
    ((dup y z).append (dup a y))

theorem inspect_eq (k n : ℕ) :
    inspect k (n+1) =
      (List.finRange n).flatMap (fun j => exchange (k+j.val)) ++
        check (3*(k+n)+2) (3*(k+n)+5) ++
      (List.finRange n).reverse.flatMap (fun j => exchange (k+j.val)) := by
  induction n generalizing k with
  | zero => simp [inspect]
  | succ n ih =>
    rw [inspect,ih,List.finRange_succ]
    simp only [List.flatMap_cons,Fin.val_zero,Nat.add_zero,List.reverse_cons,
      ← List.map_reverse,List.flatMap_append,List.flatMap_nil,List.append_nil,List.flatMap_map,
      Fin.val_succ,List.append_assoc]
    simp only [Nat.succ_add,Nat.add_succ]

theorem path (v : Val E k) (w : Val E n) :
    Script E (fun i => inspect (k i) (n i+1)) := by
  have f := (Series.finRange w).flatMap (fun _ => strokeWord)
    (fun i j => exchange (k i+j.val)) (fun r _ _ j => swap ((v.pull r).add j.nat))
  have m := (Val.const E 3).mul (v.add w)
  have c := compare (m.add (Val.const E 2)) (m.add (Val.const E 5))
  have g := (Series.finRange w).flatMap (fun _ => strokeWord)
    (fun i j => exchange (k i+j.rev.val)) (fun r _ _ j =>
      swap ((v.pull r).add ((w.pull r).sub j.nat.succ)))
  exact ((f.append c).append g).congr (fun i => by
    rw [inspect_eq,List.finRange_reverse,List.flatMap_map])

theorem test (v : Val E k) (w : Val E n) :
    Script E (fun i => inspect (k i) (n i)) := by
  apply (w.zero.ite (Can.fixed E (serial strokeWord (inspect 0 0))) (path v w.pred).can).congr
  intro i
  dsimp only
  split
  · rename_i h
    rw [h]
    rfl
  · rw [show n i-1+1 = n i by omega]

theorem pairTest {x : E → ℕ × ℕ} (a : Can E (fun i => edgeWord Machine.num (x i))) :
    Script E (fun i => compareEdge (x i)) := by
  have u := a.left.nat
  have v := a.right.nat
  apply ((u.le v).ite (test u (v.sub u)).can (test v (u.sub v)).can).congr
  intro i
  dsimp only [compareEdge]
  split <;> rfl

end Script

def instructions (i : Source) := circuit (constraintList i)

theorem build_circuit : Script plain instructions :=
  constraints.2.flatMap (fun _ => strokeWord) (fun _ => compareEdge) (fun _ _ _ h => Script.pairTest h)

end BDR.Lower
