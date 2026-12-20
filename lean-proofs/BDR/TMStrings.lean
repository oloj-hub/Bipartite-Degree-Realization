import BDR.TMArithmetic

/-! # Word length, concatenation and indexing -/

namespace BDR.Machine
namespace Ops

private def countOne : Prog := .act fun _ => ⟨.pop,.put (some false),.stay,.stay⟩
def count : Prog := markB >>ₛ .loop (fun v => present v.a) countOne >>ₛ fromB

private theorem count_aux (x : Word) (a b c d) :
    Run (.loop (fun v => present v.a) countOne)
      ⟨block x a,b,c,d⟩ ⟨none::a,(num x.length).reverse.map some ++ b,c,d⟩ (2*x.length+1) := by
  induction x generalizing b with
  | nil => exact .stop rfl
  | cons v x ih =>
    rw [List.length_cons, show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega]
    simp only [num_succ,List.reverse_cons,List.map_append,List.append_assoc,List.map_cons,
      List.map_nil,List.cons_append,List.nil_append]
    exact .more rfl .act (ih (some false :: b))

theorem count_run (x : Word) : Does count x (num x.length) (4*x.length+4) := by
  intro a b c d
  have h := fromB_run (num x.length) (none::a) b c d
  rw [num_length] at h
  rw [show 4*x.length+4 = 1+((2*x.length+1)+(2*x.length+2)) by omega]
  exact .seq .act ((count_aux x a (none::b) c d).seq h)

def readBit : Prog := .test readOne (clear >>ₛ push false) clear

theorem readBit_run (x : Word) :
    Does readBit x (flag (x.headD false)) (2*x.length+3) := by
  intro a b c d
  cases x with
  | nil => exact (Run.no (g := readOne) (p := clear >>ₛ push false) rfl
      (erase [] a b c d)).le (by simp)
  | cons v x =>
    cases v with
    | true =>
      exact Run.yes (i := 2*(true::x).length+2) rfl
        ((erase _ a b c d).seq (prepend [] false a b c d))
    | false =>
      exact (Run.no (g := readOne) (p := clear >>ₛ push false) rfl
        (erase (false::x) a b c d)).le (by omega)

end Ops

variable {E : Env} {x y : E → Word} {n : E → ℕ}

theorem Can.length (h : Can E x) : Val E (fun i => (x i).length) := by
  have b := h.size
  obtain ⟨p,k,hp⟩ := h
  exact Can.of_time ((Poly.pow_base k).add (((Poly.const 4).mul b).add (Poly.const 4)))
    (fun i => (hp i).seq (Ops.count_run _))

theorem Can.head (h : Can E x) : Check E (fun i => (x i).headD false = true) := by
  have b := h.size
  obtain ⟨p,k,hp⟩ := h
  have val : Can E (fun i => flag ((x i).headD false)) :=
    Can.of_time ((Poly.pow_base k).add (((Poly.const 2).mul b).add (Poly.const 3)))
      (fun i => (hp i).seq (Ops.readBit_run _))
  simpa only [Check,bit_bool] using val

theorem Can.drop (h : Can E x) (k : Val E n) :
    Can E (fun i => (x i).drop (n i)) :=
  Can.iter (fun i t => (x i).drop t) k (by simpa using h)
    ⟨_,h.size,by intros; rw [List.length_drop]; exact Nat.sub_le _ _⟩
    (fun _ _ _ _ prev => prev.tail.congr (fun _ => List.tail_drop))

theorem Can.append (h : Can E x) (k : Can E y) : Can E (fun i => x i ++ y i) := by
  have r := Can.iter (fun i t => (x i).drop ((x i).length-t) ++ y i) h.length
    (by simpa using k)
    ⟨_,h.size.add k.size, by
      intros
      rw [List.length_append,List.length_drop]
      exact Nat.add_le_add_right (Nat.sub_le _ _) _⟩ (by
    intro D p t ht lt prev
    have valx := h.pull p
    have now := valx.drop ((valx.length.sub ht).pred)
    let a (i : D) := (x (p i))[(x (p i)).length - t i - 1]'(by have := lt i; omega)
    have bit : Check D (fun i => a i = true) := by
      apply now.head.iff
      intro i
      rw [List.drop_eq_getElem_cons (by have := lt i; omega)]
      rfl
    apply (bit.ite (prev.push true) (prev.push false)).congr
    intro i
    have e := lt i
    rw [show (x (p i)).length - (t i + 1) = (x (p i)).length - t i - 1 by omega,
      List.drop_eq_getElem_cons (by omega : (x (p i)).length - t i - 1 < (x (p i)).length),
      Nat.sub_add_cancel (by omega : 1 ≤ (x (p i)).length - t i)]
    change (if a i = true then _ else _) = a i :: _
    cases a i <;> simp)
  simpa using r

end BDR.Machine
