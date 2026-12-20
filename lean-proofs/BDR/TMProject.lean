import BDR.TMPair

/-! # Projection and conditional execution on words -/

namespace BDR.Machine.Ops

def skipHead : Prog := .loop readOne (popA >>ₛ popA)
def second : Prog := skipHead >>ₛ popA
def unquoteHead : Prog := .loop readOne (popA >>ₛ aToB)
def first : Prog := markB >>ₛ unquoteHead >>ₛ popA >>ₛ clear >>ₛ fromB

theorem skip_run (x y : Word) :
    Does skipHead (pair x y) (false::y) (3*x.length+1) := by
  intro a b c d
  induction x with
  | nil => exact .stop rfl
  | cons v x ih =>
    rw [List.length_cons, show 3*(x.length+1)+1 = (1+1)+1+(3*x.length+1) by omega]
    exact .more rfl (.seq .act .act) ih

theorem second_run (x y : Word) : Does second (pair x y) y (3*x.length+2) :=
  fun a b c d => Run.seq (j := 1) (skip_run x y a b c d) .act

private theorem unquote_run (x y : Word) (a b c d) :
    Run unquoteHead ⟨block (pair x y) a,b,c,d⟩
      ⟨block (false::y) a,x.reverse.map some ++ b,c,d⟩ (3*x.length+1) := by
  induction x generalizing b with
  | nil => exact .stop rfl
  | cons v x ih =>
    rw [List.length_cons, show 3*(x.length+1)+1 = (1+1)+1+(3*x.length+1) by omega]
    simp only [List.reverse_cons,List.map_append,List.append_assoc,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append]
    exact .more rfl (.seq .act .act) (ih (some v :: b))

theorem first_run (x y : Word) : Does first (pair x y) x (5*x.length+2*y.length+6) := by
  intro a b c d
  have h := unquote_run x y a (none::b) c d
  have pop : Run popA ⟨block (false::y) a,block x.reverse b,c,d⟩
      ⟨block y a,block x.reverse b,c,d⟩ 1 := .act
  rw [show 5*x.length+2*y.length+6 = 1+((3*x.length+1)+(1+((2*y.length+1)+(2*x.length+2))))
    by omega]
  exact .seq .act (h.seq (pop.seq ((erase y a (block x.reverse b) c d).seq
    (fromB_run x (none::a) b c d))))

/-- A one-bit result is represented by a word of length zero or one. -/
def branch (p q r : Prog) : Prog :=
  both p nop >>ₛ .test readOne (second >>ₛ q) (second >>ₛ r)

theorem branch_run {p q r : Prog} {x y : Word} {b : Bool} {i j : ℕ}
    (h : Does p x (flag b) i) (k : Does (cond b q r) x y j) :
    Does (branch p q r) x y (6*x.length+i+j+25) := by
  intro a u v w
  have go := both_run h (same x) a u v w
  cases b
  · exact (go.seq (Run.no (p := second >>ₛ q) (g := readOne) rfl
      ((second_run (flag false) x a u v w).seq (k a u v w)))).le (by simp [flag]; omega)
  · exact (go.seq (Run.yes (q := second >>ₛ r) (g := readOne) rfl
      ((second_run (flag true) x a u v w).seq (k a u v w)))).le (by simp [flag]; omega)

def isNil : Prog := .test (fun v => present v.a) clear (push false)

theorem isNil_run (x : Word) :
    Does isNil x (flag x.isEmpty) (2*x.length+2) := by
  intro a b c d
  cases x with
  | nil => exact .no rfl .act
  | cons v x => exact Run.yes (i := 2*(v::x).length+1) rfl (erase (v::x) a b c d)

end BDR.Machine.Ops
