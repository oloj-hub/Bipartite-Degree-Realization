import BDR.TMWord

/-! # Pairing and projection programs -/

namespace BDR.Machine.Ops

def markB : Prog := .act fun _ => ⟨.stay,.put none,.stay,.stay⟩
def markBC : Prog := .act fun _ => ⟨.stay,.put none,.put none,.stay⟩
def popB : Prog := .act fun _ => ⟨.stay,.pop,.stay,.stay⟩
def popC : Prog := .act fun _ => ⟨.stay,.stay,.pop,.stay⟩
def bToA : Prog := .act fun v => ⟨.put (top v.b),.pop,.stay,.stay⟩
def cToA : Prog := .act fun v => ⟨.put (top v.c),.stay,.pop,.stay⟩
def aToB : Prog := .act fun v => ⟨.pop,.put (top v.a),.stay,.stay⟩
def aToBC : Prog := .act fun v => ⟨.pop,.put (top v.a),.put (top v.a),.stay⟩

def fromB : Prog := .loop (fun v => present v.b) bToA >>ₛ popB
def fromC : Prog := .loop (fun v => present v.c) cToA >>ₛ popC

private theorem fromB_aux (x : Word) (a b c d) :
    Run (.loop (fun v => present v.b) bToA)
      ⟨a, block x b,c,d⟩ ⟨x.reverse.map some ++ a,none::b,c,d⟩ (2*x.length+1) := by
  induction x generalizing a with
  | nil => exact .stop rfl
  | cons v x ih =>
    rw [List.length_cons, show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega]
    simp only [List.reverse_cons,List.map_append,List.append_assoc,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append]
    exact .more rfl .act (ih (some v :: a))

theorem fromB_run (x : Word) (a b c d) :
    Run fromB ⟨a,block x.reverse b,c,d⟩ ⟨x.map some ++ a,b,c,d⟩ (2*x.length+2) := by
  have h := fromB_aux x.reverse a b c d
  rw [List.reverse_reverse,List.length_reverse] at h
  exact Run.seq (j := 1) h .act

private theorem fromC_aux (x : Word) (a b c d) :
    Run (.loop (fun v => present v.c) cToA)
      ⟨a,b,block x c,d⟩ ⟨x.reverse.map some ++ a,b,none::c,d⟩ (2*x.length+1) := by
  induction x generalizing a with
  | nil => exact .stop rfl
  | cons v x ih =>
    rw [List.length_cons, show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega]
    simp only [List.reverse_cons,List.map_append,List.append_assoc,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append]
    exact .more rfl .act (ih (some v :: a))

theorem fromC_run (x : Word) (a b c d) :
    Run fromC ⟨a,b,block x.reverse c,d⟩ ⟨x.map some ++ a,b,c,d⟩ (2*x.length+2) := by
  have h := fromC_aux x.reverse a b c d
  rw [List.reverse_reverse,List.length_reverse] at h
  exact Run.seq (j := 1) h .act

def backUp : Prog := markBC >>ₛ .loop (fun v => present v.a) aToBC >>ₛ fromB

private theorem copy_aux (x : Word) (a b c d) :
    Run (.loop (fun v => present v.a) aToBC)
      ⟨block x a,b,c,d⟩ ⟨none::a,x.reverse.map some ++ b,x.reverse.map some ++ c,d⟩
      (2*x.length+1) := by
  induction x generalizing b c with
  | nil => exact .stop rfl
  | cons v x ih =>
    rw [List.length_cons, show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega]
    simp only [List.reverse_cons,List.map_append,List.append_assoc,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append]
    exact .more rfl .act (ih (some v :: b) (some v :: c))

theorem backUp_run (x : Word) (a b c d) :
    Run backUp ⟨block x a,b,c,d⟩ ⟨block x a,b,block x.reverse c,d⟩ (4*x.length+4) := by
  have h := copy_aux x a (none::b) (none::c) d
  exact (Run.seq (s := ⟨block x a,b,c,d⟩) (i := 1) (p := markBC) .act
    (h.seq (fromB_run x (none::a) b (block x.reverse c) d))).le (by omega)

def putTrue : Prog := .act fun _ => ⟨.stay,.put (some true),.stay,.stay⟩
def stash : Prog := markB >>ₛ .loop (fun v => present v.a) (putTrue >>ₛ aToB)

private theorem stash_aux (x : Word) (a b c d) :
    Run (.loop (fun v => present v.a) (putTrue >>ₛ aToB))
      ⟨block x a,b,c,d⟩ ⟨none::a,(quote x).reverse.map some ++ b,c,d⟩ (3*x.length+1) := by
  induction x generalizing b with
  | nil => exact .stop rfl
  | cons v x ih =>
    rw [List.length_cons, show 3*(x.length+1)+1 = (1+1)+1+(3*x.length+1) by omega]
    simp only [quote_cons,List.reverse_cons,List.map_append,List.append_assoc,List.map_cons,
      List.map_nil,List.cons_append,List.nil_append]
    exact .more rfl (.seq .act .act) (ih (some v :: some true :: b))

theorem stash_run (x : Word) (a b c d) :
    Run stash ⟨block x a,b,c,d⟩ ⟨none::a,block (quote x).reverse b,c,d⟩ (3*x.length+2) := by
  rw [show 3*x.length+2 = 1+(3*x.length+1) by omega]
  exact .seq .act (stash_aux x a (none::b) c d)

def both (p q : Prog) : Prog :=
  backUp >>ₛ p >>ₛ stash >>ₛ fromC >>ₛ q >>ₛ push false >>ₛ fromB

theorem both_run {p q x y z i j} (h : Does p x y i) (k : Does q x z j) :
    Does (both p q) x (pair y z) (6*x.length+7*y.length+i+j+11) := by
  intro a b c d
  let b' := block (quote y).reverse b
  let c' := block x.reverse c
  have last := fromB_run (quote y) (block (false::z) a) b c d
  rw [quote_length] at last
  have fin : (quote y).map some ++ block (false::z) a = block (pair y z) a := by
    simp [pair,block]
  rw [fin] at last
  exact ((backUp_run x a b c d).seq ((h a b c' d).seq ((stash_run y a b c' d).seq
    ((fromC_run x (none::a) b' c d).seq ((k a b' c d).seq
      ((prepend z false a b' c d).seq last)))))).le (by omega)

end BDR.Machine.Ops
