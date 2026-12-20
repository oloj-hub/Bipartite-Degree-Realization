import BDR.TMProgram

/-! # Words, pairs, and stack frames

An intermediate result is a binary word followed by a separator.
The input and all scratch stacks may have arbitrary tails. To form
a pair, prefix each bit of the first word with 1, write 0 as a
delimiter, and leave the second word unchanged. A list is a sequence
of pairs ending with the empty word.
-/

namespace BDR.Machine

abbrev Word := List Bool

def quote (x : Word) : Word := x.flatMap (fun b => [true,b])
def pair (x y : Word) : Word := quote x ++ false :: y
def vec (xs : List Word) : Word := xs.foldr pair []
def num (i : ℕ) : Word := List.replicate i false
def flag (b : Bool) : Word := if b then [false] else []

@[simp] theorem quote_nil : quote [] = [] := rfl
@[simp] theorem quote_cons (b : Bool) (x : Word) : quote (b :: x) = true :: b :: quote x := rfl

@[simp] theorem quote_length (x : Word) : (quote x).length = 2*x.length := by
  induction x <;> simp_all; omega

@[simp] theorem pair_length (x y : Word) :
    (pair x y).length = 2*x.length + 1 + y.length := by
  simp [pair]; omega

@[simp] theorem vec_nil : vec [] = [] := rfl
@[simp] theorem vec_cons (x : Word) (xs : List Word) : vec (x::xs) = pair x (vec xs) := rfl
@[simp] theorem num_length (i : ℕ) : (num i).length = i := List.length_replicate
@[simp] theorem num_zero : num 0 = [] := rfl
@[simp] theorem num_succ (i : ℕ) : num (i+1) = false :: num i := List.replicate_succ

def block (x : Word) (a : Stack) : Stack := x.map some ++ none :: a

@[simp] theorem block_nil (a : Stack) : block [] a = none :: a := rfl
@[simp] theorem block_cons (x : Word) (v : Bool) (a : Stack) :
    block (v :: x) a = some v :: block x a := rfl
@[simp] theorem block_length (x : Word) (a : Stack) :
    (block x a).length = x.length + 1 + a.length := by simp [block]; omega

/-- A word transformation, with a uniform guarantee on the stacks
underneath all four frames. -/
def Does (p : Prog) (x y : Word) (n : ℕ) : Prop :=
  ∀ a b c d, Run p ⟨block x a,b,c,d⟩ ⟨block y a,b,c,d⟩ n

namespace Does

variable {p q : Prog} {x y z : Word} {n m : ℕ}

theorem size (h : Does p x y n) : y.length ≤ x.length + n := by
  have k := (h [] [] [] []).size
  simp only [block_length] at k
  omega

theorem seq (h : Does p x y n) (k : Does q y z m) : Does (p >>ₛ q) x z (n+m) :=
  fun a b c d => (h a b c d).seq (k a b c d)

theorem le (h : Does p x y n) (k : n ≤ m) : Does p x y m :=
  fun a b c d => (h a b c d).le k

end Does

namespace Ops

def top (u : Option Sym) : Sym := u.getD none
def present (u : Option Sym) : Bool := (top u).isSome
def readOne (v : Heads) : Bool := (top v.a).getD false

def nop : Prog := .act fun _ => ⟨.stay,.stay,.stay,.stay⟩
def push (b : Bool) : Prog := .act fun _ => ⟨.put (some b),.stay,.stay,.stay⟩
def drop : Prog := .act fun v => ⟨if present v.a then .pop else .stay,.stay,.stay,.stay⟩
def popA : Prog := .act fun _ => ⟨.pop,.stay,.stay,.stay⟩
def clear : Prog := .loop (fun v => present v.a) popA

theorem same (x : Word) : Does nop x x 1 := fun _ _ _ _ => .act

theorem prepend (x : Word) (b : Bool) : Does (push b) x (b::x) 1 := fun _ _ _ _ => .act

theorem tail (x : Word) : Does drop x x.tail 1 := by
  intro a b c d
  cases x <;> exact .act

theorem erase (x : Word) : Does clear x [] (2*x.length+1) := by
  intro a b c d
  induction x with
  | nil => exact .stop rfl
  | cons v x ih =>
    rw [List.length_cons, show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega]
    exact .more rfl .act ih

theorem read_pair (x y : Word) (a b c d) :
    readOne (heads ⟨block (pair x y) a,b,c,d⟩) = !x.isEmpty := by
  cases x <;> rfl

end Ops
end BDR.Machine
