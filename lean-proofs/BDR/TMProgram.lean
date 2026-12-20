import Mathlib.Computability.TuringMachine.Computable

/-!
# A structured language for four working stacks

Each instruction examines only the top of each stack. It can change
each stack by one symbol. A loop test costs one step even on exit.
The compiler uses a fifth, initially empty, stack for the answer bit.
-/

namespace BDR.Machine

abbrev Sym := Option Bool
abbrev Stack := List Sym

structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α
  deriving Inhabited

abbrev Store := Four Stack
abbrev Heads := Four (Option Sym)

def heads (s : Store) : Heads :=
  ⟨s.a.head?, s.b.head?, s.c.head?, s.d.head?⟩

instance : Finite Heads :=
  Finite.of_injective (fun v : Heads => (v.a,v.b,v.c,v.d)) (by
    rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩ h
    simpa using h)

inductive Move where
  | stay
  | pop
  | put (x : Sym)

def Move.apply : Move → Stack → Stack
  | .stay, s => s
  | .pop, s => s.tail
  | .put x, s => x :: s

abbrev Action := Heads → Four Move

def change (f : Action) (s : Store) : Store :=
  let v := f (heads s)
  ⟨v.a.apply s.a, v.b.apply s.b, v.c.apply s.c, v.d.apply s.d⟩

inductive Prog where
  | act (f : Action)
  | seq (p q : Prog)
  | test (g : Heads → Bool) (p q : Prog)
  | loop (g : Heads → Bool) (p : Prog)

scoped infixr:61 " >>ₛ " => Prog.seq

/-- An execution in at most the indicated number of instructions. -/
inductive Run : Prog → Store → Store → ℕ → Prop where
  | act {f s} : Run (.act f) s (change f s) 1
  | seq {p q s t u i j} : Run p s t i → Run q t u j → Run (p >>ₛ q) s u (i+j)
  | yes {g p q s t i} : g (heads s) = true → Run p s t i → Run (.test g p q) s t (i+1)
  | no {g p q s t i} : g (heads s) = false → Run q s t i → Run (.test g p q) s t (i+1)
  | stop {g p s} : g (heads s) = false → Run (.loop g p) s s 1
  | more {g p s t u i j} : g (heads s) = true → Run p s t i → Run (.loop g p) t u j →
      Run (.loop g p) s u (i+1+j)
  | le {p s t i j} : Run p s t i → i ≤ j → Run p s t j

theorem Run.size {p s t i} (h : Run p s t i) : t.a.length ≤ s.a.length + i := by
  induction h with
  | @act f s => simp only [change]; cases (f (heads s)).a <;> simp [Move.apply]; omega
  | _ => omega

def start (x : Stack) : Store := ⟨x,[],[],[]⟩
def answer (b : Bool) : Store := start [some b]

end BDR.Machine
