import BDR.TMProgram
import Mathlib.Tactic.DeriveFintype

/-! # A finite Mathlib machine for each stack program

Each instruction and each guard has one label. Compound programs
share continuations, so a sequence needs no extra step. The return
instruction sends the result to the separate output stack and halts.
-/

open Turing StateTransition
namespace BDR.Machine.Compiler

inductive Reg where
  | a | b | c | d
  deriving DecidableEq, Fintype

abbrev K := Option Reg
def alphabet : K → Type
  | some _ => Sym
  | none => Bool

def tapes (s : Store) : (k : K) → List (alphabet k)
  | some .a => s.a
  | some .b => s.b
  | some .c => s.c
  | some .d => s.d
  | none => []

abbrev Instr (L : Type) := TM2.Stmt alphabet L Heads
abbrev Cfg (L : Type) := TM2.Cfg alphabet L Heads
variable {L : Type}

/-- Record the four top symbols before writing to any stack. -/
def inspect (q : Instr L) : Instr L :=
  .peek (some .a) (fun v x => {v with a := x})
    (.peek (some .b) (fun v x => {v with b := x})
      (.peek (some .c) (fun v x => {v with c := x})
        (.peek (some .d) (fun v x => {v with d := x}) q)))

theorem inspect_eq (q : Instr L) (v : Heads) (s : Store) :
    TM2.stepAux (inspect q) v (tapes s) = TM2.stepAux q (heads s) (tapes s) := by
  simp [inspect,heads,tapes]
  rfl

def move (r : Reg) (f : Heads → Move) (q : Instr L) : Instr L :=
  .branch (fun v => match f v with | .pop => true | _ => false)
    (.pop (some r) (fun v _ => v) q)
    (.branch (fun v => match f v with | .put _ => true | _ => false)
      (.push (some r) (fun v => match f v with | .put x => x | _ => none) q) q)

theorem move_eq (r : Reg) (f : Heads → Move) (q : Instr L) (v : Heads)
    (S : (k : K) → List (alphabet k)) :
    TM2.stepAux (move r f q) v S =
      TM2.stepAux q v (Function.update S (some r) ((f v).apply (S (some r)))) := by
  cases e : f v <;> simp [move,e,Move.apply] <;> rfl

def jump (l : L) : Instr L :=
  .load (fun _ => default) (.goto (fun _ => l))

def perform (f : Action) (l : L) : Instr L :=
  inspect (move .a (fun v => (f v).a) (move .b (fun v => (f v).b)
    (move .c (fun v => (f v).c) (move .d (fun v => (f v).d) (jump l)))))

theorem perform_eq (f : Action) (l : L) (s : Store) :
    TM2.stepAux (perform f l) default (tapes s) =
      ⟨some l,default,tapes (change f s)⟩ := by
  simp only [perform,inspect_eq,move_eq,jump,TM2.stepAux]
  congr 1
  funext k
  cases k with
  | none => rfl
  | some r => cases r <;> rfl

def check (g : Heads → Bool) (l l' : L) : Instr L :=
  inspect (.branch g (jump l) (jump l'))

theorem check_eq (g : Heads → Bool) (l l' : L) (s : Store) :
    TM2.stepAux (check g l l') default (tapes s) =
      ⟨some (cond (g (heads s)) l l'), default, tapes s⟩ := by
  simp only [check,inspect_eq,TM2.stepAux,jump]
  cases g (heads s) <;> rfl

end BDR.Machine.Compiler
