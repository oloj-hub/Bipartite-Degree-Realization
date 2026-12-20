import BDR.TMInstruction
import Mathlib.Data.Fintype.Sum

/-! # Correctness and time bound of the compiler -/

namespace BDR.Machine
open Turing StateTransition Compiler

def Prog.Label : Prog → Type
  | .act _ => Unit
  | .seq p q => p.Label ⊕ q.Label
  | .test _ p q => Option (p.Label ⊕ q.Label)
  | .loop _ p => Option p.Label

instance (p : Prog) : Finite p.Label := by
  induction p with
  | act => exact inferInstanceAs (Finite Unit)
  | seq p q h k =>
    letI := Fintype.ofFinite p.Label
    letI := Fintype.ofFinite q.Label
    exact inferInstanceAs (Finite (p.Label ⊕ q.Label))
  | test _ p q h k =>
    letI := Fintype.ofFinite p.Label
    letI := Fintype.ofFinite q.Label
    exact inferInstanceAs (Finite (Option (p.Label ⊕ q.Label)))
  | loop _ p h => exact inferInstanceAs (Finite (Option p.Label))

def Prog.entry : (p : Prog) → p.Label
  | .act _ => ()
  | .seq p _ => Sum.inl p.entry
  | .test _ _ _ => none
  | .loop _ _ => none

variable {L : Type}

def Prog.code : (p : Prog) → (p.Label → L) → L → p.Label → Instr L
  | .act f, _, z, _ => perform f z
  | .seq p q, e, _, .inl l => p.code (fun x => e (.inl x)) (e (.inr q.entry)) l
  | .seq _ q, e, z, .inr l => q.code (fun x => e (.inr x)) z l
  | .test g p q, e, _, none =>
    check g (e (some (.inl p.entry))) (e (some (.inr q.entry)))
  | .test _ p _, e, z, some (.inl l) => p.code (fun x => e (some (.inl x))) z l
  | .test _ _ q, e, z, some (.inr l) => q.code (fun x => e (some (.inr x))) z l
  | .loop g p, e, z, none => check g (e (some p.entry)) z
  | .loop _ p, e, _, some l => p.code (fun x => e (some x)) (e none) l

namespace Compiler

variable (m : L → Instr L)

def atLabel (l : L) (s : Store) : Cfg L := ⟨some l,default,tapes s⟩

def Reaches (x y : Cfg L) (n : ℕ) : Prop :=
  Nonempty (EvalsToInTime (TM2.step m) x (some y) n)

variable {m} {x y z : Cfg L} {u v : ℕ}

theorem Reaches.trans (h : Reaches m x y u) (h' : Reaches m y z v) :
    Reaches m x z (u+v) := by
  obtain ⟨a⟩ := h
  obtain ⟨b⟩ := h'
  rw [Nat.add_comm]
  exact ⟨EvalsToInTime.trans _ _ _ _ _ _ a b⟩

theorem Reaches.le (h : Reaches m x y u) (hu : u ≤ v) : Reaches m x y v := by
  obtain ⟨a⟩ := h
  exact ⟨⟨a.toEvalsTo,a.steps_le_m.trans hu⟩⟩

theorem single {l : L} {s : Store} {r : Instr L}
    (h : m l = r) (h' : TM2.stepAux r default (tapes s) = y) :
    Reaches m (atLabel l s) y 1 := by
  refine ⟨⟨⟨1,?_⟩,le_rfl⟩⟩
  change some (TM2.stepAux (m l) default (tapes s)) = some y
  rw [h,h']

theorem simulate {p s t n} (h : Run p s t n)
    (e : p.Label → L) (exit : L) (code : ∀ l, m (e l) = p.code e exit l) :
    Reaches m (atLabel (e p.entry) s) (atLabel exit t) n := by
  induction h generalizing exit with
  | act => exact single (code ()) (perform_eq _ _ _)
  | @seq p q s t u i j _ _ ih jh =>
    exact (ih (fun l => e (.inl l)) (e (.inr q.entry)) (fun l => code (.inl l))).trans
      (jh (fun l => e (.inr l)) exit (fun l => code (.inr l)))
  | @yes g p q s t i h _ ih =>
    have hs := check_eq g (e (some (.inl p.entry))) (e (some (.inr q.entry))) s
    rw [h,cond_true] at hs
    rw [Nat.add_comm]
    exact (single (code none) hs).trans
      (ih (fun l => e (some (.inl l))) exit (fun l => code (some (.inl l))))
  | @no g p q s t i h _ ih =>
    have hs := check_eq g (e (some (.inl p.entry))) (e (some (.inr q.entry))) s
    rw [h,cond_false] at hs
    rw [Nat.add_comm]
    exact (single (code none) hs).trans
      (ih (fun l => e (some (.inr l))) exit (fun l => code (some (.inr l))))
  | @stop g p s h =>
    have hs := check_eq g (e (some p.entry)) exit s
    rw [h,cond_false] at hs
    exact single (code none) hs
  | @more g p s t u i j h _ _ ih jh =>
    have hs := check_eq g (e (some p.entry)) exit s
    rw [h,cond_true] at hs
    rw [Nat.add_comm i]
    exact ((single (code none) hs).trans
      (ih (fun l => e (some l)) (e none) (fun l => code (some l)))).trans (jh e exit code)
  | le _ lt ih => exact (ih e exit code).le lt

/-- Transfer the one remaining bit to the output stack. -/
def finish : Instr L :=
  .pop (some .a) (fun v x => {v with a := x})
    (.push none (fun v => (v.a.getD none).getD false) (.load (fun _ => default) .halt))

def assemble (p : Prog) : Option p.Label → Instr (Option p.Label)
  | some l => p.code some none l
  | none => finish

end Compiler

noncomputable def Prog.machine (p : Prog) : Turing.TM2ComputableAux Sym Bool := by
  letI := Fintype.ofFinite Heads
  letI := Fintype.ofFinite p.Label
  letI : Fintype (alphabet (some .a)) := inferInstanceAs (Fintype Sym)
  exact ⟨{ K := K, k₀ := some .a, k₁ := none, Γ := alphabet,
           Λ := Option p.Label, main := some p.entry, σ := Heads,
           initialState := default, m := assemble p },
         Equiv.refl _, Equiv.refl _⟩

theorem Prog.finite (p : Prog) : ∀ k, Finite (p.machine.tm.Γ k) := by
  change ∀ k : K, Finite (alphabet k)
  intro k
  cases k
  · exact inferInstanceAs (Finite Bool)
  · exact inferInstanceAs (Finite Sym)

namespace Compiler

theorem initial (p : Prog) (x : Stack) :
    initList p.machine.tm (x.map p.machine.inputAlphabet.symm) =
      atLabel (some p.entry) (start x) := by
  have h : (x.map p.machine.inputAlphabet.symm : Stack) = x := List.map_id x
  exact (congrArg (fun x : Stack => initList p.machine.tm x) h).trans (by
    unfold initList atLabel
    congr 1
    funext k
    change K at k
    cases k with
    | none => rfl
    | some r => cases r <;> rfl)

theorem final (p : Prog) (b : Bool) :
    Reaches (assemble p) (atLabel none (answer b))
      (haltList p.machine.tm [p.machine.outputAlphabet.symm b]) 1 := by
  apply single (show assemble p none = finish by rfl)
  simp only [finish, TM2.stepAux]
  unfold haltList
  congr 1
  funext k
  cases k with
  | none => rfl
  | some r => cases r <;> rfl

end Compiler

theorem Run.output {p : Prog} {x : Stack} {b : Bool} {n : ℕ}
    (h : Run p (start x) (answer b) n) {t : ℕ} (bound : n+1 ≤ t) :
    Nonempty (TM2OutputsInTime p.machine.tm (x.map p.machine.inputAlphabet.symm)
      (some [p.machine.outputAlphabet.symm b]) t) := by
  unfold TM2OutputsInTime
  rw [initial]
  exact ((simulate (m := assemble p) h some none (fun _ => rfl)).trans (final p b)).le bound

end BDR.Machine
