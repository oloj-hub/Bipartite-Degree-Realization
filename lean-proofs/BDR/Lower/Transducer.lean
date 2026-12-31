import BDR.TMWrapper
import BDR.Lower.Statement

/-!
# Returning an entire word from a compiled program

Use stack A for input and output. Before the ordinary program starts,
quote the input into one binary word. When it finishes, remove the
quotes and the end marker. Both conversions take linear time.
-/
namespace BDR.Machine.Emit
open Turing StateTransition Compiler Ops

def send : Prog := .loop (fun v => v.a.isSome)
  (.act fun v => ⟨.pop, .put (top v.a), .stay, .stay⟩)

def receive : Prog := .loop (fun v => v.b.isSome)
  (.act fun v => ⟨.put (top v.b), .pop, .stay, .stay⟩)

theorem send_run (x a : Stack) :
    Run send ⟨x,a,[],[]⟩ ⟨[],x.reverse ++ a,[],[]⟩ (2*x.length+1) := by
  induction x generalizing a with
  | nil => exact .stop rfl
  | cons v x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega]
    exact .more rfl .act (ih (v::a))

theorem receive_run (x a : Stack) :
    Run receive ⟨a,x,[],[]⟩ ⟨x.reverse ++ a,[],[],[]⟩ (2*x.length+1) := by
  induction x generalizing a with
  | nil => exact .stop rfl
  | cons v x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(x.length+1)+1 = 1+1+(2*x.length+1) by omega]
    exact .more rfl .act (ih (v::a))

def read : Prog := send >>ₛ Scan.markA >>ₛ Scan.restore

theorem read_run (x : Stack) :
    Run read (start x) (start (block (expand x) [])) (6*x.length+3) := by
  have h := send_run x []
  rw [List.append_nil] at h
  rw [show 6*x.length+3 = 2*x.length+1+(1+(4*x.length+1)) by omega]
  exact h.seq (.seq .act (Scan.restore_run x))

def strip : Prog := .loop (fun v => present v.a)
  (.test readOne
    (popA >>ₛ .act (fun v => ⟨.pop,.put (top v.a),.stay,.stay⟩))
    (.act fun _ => ⟨.pop,.put none,.stay,.stay⟩))

theorem strip_run (x a : Stack) :
    Run strip ⟨block (expand x) [],a,[],[]⟩ ⟨[none],x.reverse ++ a,[],[]⟩
      (4*x.length+1) := by
  induction x generalizing a with
  | nil => exact .stop rfl
  | cons v x ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 4*(x.length+1)+1 = 3+1+(4*x.length+1) by omega]
    cases v with
    | none =>
      exact .more rfl (Run.le (i := 2) (.no rfl .act) (by decide)) (ih (none::a))
    | some b => exact .more rfl (.yes rfl (.seq .act .act)) (ih (some b::a))

def write : Prog := strip >>ₛ popA >>ₛ receive

theorem write_run (x : Stack) :
    Run write (start (block (expand x) [])) (start x) (6*x.length+3) := by
  have h := strip_run x []
  have g := receive_run x.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at g
  rw [List.append_nil] at h
  rw [show 6*x.length+3 = 4*x.length+1+(1+(2*x.length+1)) by omega]
  exact h.seq (.seq .act g)

def code (p : Prog) : Option p.Label → Instr (Option p.Label)
  | some l => p.code some none l
  | none => .halt

noncomputable def machine (p : Prog) : BDR.Lower.Transducer := by
  letI := Fintype.ofFinite Heads
  letI := Fintype.ofFinite p.Label
  letI : Fintype (alphabet (some .a)) := inferInstanceAs (Fintype Sym)
  exact ⟨{ K := K, k₀ := some .a, k₁ := some .a, Γ := alphabet,
           Λ := Option p.Label, main := some p.entry, σ := Heads,
           initialState := default, m := code p },
         Equiv.refl _, Equiv.refl _⟩

theorem finite (p : Prog) : BDR.Lower.finiteWork (machine p) := p.finite

theorem initial (p : Prog) (x : Stack) :
    initList (machine p).tm (x.map (machine p).inputAlphabet.symm) =
      atLabel (some p.entry) (start x) := Compiler.initial p x

theorem final (p : Prog) (x : Stack) :
    Reaches (code p) (atLabel none (start x))
      (haltList (machine p).tm (x.map (machine p).outputAlphabet.symm)) 1 := by
  apply single (show code p none = .halt by rfl)
  have h : (x.map (machine p).outputAlphabet.symm : Stack) = x := List.map_id x
  refine Eq.trans ?_ (congrArg (fun z : Stack => haltList (machine p).tm z) h.symm)
  simp only [TM2.stepAux]
  unfold haltList
  congr 1
  funext k
  cases k with
  | none => rfl
  | some r => cases r <;> rfl

theorem output {p : Prog} {x y : Stack} {n t : ℕ}
    (h : Run p (start x) (start y) n) (bound : n+1 ≤ t) :
    BDR.Lower.run (machine p) x y t := by
  unfold BDR.Lower.run TM2OutputsInTime
  rw [initial]
  exact ((simulate (m := code p) h some none (fun _ => rfl)).trans (final p y)).le bound

theorem emit {p : Prog} {x y : Stack} {n t : ℕ}
    (h : Does p (expand x) (expand y) n)
    (bound : 6*x.length+3 + (n+(6*y.length+3))+1 ≤ t) :
    BDR.Lower.run (machine (read >>ₛ p >>ₛ write)) x y t :=
  output ((read_run x).seq ((h [] [] [] []).seq (write_run y))) bound

end BDR.Machine.Emit
