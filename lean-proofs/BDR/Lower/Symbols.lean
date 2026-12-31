import BDR.Lower.Budget
import BDR.Lower.Transfer

/-!
# Reading the formula

Read literal indices as strings. Even if the header describes arbitrarily
many unused variables, work and output depend only on the input length.
A separator resets the truth value of the current clause.
-/

namespace BDR.Lower
open BDR.Machine

abbrev Symbol := Option (ℕ × Bool)

def symbolWord : Symbol → Word
  | none => []
  | some (j,b) => b :: (j+1).bits

def sym {v : ℕ} (x : Fin v × Bool) : Symbol := some (x.1.val,x.2)

def stream {v : ℕ} (F : Formula v) : List Symbol :=
  F.clauses.toList.flatMap (fun C => C.map sym ++ [none])

private theorem word_lit {v : ℕ} (x : Fin v × Bool) :
    (literalCode x).bits = symbolWord (sym x) := by
  rcases x with ⟨i,_|_⟩
  · exact Nat.bit0_bits _ (Nat.succ_ne_zero _)
  · exact Nat.bit1_bits _

theorem read_stream : Series plain (fun _ => symbolWord) (fun i => stream i.2) := by
  have h : Can plain (fun i => pair i.1.bits (serial symbolWord (stream i.2))) := by
    apply (Can.arg plain).congr
    rintro ⟨v,F⟩
    change expand (degreeInput (tokens F).get) = pair v.bits (serial symbolWord (stream F))
    rw [expand_input]
    simp only [tab,← Function.comp_def (f := Nat.bits),← List.map_ofFn,List.ofFn_get,
      tokens,stream,List.map_cons,vec_cons,serial,List.map_flatMap,List.map_append,List.map_map,
      Nat.zero_bits]
    simp [Function.comp_def,word_lit,symbolWord]
  exact h.right

/-- Read the suffix from right to left. The first bit describes the current
clause. The second records whether all complete clauses have passed. -/
def scan (a : ℕ → Bool) : List Symbol → Bool × Bool
  | [] => (true,true)
  | none :: xs => (false, (scan a xs).1 && (scan a xs).2)
  | some (j,b) :: xs => ((a j == b) || (scan a xs).1,(scan a xs).2)

variable {v : ℕ}

theorem read_clause (a : ℕ → Bool) (C : List (Fin v × Bool)) (xs : List Symbol) :
    scan a (C.map sym ++ none :: xs) =
      (C.any (fun x => a x.1.val == x.2), (scan a xs).1 && (scan a xs).2) := by
  induction C <;> simp_all [scan,sym]

theorem scan_iff (a : ℕ → Bool) (F : Formula v) :
    scan a (stream F) = (true,true) ↔
      ∀ C ∈ F.clauses.toList, ∃ x ∈ C, a x.1.val = x.2 := by
  unfold stream
  induction F.clauses.toList with
  | nil => simp [scan]
  | cons C cs ih =>
    rw [List.flatMap_cons, List.append_assoc,List.singleton_append,read_clause]
    simp only [List.forall_mem_cons,← ih]
    simp [Prod.ext_iff]

theorem stream_iff (F : Formula v) :
    satisfiable F ↔ ∃ a, scan a (stream F) = (true,true) := by
  simp only [sat_iff,scan_iff]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨fun j => if h : j < v then a ⟨j,h⟩ else false,?_⟩
    simpa using h
  · rintro ⟨a,h⟩
    exact ⟨fun j => a j.val,h⟩

end BDR.Lower
