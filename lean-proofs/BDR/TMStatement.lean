import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-!
# Decision results on a finite Mathlib machine

The symbols `some false` and `some true` are binary digits in little-endian
order. A separator `none` ends each degree, including zero. The linear
term accounts for reading arbitrary out-of-range degrees.
-/

namespace BDR

/-- Concatenate the degree words in vertex order. Zero has no digits. -/
def degreeInput {n : ℕ} (d : Fin n → ℕ) : List (Option Bool) :=
  (List.ofFn fun i => (d i).bits.map some ++ [none]).flatten

/-- Decision with the square-root bound. Both witnesses are fixed before the input. -/
def Decision1_2TM : Prop :=
  ∃ (M : Turing.TM2ComputableAux (Option Bool) Bool) (B : ℕ),
    0 < B ∧ (∀ k, Finite (M.tm.Γ k)) ∧
    ∀ (n : ℕ) (d : Fin n → ℕ),
      let x := degreeInput d
      let r := Nat.sqrt (Nat.log 2 n)
      ∃ b : Bool,
        (b = true ↔ ∃ G : SimpleGraph (Fin n),
          G.IsBipartite ∧ ∀ v, (G.neighborSet v).ncard = d v) ∧
        Nonempty (Turing.TM2OutputsInTime M.tm
          (x.map M.inputAlphabet.symm)
          (some [M.outputAlphabet.symm b])
          (B * x.length + 2 ^ (2 ^ (B * (r + 1)))))

/-- Decision with the cube-root bound, under the same input and output conventions. -/
def Decision1_3TM : Prop :=
  ∃ (M : Turing.TM2ComputableAux (Option Bool) Bool) (B : ℕ),
    0 < B ∧ (∀ k, Finite (M.tm.Γ k)) ∧
    ∀ (n : ℕ) (d : Fin n → ℕ),
      let x := degreeInput d
      let r := Nat.nthRoot 3 (Nat.log 2 n)
      ∃ b : Bool,
        (b = true ↔ ∃ G : SimpleGraph (Fin n),
          G.IsBipartite ∧ ∀ v, (G.neighborSet v).ncard = d v) ∧
        Nonempty (Turing.TM2OutputsInTime M.tm
          (x.map M.inputAlphabet.symm)
          (some [M.outputAlphabet.symm b])
          (B * x.length + 2 ^ (2 ^ (B * (r + 1)))))

end BDR
