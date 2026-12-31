import Std.Sat.CNF.Basic
import BDR.TMStatement

/-!
# Statements for the CNF-ETH lower bound

The only input encodings are cnfInput and the upper bound's degreeInput.
The transfer first uses integer rates and step bounds. RealTransfer
then gives the result with real exponents.
-/

namespace BDR.Lower

abbrev Formula (v : ℕ) := Std.Sat.CNF (Fin v)
abbrev Tape := List (Option Bool)
abbrev Decider := Turing.TM2ComputableAux (Option Bool) Bool
abbrev Transducer := Turing.TM2ComputableAux (Option Bool) (Option Bool)

/-- True polarity means a positive occurrence. -/
def satisfiable {v : ℕ} (F : Formula v) : Prop :=
  ∃ a : Fin v → Bool, F.Sat a

/-- Each clause represents a set of literals.
There is no fixed width bound. Opposite signs are distinct literals. -/
def inFamily (c : ℕ) {v : ℕ} (F : Formula v) : Prop :=
  2 ≤ v ∧ F.clauses.size ≤ v ^ c ∧ ∀ C ∈ F.clauses.toList, C.Nodup

/-- Indices start at zero. The two signs of variable i use 2(i+1) and 2(i+1)+1. -/
def literalCode {v : ℕ} (x : Fin v × Bool) : ℕ :=
  2 * (x.1.val + 1) + if x.2 then 1 else 0

/-- Header v, then the literals of each clause followed by a zero. -/
def tokens {v : ℕ} (F : Formula v) : List ℕ :=
  v :: F.clauses.toList.flatMap (fun C => C.map literalCode ++ [0])

/-- Use the same binary integer convention as the upper bound.
Each integer ends in none. The integer zero is just this separator. -/
def cnfInput {v : ℕ} (F : Formula v) : Tape :=
  degreeInput (tokens F).get

def graphical {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), ∀ i, (G.neighborSet i).ncard = d i

def bipartite {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ ∀ i, (G.neighborSet i).ncard = d i

/-- The promised input class for the lower bound. -/
def valid {n : ℕ} (d : Fin n → ℕ) : Prop :=
  2 ≤ n ∧ (∀ i, d i < n) ∧ graphical d

/-- One deterministic machine, including finite alphabets on its work stacks. -/
def finiteWork {α : Type} (M : Turing.TM2ComputableAux (Option Bool) α) : Prop :=
  ∀ j, Finite (M.tm.Γ j)

/-- Halt with the whole word y as output in at most t steps. -/
def run {α : Type} (M : Turing.TM2ComputableAux (Option Bool) α)
    (x : Tape) (y : List α) (t : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime M.tm
    (x.map M.inputAlphabet.symm) (some (y.map M.outputAlphabet.symm)) t)

def fastSAT (c k : ℕ) : Prop :=
  ∃ (M : Decider) (A : ℕ), finiteWork M ∧ 0 < A ∧
    ∀ (v : ℕ) (F : Formula v), inFamily c F →
      ∃ b : Bool, (b = true ↔ satisfiable F) ∧
        run M (cnfInput F) [b] (A * 2 ^ (v / k))

/-- Deterministic polynomial-size CNF-ETH. The exponent rate is 1/k. -/
def polynomialSizeCNFETH : Prop :=
  ∃ c k : ℕ, 0 < c ∧ 0 < k ∧ ¬ fastSAT c k

def inner (n K : ℕ) : ℕ :=
  2 ^ (Nat.nthRoot 3 (Nat.log 2 n) / K)

def fastBDR (K : ℕ) : Prop :=
  ∃ (M : Decider) (A : ℕ), finiteWork M ∧ 0 < A ∧
    ∀ (n : ℕ) (d : Fin n → ℕ), valid d →
      ∃ b : Bool, (b = true ↔ bipartite d) ∧
        run M (degreeInput d) [b] (A * 2 ^ inner n K)

/-- The integer version of the conclusion of Theorem 1.4. -/
def lowerBound : Prop :=
  ∃ K : ℕ, 0 < K ∧ ¬ fastBDR K

/-- Cubing C as well as the logarithm simplifies the final calculation. -/
def budget (C s : ℕ) : ℕ :=
  2 ^ ((C * Nat.log 2 (s + 2)) ^ 3)

/-- The unconditional reduction of Lemma 1.5. One uniform machine writes the explicit
degree sequence, including repetitions, for every formula. The bound on the
output word is convenient for connecting machines. -/
def timedReduction : Prop :=
  ∃ (R : Transducer) (C : ℕ), finiteWork R ∧ 0 < C ∧
    ∀ (v : ℕ) (F : Formula v),
      let t := budget C (cnfInput F).length
      ∃ (n : ℕ) (d : Fin n → ℕ), valid d ∧
        (satisfiable F ↔ bipartite d) ∧ n ≤ t ∧ (degreeInput d).length ≤ t ∧
        run R (cnfInput F) (degreeInput d) t

/-- The machine composition property. The constant L accounts for
copying the intermediate word, changing alphabets and resetting the control. -/
def composeTM : Prop :=
  ∀ (R : Transducer) (D : Decider), finiteWork R → finiteWork D →
    ∃ (M : Decider) (L : ℕ), finiteWork M ∧ 0 < L ∧
      ∀ (x y : Tape) (b : Bool) (t u : ℕ),
        run R x y t → run D y [b] u →
        run M x [b] (L * (t + y.length + u + 1))

end BDR.Lower
