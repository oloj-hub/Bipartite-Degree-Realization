import BDR.TMBlockSearch
import BDR.GridLog
import BDR.TMCorollaries

/-!
# Theorem 1.3, decision part

The block machine uses the balanced exchange lemma. The public
statement refers only to the input encoding and Mathlib definitions.
-/

namespace BDR

/-- A single finite Mathlib TM2 decides bipartite degree realization
within the cube-root bound, including a linear term for reading the input. -/
theorem theorem_1_3_tm : Decision1_3TM := Machine.blockMachine

/-- The general decision statement also allows out-of-range degrees. -/
theorem theorem_1_3_decision : Decision1_3TM := theorem_1_3_tm

/-- For n ≥ 2 and degrees below n, the time bound depends only on n. -/
theorem theorem_1_3 :
    ∃ (M : Turing.TM2ComputableAux (Option Bool) Bool) (B : ℕ),
      0 < B ∧ (∀ k, Finite (M.tm.Γ k)) ∧
      ∀ (n : ℕ) (d : Fin n → ℕ), 2 ≤ n → (∀ v, d v < n) →
        ∃ b : Bool,
          (b = true ↔ ∃ G : SimpleGraph (Fin n),
            G.IsBipartite ∧ ∀ v, (G.neighborSet v).ncard = d v) ∧
          Nonempty (Turing.TM2OutputsInTime M.tm
            ((degreeInput d).map M.inputAlphabet.symm)
            (some [M.outputAlphabet.symm b])
            (2 ^ (2 ^ (B * Nat.nthRoot 3 (Nat.log 2 n))))) := by
  obtain ⟨_,le,_⟩ := Machine.blockBudget 0
  exact Machine.TimeClaim.bounded theorem_1_3_tm le (fun _ hn => Sharp.r_pos hn)

alias theorem_1_3_bounded := theorem_1_3

end BDR

#print axioms BDR.lemma_A_3
#print axioms BDR.theorem_1_3_tm
#print axioms BDR.theorem_1_3_decision
#print axioms BDR.theorem_1_3
