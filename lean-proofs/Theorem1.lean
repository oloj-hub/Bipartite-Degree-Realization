import BDR
import BDR.TMCorollaries

/-!
# Theorem 1, decision part

The grade machine uses the ordered-grid bound and the count, excess
and cutoff labels. The public statement refers only to the input
encoding and Mathlib definitions.
-/

namespace BDR

/-- A single finite Mathlib TM2 decides bipartite degree realization
within the square-root bound, including a linear term for reading the input. -/
theorem theorem_1_tm : Decision1TM := Machine.gradeMachine

/-- The decision theorem under its original name. -/
theorem theorem_1_decision : Decision1TM := theorem_1_tm

/-- On the input range of the paper the running time depends only on n. -/
theorem theorem_1_bounded :
    ∃ (M : Turing.TM2ComputableAux (Option Bool) Bool) (B : ℕ),
      0 < B ∧ (∀ k, Finite (M.tm.Γ k)) ∧
      ∀ (n : ℕ) (d : Fin n → ℕ), 2 ≤ n → (∀ v, d v < n) →
        ∃ b : Bool,
          (b = true ↔ ∃ G : SimpleGraph (Fin n),
            G.IsBipartite ∧ ∀ v, (G.neighborSet v).ncard = d v) ∧
          Nonempty (Turing.TM2OutputsInTime M.tm
            ((degreeInput d).map M.inputAlphabet.symm)
            (some [M.outputAlphabet.symm b])
            (2 ^ (2 ^ (B * Nat.sqrt (Nat.log 2 n))))) := by
  apply Machine.TimeClaim.bounded theorem_1_tm Machine.grade_le
  intro n hn
  have h : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  exact Nat.sqrt_le_sqrt h

end BDR

#print axioms BDR.theorem_1_tm
#print axioms BDR.theorem_1_decision
#print axioms BDR.theorem_1_bounded
