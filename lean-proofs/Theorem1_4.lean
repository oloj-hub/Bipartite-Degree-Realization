import Lemma1_5
import BDR.Lower.Quasipolynomial

/-!
# Theorem 1.4, the conditional time lower bound

Lemma 1.5 gives the unconditional reduction. Theorem 1.4 assumes
deterministic polynomial-size CNF-ETH and requires the BDR machine
to answer correctly only on graphical inputs. The statement spells
out both the hypothesis and the promise.
-/

namespace BDR
open Lower

/-- Theorem 1.4 with real exponents. Only the final step budget is
rounded down. The machine counts an integer number of transitions. -/
theorem theorem_1_4
    (cnfETH :
      ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧
        ¬ ∃ (M : Turing.TM2ComputableAux (Option Bool) Bool) (A : ℝ),
          (∀ j, Finite (M.tm.Γ j)) ∧ 0 < A ∧
          ∀ (v : ℕ) (F : Std.Sat.CNF (Fin v)),
            (2 ≤ v ∧ (F.clauses.size : ℝ) ≤ (v : ℝ) ^ c ∧
              ∀ C ∈ F.clauses.toList, C.Nodup) →
            ∃ b : Bool,
              (b = true ↔ ∃ a : Fin v → Bool, ∀ clause ∈ F.clauses.toList,
                ∃ x ∈ clause, a x.1 = x.2) ∧
              Nonempty (Turing.TM2OutputsInTime M.tm
                ((cnfInput F).map M.inputAlphabet.symm)
                (some [M.outputAlphabet.symm b]) ⌊A * (2 : ℝ) ^ (ρ * (v : ℝ))⌋₊)) :
    ∃ δ : ℝ, 0 < δ ∧
      ¬ ∃ (M : Turing.TM2ComputableAux (Option Bool) Bool) (A : ℝ),
        (∀ j, Finite (M.tm.Γ j)) ∧ 0 < A ∧
        ∀ (n : ℕ) (d : Fin n → ℕ),
          (2 ≤ n ∧ (∀ i, d i < n) ∧
            ∃ G : SimpleGraph (Fin n), ∀ i, (G.neighborSet i).ncard = d i) →
          ∃ b : Bool,
            (b = true ↔ ∃ G : SimpleGraph (Fin n),
              G.IsBipartite ∧ ∀ i, (G.neighborSet i).ncard = d i) ∧
            Nonempty (Turing.TM2OutputsInTime M.tm
              ((degreeInput d).map M.inputAlphabet.symm)
              (some [M.outputAlphabet.symm b])
              ⌊A * (2 : ℝ) ^
                ((2 : ℝ) ^ (δ * (Real.logb 2 (n : ℝ)) ^ (1 / 3 : ℝ)))⌋₊) := by
  apply lower_real
  simpa only [realSAT, sat_iff, finiteWork, run, List.map_cons, List.map_nil] using cnfETH

end BDR

#print axioms BDR.theorem_1_4
