import BDR.Lower.Reduction

/-!
# Lemma 1.5, the reduction from CNF satisfiability

One finite TM2 machine writes a graphical degree sequence for every
CNF formula, including unsatisfiable formulas. The reduction has no
complexity assumption. For the actual list and its construction, see
`BDR.Lower.degreeList_spec` and `BDR.Lower.prints_degreeList`.
-/

namespace BDR
open Lower

/-- The formula is satisfiable exactly when the output has a bipartite
realization. The time, number of degrees and output length have a common
bound in terms of the length s of the input word. -/
theorem lemma_1_5 :
    ∃ (R : Turing.TM2ComputableAux (Option Bool) (Option Bool)) (C : ℕ),
      (∀ j, Finite (R.tm.Γ j)) ∧ 0 < C ∧
      ∀ (v : ℕ) (F : Std.Sat.CNF (Fin v)),
        let s := (cnfInput F).length
        let t := 2 ^ ((C * Nat.log 2 (s + 2)) ^ 3)
        ∃ (n : ℕ) (d : Fin n → ℕ),
          (2 ≤ n ∧ (∀ i, d i < n) ∧
            ∃ G : SimpleGraph (Fin n), ∀ i, (G.neighborSet i).ncard = d i) ∧
          ((∃ a : Fin v → Bool, ∀ clause ∈ F.clauses.toList,
              ∃ x ∈ clause, a x.1 = x.2) ↔
           ∃ G : SimpleGraph (Fin n),
             G.IsBipartite ∧ ∀ i, (G.neighborSet i).ncard = d i) ∧
          n ≤ t ∧ (degreeInput d).length ≤ t ∧
          Nonempty (Turing.TM2OutputsInTime R.tm
            ((cnfInput F).map R.inputAlphabet.symm)
            (some ((degreeInput d).map R.outputAlphabet.symm)) t) := by
  simpa only [timedReduction, sat_iff, budget, finiteWork, valid, graphical,
    bipartite, run] using reduction

alias cnf_to_bdr := lemma_1_5

end BDR

#print axioms BDR.lemma_1_5
