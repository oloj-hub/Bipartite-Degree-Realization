import BDR

/-- Theorem 1.2, decision part. The first component is the answer and
the second counts the visits made by the deterministic search. -/
theorem BDR.theorem_1_2 {n : ℕ} (d : Fin n → ℕ) :
    ((BDR.decideBDR d).1 = true ↔
      ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ ∀ v, (G.neighborSet v).ncard = d v) ∧
    (2 ≤ n → (BDR.decideBDR d).2 ≤ 2 ^ (2 ^ (222 * Nat.sqrt (Nat.log 2 n)))) :=
  ⟨BDR.decideBDR_correct d, BDR.visit_bound d⟩

#print axioms BDR.theorem_1_2
