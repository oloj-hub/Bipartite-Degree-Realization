import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! # Bipartite degree realization with an unspecified bipartition -/

namespace BDR

/-- Each vertex receives its prescribed degree. The two color classes are free. -/
def Realizable {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), G.IsBipartite ∧ ∀ v, (G.neighborSet v).ncard = d v

end BDR
