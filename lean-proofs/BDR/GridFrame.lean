import BDR.GridVisits

namespace BDR.Sharp
variable {n H q : ℕ}

/-- A visit also has a panel with inclusive coordinate bounds for the
corrections. Each allowed number of primary choices can be split between
the two sides of the panel with at least one third of the gain on each. -/
structure Frame (G : MarkedGrid n H q) (w : GridVisit) (lo hi p N : ℕ) : Prop where
  interior : w.Interior H q
  limits : G.mark w.row w.left ≤ lo ∧ lo ≤ hi ∧ hi ≤ G.mark w.row w.right
  choices : ∀ h ≤ N, ∃ L R : GridSelection,
    L.Inside (G.pos w.row) (G.up w.row) (G.down w.row) (G.mark w.row w.left) (lo-1) ∧
    R.Inside (G.pos w.row) (G.up w.row) (G.down w.row) (hi+1) (G.mark w.row w.right) ∧
    L.gain (G.pos w.row) + R.gain (G.pos w.row) = (p : ℤ)*h ∧
    (p : ℤ)*h ≤ 3 * L.gain (G.pos w.row) ∧ (p : ℤ)*h ≤ 3 * R.gain (G.pos w.row) ∧
    (∀ s, 0 ≤ L.profile (G.pos w.row) s ∧ L.profile (G.pos w.row) s ≤ L.gain (G.pos w.row)) ∧
    (∀ s, 0 ≤ R.profile (G.pos w.row) s ∧ R.profile (G.pos w.row) s ≤ R.gain (G.pos w.row))

end BDR.Sharp
