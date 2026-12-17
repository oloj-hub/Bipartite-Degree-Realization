import BDR.Tests

/-! # Checking an update one ordered pair of grades at a time -/

namespace BDR.Tests

variable {n k : ℕ} {α : Type} [Inhabited α] [DecidableEq α]

/-- With membership and labels available by grade, one test reads only
grades i, j and z. Membership in the enlarged retained set is tested
directly, without constructing a new set. -/
def pairTest (P : Tests n α) (s t : Entry n α k) (z : Grade n) (a : α)
    (i j : Grade n) : Bool :=
  let g := write s z a
  let live := fun u => u = z ∨ u ∈ s.W
  decide (
    z ∉ s.U ∧
    (i ∈ t.U ↔ i = z ∨ i ∈ s.U) ∧
    (i ∈ t.W → live i) ∧
    (i ∈ t.W → read t i = g i) ∧
    (live i → live j → P.needs i (g i) j → P.check i (g i) j (g j) = true) ∧
    (j ∈ s.U → P.needs z (g z) j → j ∈ s.W) ∧
    (live i → i ∉ t.W → P.needs i (g i) j → j ∈ t.U))

/-- The full update is equivalent to the conjunction of the pair tests.
In particular, pairs on the diagonal are included even for a single grade. -/
theorem update_iff_pairs (P : Tests n α) (s t : Entry n α k) (z : Grade n) (a : α) :
    P.Update s t z a ↔ ∀ i j, P.pairTest s t z a i j = true := by
  simp only [Update, pairTest, decide_eq_true_eq, ← Finset.mem_insert]
  constructor
  · rintro ⟨hz, hu, hw, hr, hc, hb, hf⟩ i j
    exact ⟨hz, by rw [hu], fun hi => hw hi, hr i, fun hi => hc i hi j,
      hb j, fun hi ht => hf i hi ht j⟩
  · intro h
    refine ⟨(h z z).1, Finset.ext fun i => (h i i).2.1,
      fun i hi => (h i i).2.2.1 hi, fun i => (h i i).2.2.2.1,
      ?_, ?_, ?_⟩
    · exact fun i hi j => (h i j).2.2.2.2.1 hi
    · exact fun j => (h z j).2.2.2.2.2.1
    · exact fun i hi ht j => (h i j).2.2.2.2.2.2 hi ht

end BDR.Tests
