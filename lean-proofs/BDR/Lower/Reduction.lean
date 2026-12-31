import BDR.Lower.ApproximateCounts
import BDR.Lower.Print

/-!
# The reduction and the lower bound

The forward direction uses exact Gale inequalities. For the reverse
direction the last construction gives only the relaxed inequalities,
with slack g. The approximate and exact count lemmas recover the
chain with that same slack, which the walk construction tolerates.
-/
namespace BDR.Lower

/-- The degree multiset determined by F. It does not depend on an
assignment or on a proposed bipartition. -/
def degreeBag {v : ℕ} (F : Formula v) : Multiset ℕ :=
  (blueprint ⟨v, F⟩).boards.degreesFor

/-- The combinatorial reduction. Every ordering of the multiset is
graphical and has a bipartite realization exactly when F is satisfiable. -/
theorem degreeBag_spec {v : ℕ} (F : Formula v) {l : List ℕ}
    (hl : (l : Multiset ℕ) = degreeBag F) :
    valid l.get ∧ (satisfiable F ↔ bipartite l.get) := by
  let i : Source := ⟨v, F⟩
  have h := (blueprint i).boards_valid
  obtain ⟨e, hv⟩ := h.list_spec (l := l) hl
  refine ⟨hv, ?_⟩
  rw [← divides_iff, e]
  constructor
  · intro a
    exact Boards.forward h ((blueprint i).accepts (blueprint_forward i a))
  · intro b
    exact blueprint_backward i ((blueprint i).recovered (Boards.backward h b))

/-- A concrete list for each formula. Sorting makes its order independent
of how individual occurrences were generated. -/
def degreeList {v : ℕ} (F : Formula v) : List ℕ :=
  (degreeBag F).sort (· ≤ ·)

/-- Correctness of the explicit map, independently of the time bound. -/
theorem degreeList_spec {v : ℕ} (F : Formula v) :
    valid (degreeList F).get ∧
      ((∃ a, F.Sat a) ↔ bipartite (degreeList F).get) :=
  degreeBag_spec F (Multiset.sort_eq _ _)

/-- The timed machine prints precisely this list, including repetitions. -/
theorem prints_degreeList : prints (fun i => degreeList i.2) :=
  print_boards (fun i => (blueprint i).boards) gen_blueprint.boards
    (fun i => (blueprint i).boards_valid)

/-- Lemma 1.5 with bounds on the output size and running time. -/
theorem reduction : timedReduction := by
  obtain ⟨R, C, hR, hC, run⟩ := prints_degreeList
  refine ⟨R, C, hR, hC, ?_⟩
  intro v F
  obtain ⟨hd, iff⟩ := degreeList_spec F
  exact ⟨_, (degreeList F).get, hd, iff, run ⟨v, F⟩⟩

/-- No assumption is needed about the reduction or the composition of machines. -/
theorem lower_bound : polynomialSizeCNFETH → lowerBound := transfer reduction

end BDR.Lower
