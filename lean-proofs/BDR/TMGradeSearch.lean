import BDR.TMGradeTests

/-! # A finite machine for the decision part of Theorem 1.2 -/

namespace BDR.Machine

private theorem gradeBudget (n : ℕ) (hn : 2 ≤ n) :
    n ≤ envelope 201 (fun n => Nat.sqrt (Nat.log 2 n)) n ∧
    Fintype.card (Entry.Code n (Label n) (capacity n)) ≤
      envelope 201 (fun n => Nat.sqrt (Nat.log 2 n)) n := by
  let count := Fintype.card (Entry.Code n (Label n) (capacity n))
  have pos : 0 < count := Fintype.card_pos
  have w : count ^ 2 * n ≤ envelope 201 (fun n => Nat.sqrt (Nat.log 2 n)) n := by
    have h := table_code_pairs_bound n hn 1
    rw [Nat.pow_one] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.le_succ _))))
  exact ⟨(Nat.le_mul_of_pos_left _ (by positivity)).trans w,
    (Nat.le_self_pow (by decide : 2 ≠ 0) count).trans
      ((Nat.le_mul_of_pos_right _ (by omega)).trans w)⟩

theorem grade_le (n : ℕ) : n ≤ envelope 201 (fun m => Nat.sqrt (Nat.log 2 m)) n := by
  by_cases hn : 2 ≤ n
  · exact (gradeBudget n hn).1
  · exact (show n ≤ 1 by omega).trans (Nat.one_le_pow _ _ (by decide))

/-- The grade search is independent of the balanced exchange proof. -/
theorem gradeMachine : TimeClaim (fun n => Nat.sqrt (Nat.log 2 n)) := by
  apply toMachine grade_le
  intro E n d h base
  apply (h.gradeTests.accept h.count.gradeCapacity (label_default E n) ?_).iff
  · intro i
    exact (and_iff_right (h.range i)).symm.trans (table_decision_iff (d i))
  exact (Poly.self E.base).mono (fun i => (gradeBudget _ (h.large i)).2.trans (base i))

end BDR.Machine
