import BDR.TMSharpCapacity
import BDR.BlockDecision
import BDR.GridBalanced

/-! # A finite machine for the decision part of Theorem 1.3 -/

namespace BDR.Machine

/-- Try every block count with the same capacity. The budget used for
each trial comes from the bound for the sum over all the tables. -/
theorem blockMachine : TimeClaim Sharp.r := by
  obtain ⟨C,correct⟩ := Sharp.uniform_decision Sharp.balanced_grid
  obtain ⟨b,le,cost⟩ := blockBudget C
  apply toMachine le
  intro E n d h base
  have lists : ShortLists E n := (Poly.self E.base).mono (fun i =>
    (cost (d i) (h.large i) (h.range i)).1.trans (base i))
  have vk := h.blockCapacity C
  apply (h.count.succ.anyFin (fun i j =>
    (Sharp.blockTests (d i) j.val).Accept (Sharp.capacity C (n i))) ?_).iff
  · intro i
    rw [← correct (d i)]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨h.range _,j.val,Nat.le_of_lt_succ j.isLt,hj⟩
    · rintro ⟨_,m,hm,ok⟩
      exact ⟨⟨m,Nat.lt_succ_of_le hm⟩,ok⟩
  intro D r j hj
  have a := h.pull r
  apply (a.blockTests (lists.pull r) hj).accept (vk.pull r)
    (block_default a (fun i => (j i).val))
  apply (Poly.self D.base).mono
  intro i
  rw [r.base]
  exact ((cost (d (r i)) (a.large i) (a.range i)).2 (j i).val
    (Nat.le_of_lt_succ (j i).isLt)).trans (base _)

end BDR.Machine
