import BDR.Lower.Budget
import Mathlib.Data.Multiset.Sort

/-!
# A fixed order for the degree list

A construction with multisets is independent of the order of equal
occurrences. To specify the very word written by the machine, output
the degrees in nondecreasing order. Since every degree is below the
length of the list, one scan for each possible value suffices.
-/

namespace BDR.Lower
open BDR.Machine

private def copiesOf (l : List ℕ) (k : ℕ) := l.filter (fun x => decide (x = k))

private theorem only_copies {l : List ℕ} {k x : ℕ} (h : x ∈ copiesOf l k) : x = k :=
  of_decide_eq_true (List.mem_filter.mp h).2

private theorem ordered (l : List ℕ) (h : ∀ j, l.get j < l.length) :
    (List.range l.length).flatMap (copiesOf l) = (l : Multiset ℕ).sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise' ?_ (Multiset.pairwise_sort _ _) ?_
  · rw [List.pairwise_flatMap]
    constructor
    · intro k _
      apply (List.pairwise_of_forall (R := fun _ _ : ℕ => True) (by simp)).imp_of_mem
      intro x y u v _
      exact (only_copies u).trans (only_copies v).symm |>.le
    · apply (List.sortedLT_range _).pairwise.imp
      intro a b hab x hx y hy
      rw [only_copies hx, only_copies hy]
      exact hab.le
  · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Multiset.coe_eq_coe, List.perm_iff_count]
    intro x
    rw [List.count_flatMap, List.sum_map_eq_nsmul_single x, List.count_range]
    · by_cases m : x ∈ l
      · obtain ⟨j, rfl⟩ := List.get_of_mem m
        rw [if_pos (h j), one_smul, Function.comp_apply, copiesOf, List.count_filter (by simp)]
      · simp [Function.comp_apply, copiesOf, List.count_filter (a := x) (p := fun y => decide (y = x))
          (by simp), List.count_eq_zero_of_not_mem m]
    · intro y ne _
      exact List.count_eq_zero_of_not_mem (fun e => ne (only_copies e).symm)

/-- The scans, including those for absent values, are paid for. -/
theorem sort_degrees {E : Env} {l : E → List ℕ}
    (a : Series E (fun _ => BDR.Machine.num) l)
    (h : ∀ i j, (l i).get j < (l i).length) :
    Series E (fun _ => BDR.Machine.num)
      (fun i => (l i : Multiset ℕ).sort (· ≤ ·)) := by
  have r : Series E (fun _ => BDR.Machine.num) (fun i => List.range (l i).length) := by
    apply ((Series.finRange a.length).map (fun _ => BDR.Machine.num)
      (fun _ j => j.val) (fun _ _ _ v => v)).congr
    intro i
    apply List.ext_getElem <;> simp
  have t := r.flatMap (fun _ => BDR.Machine.num) (fun i => copiesOf (l i)) (by
    intro D p k _ v
    have b : Val D k := v
    exact (a.pull p).filter (fun i x => x = k i)
      (fun q x _ u => Val.eq (n := x) u (b.pull q)))
  exact t.congr (fun i => ordered _ (h i))

end BDR.Lower
