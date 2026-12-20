import BDR.TMBlockLabels
import BDR.BlockTests
import BDR.TMDegreeStats

/-! # Computing the degree profile, the link and the two minimizer tests -/

namespace BDR.Machine
open Finset Sharp

variable {E D : Env} {n m : E → ℕ} {d : ∀ i, Fin (n i) → ℕ}
  {x y : ∀ i, Grade (n i)} {A B : ∀ i, Data (n i) (m i)}

def HasData (E : Env) {n m : E → ℕ} (A : ∀ i, Data (n i) (m i)) : Prop :=
  Can E (fun i => dataWord (A i))

namespace HasData

theorem pull (h : HasData E A) (r : Into D E) : HasData D (fun i => A (r i)) :=
  Can.pull h r

theorem lo (h : HasData E A) : Val E (fun i => (A i).lo.val) := by
  unfold HasData dataWord at h
  exact h.left.left

theorem hi (h : HasData E A) : Val E (fun i => (A i).hi.val) := by
  unfold HasData dataWord at h
  exact h.left.right

theorem R (h : HasData E A) : Mask E (fun i => (A i).R) := by
  unfold HasData dataWord at h
  exact h.right.left

theorem a (h : HasData E A) : Val E (fun i => (A i).a.val) := by
  unfold HasData dataWord at h
  exact h.right.right.left

theorem e (h : HasData E A) : Val E (fun i => (A i).e.val) := by
  unfold HasData dataWord at h
  exact h.right.right.right.left

theorem p (h : HasData E A) : Val E (fun i => (A i).p.val) := by
  unfold HasData dataWord at h
  exact h.right.right.right.right.left

theorem q (h : HasData E A) : Val E (fun i => (A i).q.val) := by
  unfold HasData dataWord at h
  exact h.right.right.right.right.right.left

theorem L (h : HasData E A) : Val E (fun i => (A i).L.val) := by
  unfold HasData dataWord at h
  exact h.right.right.right.right.right.right.left

theorem U (h : HasData E A) : Val E (fun i => (A i).U.val) := by
  unfold HasData dataWord at h
  exact h.right.right.right.right.right.right.right

theorem cnt (a : HasData E A) (h : Degrees E d) (v : Val E (fun i => (x i).val)) :
    Val E (fun i => Sharp.cnt (d i) (A i).R (A i).a.val (x i)) :=
  a.a.add ((a.R.filter h.count (fun i j => (x i).val < d i j)
    (fun r _ hj => (v.pull r).lt ((h.pull r).atIndex hj))).card h.count)

theorem geCnt (a : HasData E A) (h : Degrees E d) (v : Val E (fun i => (x i).val)) :
    Val E (fun i => Sharp.geCnt (d i) (A i).R (A i).a.val (x i)) :=
  a.a.add ((a.R.filter h.count (fun i j => (x i).val ≤ d i j)
    (fun r _ hj => (v.pull r).le ((h.pull r).atIndex hj))).card h.count)

theorem exc (a : HasData E A) (h : Degrees E d) (v : Val E (fun i => (x i).val)) :
    Val E (fun i => Sharp.exc (d i) (A i).R (A i).a.val (A i).e.val (A i).hi (x i)) :=
  (a.e.add ((a.hi.sub v).mul a.a)).add (h.excess a.R v)

theorem link (a : HasData E A) (b : HasData E B) (h : Degrees E d) :
    Check E (fun i => ProfileLink (d i) (B i).lo (B i).hi (B i).R
      (B i).a.val (B i).e.val (A i).a.val (A i).e.val) :=
  (a.a.eq (b.geCnt h b.lo)).and (a.e.eq ((b.exc h b.lo).add a.a))

theorem peak (a : HasData E A) (b : HasData E B) (h : Degrees E d)
    (u : Val E (fun i => (x i).val)) (v : Val E (fun i => (y i).val)) :
    Check E (fun i => Peak (A i).L (A i).U (x i) (y i)
      (Sharp.geCnt (d i) (B i).R (B i).a.val (x i))
      (Sharp.cnt (d i) (B i).R (B i).a.val (x i))) :=
  (((u.eq a.L).or (v.le (b.geCnt h u))).and
    ((u.eq a.U).or ((b.cnt h u).le v))).iff (by intro; simp only [Peak,Fin.ext_iff])

end HasData
end BDR.Machine
