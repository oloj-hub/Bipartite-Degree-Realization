import BDR.TMAllocationLists

/-! # Enumerating the admissible allocations on stacks -/

namespace BDR.Machine
open Sharp Finset

variable {E : Env} {n : E → ℕ} {d : ∀ i, Fin (n i) → ℕ}
  {l : ∀ i, List (Fin (n i))}

theorem Series.toMask (v : Val E n)
    (a : Series E (fun i (x : Fin (n i)) => num x.val) l) :
    Mask E (fun i => (l i).toFinset) := by
  apply Mask.make v
  intro D r x hx
  exact ((a.pull r).any (fun i y => y = x i)
    (fun p y _ hy => (hy.nat.eq (hx.pull p)).iff (by intro; simp only [Fin.ext_iff]))).iff
      (by simp)

theorem Degrees.listAllocations (h : Degrees E d) (budget : ShortLists E n)
    (xs : Series E (fun i (x : Fin (n i)) => num x.val) l) (nd : ∀ i, (l i).Nodup) :
    Series E (fun i => @mask (n i)) (fun i => allocationList (d i) (l i)) := by
  have size := (((Poly.const 2).mul ((Poly.const 3).mul h.count.small)).add
    (Poly.const 1)).mul budget
  apply xs.fold (fun i t => serial mask (allocationList (d i) t))
    ((Mask.empty h.count).can.join (Can.zero E)) size
    (fun i t ht => allocationList_length (h.large i) (h.range i) ((nd i).sublist ht.sublist))
  intro D r x t _ hx tail acc
  have a := h.pull r
  have u := (tail.toMask a.count).insert a.count hx.nat
  have old : Series D (fun i => @mask (n (r i)))
      (fun i => allocationList (d (r i)) (t i)) := acc
  have add := old.map (B := fun i => Finset (Fin (n (r i)))) (fun _ => mask)
    (fun i => insert (x i)) (by
      intro F p R _ hR
      have m : Mask F R := hR
      exact (m.insert (a.count.pull p) (hx.nat.pull p)).can)
  simp only [allocationList]
  exact (old.append add).filter
    (fun i => Listed (d (r i)) (insert (x i) (t i).toFinset))
    (fun p _ _ v => (a.pull p).listed ((budget.pull r).pull p) (u.pull p) v)

theorem Degrees.allocations (h : Degrees E d) (budget : ShortLists E n)
    {B : ∀ i, Finset (Fin (n i))} (u : Mask E B) :
    Pool E (fun i (s : ↥(Sharp.allocations (d i) (B i))) => mask s.val) := by
  let vertices (i : E) := (List.finRange (n i)).filter (fun x => decide (x ∈ B i))
  have list : Series E (fun i (x : Fin (n i)) => num x.val) vertices :=
    (Series.finRange h.count).filter (fun i x => x ∈ B i) (fun r _ _ hx => (u.pull r).mem hx.nat)
  have nd (i : E) : (vertices i).Nodup := (List.nodup_finRange _).filter _
  have eq (i : E) : (vertices i).toFinset = B i := by ext; simp [vertices]
  apply Pool.subtype (h.listAllocations budget list nd)
    (fun i => allocationList_nodup _ (nd i)) (fun i s => s ∈ Sharp.allocations (d i) (B i))
  intro i s
  rw [mem_allocationList,eq,mem_allocations]

end BDR.Machine
