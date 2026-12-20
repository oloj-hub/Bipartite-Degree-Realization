import BDR.TMPower

/-! # Testing, unwrapping and scanning optional values -/

namespace BDR.Machine

variable {E : Env} {A : E → Type} {e : ∀ i, A i → Word} {x : ∀ i, Option (A i)}

theorem Can.present (a : Can E (fun i => optionWord (e i) (x i))) :
    Check E (fun i => (x i).isSome = true) :=
  a.empty.not.iff (by intro i; cases x i <;> simp [optionWord,pair])

theorem Can.optCases (a : Can E (fun i => optionWord (e i) (x i))) (y : E → Word)
    (zero : ∀ {D} (r : Into D E), (∀ i, x (r i) = none) → Can D (fun i => y (r i)))
    (one : ∀ {D} (r : Into D E) (z : ∀ i, A (r i)), (∀ i, x (r i) = some (z i)) →
      Can D (fun i => e (r i) (z i)) → Can D (fun i => y (r i))) :
    Can E y := by
  apply a.present.split
  · intro D p hp
    choose z hz using fun i => Option.isSome_iff_exists.mp (hp i)
    have v : Can D (fun i => pair (e (p i) (z i)) []) :=
      (a.pull p).congr (by intro i; rw [hz i]; rfl)
    exact one p z hz v.left
  · intro D p hp
    exact zero p (fun i => Option.not_isSome_iff_eq_none.mp (hp i))

theorem Can.getD (a : Can E (fun i => optionWord (e i) (x i)))
    {z : ∀ i, A i} (b : Can E (fun i => e i (z i))) :
    Can E (fun i => e i ((x i).getD (z i))) := by
  apply a.optCases
  · intro D r none
    exact (b.pull r).congr (by intro i; rw [none i]; rfl)
  · intro D r y h v
    exact v.congr (by intro i; rw [h i]; rfl)

theorem Series.findFirst {l : ∀ i, List (Option (A i))}
    (h : Series E (fun i => optionWord (e i)) l) :
    Can E (fun i => optionWord (e i) ((l i).findSome? id)) := by
  apply h.fold (fun i t => optionWord (e i) (t.findSome? id)) (Can.zero _) h.can.size
  · intro i t ht
    cases h' : t.findSome? id with
    | none => exact Nat.zero_le _
    | some y =>
      obtain ⟨u,a,v,rfl,hx,_⟩ := List.findSome?_eq_some_iff.mp h'
      have mem : some y ∈ l i := ht.subset (by simp [show a = some y from hx])
      exact vec_mem (List.mem_map_of_mem mem)
  · intro D r x t _ hx _ rest
    apply (hx.present.ite hx rest).congr
    intro i
    cases x i <;> rfl

end BDR.Machine
