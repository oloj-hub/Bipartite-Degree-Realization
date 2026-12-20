import BDR.TMSlots

/-! # Reconstructing the processed set along the public path -/

namespace BDR.Machine
open Entry

namespace HasCode

variable {E : Env} {m k : E → ℕ} {A : E → Type} {e : ∀ i, A i → Word}
  {c : ∀ i, Entry.Code (m i) (A i) (k i)} [∀ i, Inhabited (A i)]

private theorem status_step {n t k : ℕ} {α : Type} [Inhabited α]
    (c : Code n α k) (ht : t+1 < n+1) :
    status c (t+1) ht = true ↔
      (lookup c ⟨t+1,ht⟩).isSome = true ∨
      ((lookup c ⟨t,Nat.lt_of_succ_lt ht⟩).getD
        (default,status c t (Nat.lt_of_succ_lt ht))).2 = true := by
  rw [status]
  cases lookup c ⟨t+1,ht⟩ <;>
    cases lookup c ⟨t,Nat.lt_of_succ_lt ht⟩ <;> simp

theorem mark (h : HasCode E e c) (vk : Val E k) (deflt : Can E (fun i => e i default))
    {x : ∀ i, Grade (m i)} (hx : Val E (fun i => (x i).val)) :
    Check E (fun i => status (c i) (x i).val (x i).isLt = true) := by
  let f (i : E) (t : ℕ) :=
    if ht : t < m i + 1 then status (c i) t ht else false
  have a : Can E (fun i => flag (f i (x i).val)) := by
    apply Can.iter (fun i t => flag (f i t)) hx
    · exact h.can.left.congr (by intro; simp [f,status])
    · exact ⟨_,Poly.const 1,by intros; simp only [flag]; split <;> simp⟩
    intro D r t vt lt prev
    let j (i : D) : Grade (m (r i)) :=
      ⟨t i+1, Nat.lt_of_le_of_lt (lt i) (x (r i)).isLt⟩
    let y (i : D) : Grade (m (r i)) := ⟨t i, Nat.lt_of_succ_lt (j i).isLt⟩
    have b := (h.pull r).find (vk.pull r) (x := j) vt.succ
    have u := ((h.pull r).find (vk.pull r) (x := y) vt).getD
      (z := fun i => (default,f (r i) (t i))) ((deflt.pull r).join prev)
    unfold prodWord at u
    refine (Check.flagCan (b.present.or u.right.bool |>.iff ?_))
    intro i
    have ht : t i+1 < m (r i)+1 := (j i).isLt
    simp only [f,dif_pos ht,dif_pos (Nat.lt_of_succ_lt ht)]
    exact (status_step _ ht).symm
  apply a.bool.iff
  intro i
  simp only [f,dif_pos (x i).isLt]

theorem processed (h : HasCode E e c) (vm : Val E m) (vk : Val E k)
    (deflt : Can E (fun i => e i default)) :
    Mask E (fun i => Entry.processed (c i)) :=
  Mask.make vm.succ _ (fun r _ hx =>
    ((h.pull r).mark (vk.pull r) (deflt.pull r) hx).iff (by intro i; simp [Entry.processed]))

end HasCode
end BDR.Machine
