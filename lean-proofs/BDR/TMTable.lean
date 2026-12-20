import BDR.TMUpdates

/-!
# The table algorithm

On each round, scan the list of all entries, retaining an entry exactly
when it has a predecessor in the preceding round's list. Every stored
round is a sublist of the original list, even when that list has repeats.
-/

namespace BDR.Machine

theorem serial_filter {α : Type} (e : α → Word) (l : List α) (p : α → Bool) :
    (serial e (l.filter p)).length ≤ (serial e l).length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.filter_cons]
    split <;> simp only [serial_cons,pair_length] <;> omega

variable {E : Env} {m k : E → ℕ} {A : E → Type} {e : ∀ i, A i → Word}
  {P : ∀ i, Tests (m i) (A i)} [∀ i, Inhabited (A i)] [∀ i, Fintype (A i)]

theorem LocalTests.accept (h : LocalTests E P e) (vk : Val E k)
    (deflt : Can E (fun i => e i default))
    (bound : Small E (fun i => Fintype.card (Entry.Code (m i) (A i) (k i)))) :
    Check E (fun i => (P i).Accept (k i)) := by
  classical
  obtain ⟨l,all,mem⟩ := h.pool.entries h.count vk deflt bound
  let L (i : E) (t : ℕ) := (l i).filter fun x => decide ((P i).Marked (k i) t x)
  have lm (i : E) (t : ℕ) (x : Entry (m i) (A i) (k i)) :
      x ∈ L i t ↔ (P i).Marked (k i) t x := by simp [L,mem]
  have run : Series E (fun i => entryWord (e i)) (fun i => L i (m i+1)) := by
    apply Can.iter (fun i t => serial (entryWord (e i)) (L i t)) h.count.succ
    · exact all.filter (fun i => (P i).Marked (k i) 0) (fun r x _ hx =>
        (HasEntry.initial hx (h.count.pull r)).iff (by intro; rw [Tests.Marked]))
    · exact ⟨_,all.can.size,fun _ _ _ => serial_filter _ _ _⟩
    intro D r t _ _ prev
    have old : Series D (fun i => entryWord (e (r i))) (fun i => L (r i) (t i)) := prev
    apply (all.pull r).filter (fun i => (P (r i)).Marked (k (r i)) (t i+1))
    intro F p x _ hx
    have xt : HasEntry F (fun i => e (r (p i))) x := hx
    apply ((old.pull p).any (fun i y => (P (r (p i))).Step y (x i)) ?_).iff
    · intro i
      simp only [lm,Tests.Marked]
    intro G q y _ hy
    exact (h.pull ((r.thenDo p).thenDo q)).step hy (xt.pull q)
  apply (run.any (fun _ => Tests.Final)
    (fun r _ _ hx => HasEntry.final hx (h.count.pull r))).iff
  intro i
  simp only [lm,Tests.Accept]

end BDR.Machine
