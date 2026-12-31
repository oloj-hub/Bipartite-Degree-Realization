import BDR.Lower.Exchange

/-!
# Checking arbitrary pairs using a line of registers

Move the first value to the cell next to the second, test, then undo
every exchange. Previously checked edges impose no storage overhead.
-/
namespace BDR.Lower
open Stroke

def inspect (k : ℕ) : ℕ → List Stroke
  | 0 => [copy 0 2] ++ check 0 2
  | 1 => check (3*k+2) (3*k+5)
  | n+2 => exchange k ++ inspect (k+1) (n+1) ++ exchange k

variable {k n m : ℕ} {s t : State}

theorem at_pair (k : ℕ) (s : State) :
    data s k ≠ data s (k+1) ↔ s (3*k+2) ≠ s (3*k+5) := by
  simp only [data,show 3*(k+1)+2 = 3*k+5 by omega]

theorem shifted (h : Runs (exchange k) s t) (n : ℕ) :
    data t (k+1) ≠ data t (k+1+(n+1)) ↔ data s k ≠ data s (k+(n+2)) := by
  rw [exchange_data h]
  simp only [adjacent,Function.comp_apply,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by omega : k+(n+2) ≠ k) (by omega : k+(n+2) ≠ k+1),
    show k+1+(n+1) = k+(n+2) by omega]

theorem inspect_out (h : Runs (inspect k n) s t) :
    data s k ≠ data s (k+n) ∧ data t = data s := by
  induction n using Nat.twoStepInduction generalizing k s t with
  | zero =>
    rw [inspect,runs_append] at h
    obtain ⟨u,c,d⟩ := h
    have e := ((copy_iff (by decide : 0 ≤ 2)).mp (runs_one.mp c)).1
    exact False.elim ((check_out (by decide) d).1 ((e _ le_rfl (by decide)).trans
      (e _ (by decide) le_rfl).symm))
  | one =>
    obtain ⟨e,c⟩ := check_out (by omega) h
    exact ⟨(at_pair k s).mpr e,funext fun i => c _ (by omega)⟩
  | more n _ ih =>
    rw [inspect,runs_append] at h
    obtain ⟨v,g,d⟩ := h
    obtain ⟨u,c,p⟩ := runs_append.mp g
    obtain ⟨e,f⟩ := ih p
    refine ⟨(shifted c n).mp e,?_⟩
    funext i
    simp [exchange_data d,f,exchange_data c,adjacent]

theorem inspect_ok (h : data s k ≠ data s (k+n)) : ∃ t, Runs (inspect k n) s t := by
  induction n using Nat.twoStepInduction generalizing k s with
  | zero => exact (h rfl).elim
  | one => exact check_ok (by omega) ((at_pair k s).mp h)
  | more n _ ih =>
    obtain ⟨u,c⟩ := Switch.core_ok (3*k) s
    obtain ⟨v,d⟩ := ih ((shifted c n).mpr h)
    obtain ⟨t,b⟩ := Switch.core_ok (3*k) v
    exact ⟨t,runs_append.mpr ⟨v,runs_append.mpr ⟨u,c,d⟩,b⟩⟩

theorem inspect_bound (hk : 3*(k+n)+2 < m) :
    ∀ p ∈ inspect k n, p.Bound m := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero | one =>
    intro p h
    simp [inspect,check,copy] at h
    rcases h with rfl|rfl|rfl <;> simp [Bound] <;> omega
  | more n _ ih =>
    intro p h
    rw [inspect,List.mem_append,List.mem_append] at h
    rcases h with (h|h)|h
    · exact exchange_bound (by omega) p h
    · exact ih (by omega) _ h
    · exact exchange_bound (by omega) p h

def compareEdge (e : ℕ × ℕ) :=
  if e.1 ≤ e.2 then inspect e.1 (e.2-e.1) else inspect e.2 (e.1-e.2)

def circuit (g : Edges ℕ) := g.flatMap compareEdge

theorem compare_out {e : ℕ × ℕ} (h : Runs (compareEdge e) s t) :
    data s e.1 ≠ data s e.2 ∧ data t = data s := by
  unfold compareEdge at h
  split at h
  · simpa [Nat.add_sub_of_le (by omega : e.1 ≤ e.2)] using inspect_out h
  · simpa [Nat.add_sub_of_le (by omega : e.2 ≤ e.1),ne_comm] using inspect_out h

theorem compare_ok {e : ℕ × ℕ} (h : data s e.1 ≠ data s e.2) :
    ∃ t, Runs (compareEdge e) s t := by
  unfold compareEdge
  split
  · apply inspect_ok
    rwa [Nat.add_sub_of_le (by omega : e.1 ≤ e.2)]
  · apply inspect_ok
    rw [Nat.add_sub_of_le (by omega : e.2 ≤ e.1)]
    exact Ne.symm h

theorem circuit_iff (g : Edges ℕ) (s : State) :
    (∃ t, Runs (circuit g) s t) ↔ Proper (data s) g := by
  unfold circuit
  induction g generalizing s with
  | nil => simp [Runs,Proper]
  | cons e g ih =>
    rw [List.flatMap_cons]
    simp only [Proper,List.forall_mem_cons]
    constructor
    · rintro ⟨t,h⟩
      obtain ⟨u,d,b⟩ := runs_append.mp h
      obtain ⟨ne,eq⟩ := compare_out d
      exact ⟨ne,eq ▸ (ih u).mp ⟨t,b⟩⟩
    · rintro ⟨ne,p⟩
      obtain ⟨u,d⟩ := compare_ok ne
      obtain ⟨t,b⟩ := (ih u).mpr ((compare_out d).2.symm ▸ p)
      exact ⟨t,runs_append.mpr ⟨u,d,b⟩⟩

theorem circuit_sat (i : Source) :
    (∃ s t, Runs (circuit (constraintList i)) s t) ↔ satisfiable i.2 := by
  rw [← constraints_iff]
  simp only [circuit_iff]
  constructor
  · rintro ⟨s,h⟩
    exact ⟨_,h⟩
  · rintro ⟨c,h⟩
    let s : State := fun j => c (j/3)
    have e : data s = c := funext fun j => congrArg c (by omega : (3*j+2)/3 = j)
    exact ⟨s,e.symm ▸ h⟩

theorem circuit_bound {g : Edges ℕ} (r : InRange g n) (b : 3*n ≤ m) :
    ∀ p ∈ circuit g, p.Bound m := by
  intro p hp
  obtain ⟨x,hx,e⟩ := List.mem_flatMap.mp hp
  have := r x hx
  unfold compareEdge at e
  split at e <;> exact inspect_bound (by omega) p e

end BDR.Lower
