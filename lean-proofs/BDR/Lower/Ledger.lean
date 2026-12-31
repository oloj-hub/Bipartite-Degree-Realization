import BDR.Lower.Allocations

/-! # Reading an arbitrary feasible assignment line by line -/
namespace BDR.Lower.Tree

/-- X i and Y i are the two appearances of line i. The missing
appearance at each endpoint is filled with its reference values. -/
structure Ledger (T : Tree) where
  X : ℕ → Bag
  Y : ℕ → Bag
  a : ℕ → ℤ
  pick : ℕ → Allocation
  uses : ∀ i ≤ T.w.last, T.Assigns i (X i) (Y i) (pick i)
  still : ∀ i, i = 0 ∨ i = T.w.last → pick i = T.plain i
  numbers : ∀ i ≤ T.w.last, num (X i) = num (T.filled T.w.len i 1)
  pass : ∀ i < T.w.last, Pass (X i) (Y (i+1)) (a i) (a (i+2))
  start : a 0 = T.w.g
  second : a 1 = T.w.g
  finish : a (T.w.last+1) = T.w.g

variable (T : Tree)

theorem record (h : feasible T.w.f T.L T.jobs T.w.g) : Nonempty (Ledger T) := by
  obtain ⟨x,y,a,p,l,r,_,e,c⟩ := h
  let X := fun i => if i < T.w.last then x i else full (T.stock i 1)
  let Y := fun i => if i = 0 then full (T.stock i (-1)) else y (i-1)
  have f : 0 < T.w.last := Nat.succ_pos _
  have take (i : ℕ) (hi : i ≤ T.w.last) :
      ∃ b, T.Assigns i (X i) (Y i) b ∧ (i = 0 ∨ i = T.w.last → b = T.plain i) := by
    rcases eq_or_ne i 0 with rfl|z
    · refine ⟨T.plain 0,?_,fun _ => rfl⟩
      simpa only [X,Y,if_pos f,if_true,p.first,jobs] using T.default_split 0
    rcases hi.eq_or_lt with rfl|u
    · refine ⟨T.plain T.w.last,?_,fun _ => rfl⟩
      simp only [X,Y,lt_self_iff_false,if_false,Walk.last,Nat.add_sub_cancel,p.last,jobs]
      exact T.default_split _
    rcases i with _|i
    · contradiction
    have s : Share (T.stock (i+1) 1) (T.stock (i+1) (-1)) (X (i+1)) (Y (i+1)) := by
      simp only [X,Y,if_pos u,if_neg z,Nat.add_sub_cancel]
      exact p.share i (Nat.lt_of_succ_lt_succ u)
    obtain ⟨b,hb⟩ := T.allocate s
    exact ⟨b,hb,by rintro (d|d) <;> omega⟩
  letI : Nonempty Allocation := ⟨T.plain 0⟩
  choose! b assigned ends using take
  refine ⟨X,Y,a,b,assigned,fun i hi => ends i (by omega) hi,?_,?_,l,r,e⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl|u
    · simp [X,T.reference]
    rw [show X i = x i from if_pos u,(p.counts _ (Nat.le_of_lt_succ u)).1]
    exact (T.built T.refLimited u).tile.rows.symm
  · intro i hi
    simp only [X,Y,if_pos hi,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    exact c i (Nat.le_of_lt_succ hi)

namespace Ledger
variable {T : Tree} (l : Ledger T)

def δ : Grid := fun i => (l.pick i).δ
def s : Grid := fun i => (l.pick i).s
def move (i : ℕ) := T.flow i (l.pick i).gone (l.pick i).came

theorem small : Limited T.w l.δ 1 :=
  ⟨by decide,fun i hi t ht => ((l.uses i hi).slots t ht).unit⟩
theorem limited : Limited T.w l.s T.w.B :=
  ⟨T.w.pos.le,fun i hi t ht => ((l.uses i hi).slots t ht).size⟩

theorem endpoint {i : ℕ} (h : i = 0 ∨ i = T.w.last) :
    l.move i = 0 ∧ l.δ i = (fun _ => 0) ∧ l.s i = T.w.len i := by
  simp [move,δ,s,l.still i h,plain,flow]

theorem totals {i : ℕ} (hi : i ≤ T.w.last) : l.X i + l.Y i =
    T.filled T.w.len i 1 + T.filled T.w.len i (-1) := by
  have a := l.uses i hi
  have v := congrArg₂ (· + ·) a.give a.take
  have m := pref_eq (fun t ht => (a.slots t ht).total)
  rw [pref_plus,pref_plus] at m
  rw [add_add_add_comm,add_add_add_comm
    (_ + _ + (l.pick i).came) (pref _ _),m] at v
  rw [filled_eq,filled_eq]
  apply add_right_cancel (b := (l.pick i).gone+(l.pick i).came)
  exact v.trans (by ac_rfl)

end Ledger
end BDR.Lower.Tree
