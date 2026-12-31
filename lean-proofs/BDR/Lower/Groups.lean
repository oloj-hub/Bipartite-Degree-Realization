import BDR.Lower.WriteGaps

/-!
# The order of the groups

X i consists of rows. Y i contains columns and a small set of rows
called probes. For a cut just before X i use 'before i'. For the cut
between X i and Y i use 'turn i'. After Y i we reach 'before (i+1)'.
-/
namespace BDR.Lower
open Multiset

structure Groups (α : Type) where
  X : ℕ → α
  P : ℕ → α
  Y : ℕ → α

abbrev Supply := Groups Stock
abbrev Layout := Groups Bag
abbrev Selection := Bag × Bag

namespace Groups
variable {α : Type} [AddCommMonoid α] (a : Groups α)

def rows (n : ℕ) := pref n a.X + pref n a.P
def cols (n : ℕ) := pref n a.Y
def before (n : ℕ) := (a.rows n,a.cols n)
def turn (n : ℕ) := (a.rows n + a.X n,a.cols n)

@[simp] theorem before_zero : a.before 0 = 0 := by simp [before,rows,cols]
theorem rows_step (n : ℕ) : a.rows (n+1) = a.rows n + a.X n + a.P n := by
  rw [rows,rows,pref_step,pref_step]; ac_rfl
theorem cols_step (n : ℕ) : a.cols (n+1) = a.cols n + a.Y n := pref_step _ _
theorem turn_eq (n : ℕ) : a.turn n = a.before n + (a.X n,0) := by
  simp only [before,turn,Prod.mk_add_mk,add_zero]
theorem next (n : ℕ) : a.before (n+1) = a.turn n + (a.P n,a.Y n) := by
  rw [before,rows_step,cols_step]
  rfl

def useAll (p : Supply) : Layout :=
  ⟨fun i => full (p.X i),fun i => full (p.P i),fun i => full (p.Y i)⟩

end Groups

theorem pref_fst {α β : Type} [AddCommMonoid α] [AddCommMonoid β] (n : ℕ)
    (f : ℕ → α × β) : (pref n f).1 = pref n (fun i => (f i).1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pref_step,pref_step,Prod.fst_add,ih]

theorem pref_snd {α β : Type} [AddCommMonoid α] [AddCommMonoid β] (n : ℕ)
    (f : ℕ → α × β) : (pref n f).2 = pref n (fun i => (f i).2) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pref_step,pref_step,Prod.snd_add,ih]

theorem full_pref (n : ℕ) (p : ℕ → Stock) : full (pref n p) = pref n (fun i => full (p i)) := by
  simp only [full,pref_fst,pref_snd,pref_plus]

theorem Groups.rows_all (p : Supply) (n : ℕ) : full (p.rows n) = p.useAll.rows n := by
  rw [rows,full_add,full_pref,full_pref]; rfl
theorem Groups.cols_all (p : Supply) (n : ℕ) : full (p.cols n) = p.useAll.cols n := full_pref _ _

variable {n : ℕ}

theorem Share.pref_all {p q : ℕ → Stock} {x y : ℕ → Bag}
    (h : ∀ i < n, Share (p i) (q i) (x i) (y i)) :
    Share (pref n p) (pref n q) (pref n x) (pref n y) := by
  induction n with
  | zero => exact ⟨0,0,by simp,by simp,by simp⟩
  | succ n ih =>
    simp only [pref_step]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

theorem Share.separate {p q : ℕ → Stock} {x y : Bag}
    (h : Share (pref n p) (pref n q) x y) :
    ∃ a b : ℕ → Bag, (∀ i < n, Share (p i) (q i) (a i) (b i)) ∧
      x = pref n a ∧ y = pref n b := by
  obtain ⟨u,v,e,rfl,rfl⟩ := h
  rw [pref_snd,pref_snd,← pref_plus] at e
  obtain ⟨a,b,k,rfl,rfl⟩ := divide_pref e
  refine ⟨fun j => (p j).1+a j,fun j => (q j).1+b j,
    fun i hi => ⟨_,_,k i hi,rfl,rfl⟩,?_,?_⟩ <;> rw [pref_fst,pref_plus]

structure Allot (n : ℕ) (p q : Supply) (a b : Layout) : Prop where
  X : ∀ i < n, Share (p.X i) (q.X i) (a.X i) (b.X i)
  P : ∀ i < n, Share (p.P i) (q.P i) (a.P i) (b.P i)
  Y : ∀ i < n, Share (p.Y i) (q.Y i) (a.Y i) (b.Y i)

namespace Allot
variable {p q : Supply} {a b : Layout}

theorem rows (h : Allot n p q a b) {i : ℕ} (hi : i ≤ n) :
    Share (p.rows i) (q.rows i) (a.rows i) (b.rows i) :=
  (Share.pref_all (fun j hj => h.X j (hj.trans_le hi))).add
    (Share.pref_all (fun j hj => h.P j (hj.trans_le hi)))

theorem cols (h : Allot n p q a b) {i : ℕ} (hi : i ≤ n) :
    Share (p.cols i) (q.cols i) (a.cols i) (b.cols i) :=
  Share.pref_all (fun j hj => h.Y j (hj.trans_le hi))

theorem from_shares {x y s t : Bag} (r : Share (p.rows n) (q.rows n) x y)
    (c : Share (p.cols n) (q.cols n) s t) :
    ∃ a b : Layout, Allot n p q a b ∧
      a.rows n = x ∧ b.rows n = y ∧ a.cols n = s ∧ b.cols n = t := by
  obtain ⟨l,k,u,v,d,e,rfl,rfl⟩ := r.split
  obtain ⟨A,B,z,rfl,rfl⟩ := d.separate
  obtain ⟨C,D,w,rfl,rfl⟩ := e.separate
  obtain ⟨F,G,j,rfl,rfl⟩ := c.separate
  exact ⟨⟨A,C,F⟩,⟨B,D,G⟩,⟨z,w,j⟩,rfl,rfl,rfl,rfl⟩

end Allot
end BDR.Lower
