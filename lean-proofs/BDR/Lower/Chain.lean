import BDR.Lower.Middle
import BDR.Lower.FormulaWalk

/-!
# A chain of squares

There are 2f+1 edges. Even edges run on A, odd edges on B. In edge i
the axes are lines i and i+1 in this order. Thus the first axis of an
odd square is a column axis. The two appearances of a line share a
stock of free occurrences. The pinned occurrences are private.
-/
namespace BDR.Lower
open Multiset

/-- Pins first, then transferable coordinates. -/
abbrev Stock := Bag × Bag
abbrev Job := Stock × Stock
def full (p : Stock) := p.1+p.2
def shiftStock (w : ℤ) (p : Stock) : Stock := (shift w p.1,shift w p.2)

@[simp] theorem full_zero : full 0 = 0 := by simp [full]
@[simp] theorem full_add (p q : Stock) : full (p+q) = full p + full q := by
  simp only [full,Prod.fst_add,Prod.snd_add]; ac_rfl
@[simp] theorem full_shift (w : ℤ) (p : Stock) : full (shiftStock w p) = shift w (full p) :=
  (shift_add _ _ _).symm

def Share (p q : Stock) (x y : Bag) :=
  ∃ u v, u+v = p.2+q.2 ∧ x = p.1+u ∧ y = q.1+v

namespace Share
variable {p q r t : Stock} {x y u v : Bag} {w : ℤ}

theorem refl (p q : Stock) : Share p q (full p) (full q) := ⟨_,_,rfl,rfl,rfl⟩

theorem symm (h : Share p q x y) : Share q p y x := by
  obtain ⟨a,b,e,f,g⟩ := h
  exact ⟨b,a,by rw [add_comm,e,add_comm],g,f⟩

theorem total (h : Share p q x y) : x+y = full p + full q := by
  obtain ⟨a,b,e,rfl,rfl⟩ := h
  unfold full
  rw [add_add_add_comm, e,add_add_add_comm]

theorem left (h : Share p q x y) : x ≤ full p + full q :=
  (le_add_right _ _).trans_eq h.total

theorem right (h : Share p q x y) : y ≤ full p + full q :=
  (le_add_left _ _).trans_eq h.total

theorem add (h : Share p q x y) (k : Share r t u v) :
    Share (p+r) (q+t) (x+u) (y+v) := by
  obtain ⟨a,b,e,rfl,rfl⟩ := h
  obtain ⟨c,d,l,rfl,rfl⟩ := k
  exact ⟨a+c,b+d,by rw [add_add_add_comm,e,l,add_add_add_comm]; rfl,
    add_add_add_comm _ _ _ _,add_add_add_comm _ _ _ _⟩

theorem shifted (h : Share p q x y) (w : ℤ) :
    Share (shiftStock w p) (shiftStock w q) (shift w x) (shift w y) := by
  obtain ⟨a,b,e,rfl,rfl⟩ := h
  exact ⟨shift w a,shift w b,by rw [← shift_add,e,shift_add]; rfl,
    shift_add _ _ _,shift_add _ _ _⟩

theorem split (h : Share (p+r) (q+t) x y) :
    ∃ a b c d, Share p q a b ∧ Share r t c d ∧ x = a+c ∧ y = b+d := by
  obtain ⟨a,b,e,rfl,rfl⟩ := h
  simp only [Prod.snd_add] at e
  rw [add_add_add_comm] at e
  obtain ⟨u,v,u',v',hu,hv,rfl,rfl⟩ := divide e
  exact ⟨p.1+u,q.1+u',r.1+v,t.1+v',⟨u,u',hu,rfl,rfl⟩,⟨v,v',hv,rfl,rfl⟩,
    add_add_add_comm _ _ _ _,add_add_add_comm _ _ _ _⟩

theorem unshift (h : Share (shiftStock w p) (shiftStock w q) x y) :
    ∃ a b, Share p q a b ∧ x = shift w a ∧ y = shift w b := by
  obtain ⟨a,b,e,rfl,rfl⟩ := h
  change a+b = shift w p.2 + shift w q.2 at e
  rw [← shift_add] at e
  obtain ⟨u,v,g,rfl,rfl⟩ := divideMap e
  exact ⟨p.1+u,q.1+v,⟨_,_,g,rfl,rfl⟩,(shift_add _ _ _).symm,(shift_add _ _ _).symm⟩

end Share

def UnitBag (g : ℤ) (x : Bag) := ∀ z ∈ x, g ∣ z

structure Regular (g w h P : ℤ) (s : Job) : Prop where
  tile : Tile (full s.1) (full s.2) w h
  xUnit : UnitBag g (full s.1)
  yUnit : UnitBag g (full s.2)
  xPins : num s.1.1 ≤ P
  yPins : num s.2.1 ≤ P

/-- The end condition says that the two totals pooled across both
matrices agree. It makes no assertion about their individual totals. -/
structure Chain (f : ℕ) (g L P : ℤ) (J : ℕ → Job) : Prop where
  many : 4 ≤ f
  size : 1 ≤ L
  positive : 1 ≤ g
  small : g ≤ L
  unit : g ∣ L
  cost : 0 ≤ P
  edge : ∀ i ≤ 2*f, Regular g L L P (J i)
  balance : ∃ a : ℕ → ℤ, a 0 = 0 ∧ a 1 = 0 ∧ a (2*f+1) + a (2*f+2) = 0 ∧
    ∀ i ≤ 2*f, a (i+2) = a i + defect (full (J i).1) (full (J i).2)

/-- Split just the free occurrences of each shared line. -/
structure Deal (f : ℕ) (L : ℤ) (J : ℕ → Job) (x y : ℕ → Bag) : Prop where
  first : x 0 = full (J 0).1
  last : y (2*f) = full (J (2*f)).2
  share : ∀ i < 2*f, Share (J (i+1)).1 (J i).2 (x (i+1)) (y i)
  counts : ∀ i ≤ 2*f, num (x i) = L ∧ num (y i) = L

/-- The slack leaving square i enters square i+2. The slack at both
ends of a matrix is the permitted shortfall d. -/
def feasible (f : ℕ) (L : ℤ) (J : ℕ → Job) (d : ℤ) : Prop :=
  ∃ (x y : ℕ → Bag) (a : ℕ → ℤ), Deal f L J x y ∧
    a 0 = d ∧ a 1 = d ∧ a (2*f+1) = d ∧ a (2*f+2) = d ∧
    ∀ i ≤ 2*f, Pass (x i) (y i) (a i) (a (i+2))

end BDR.Lower
