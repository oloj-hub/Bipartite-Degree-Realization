import BDR.Lower.Switch

/-!
# Elementary operations on a line of trits

A stroke frees an interval of cells or requires each of its cells to
change. The remaining cells hold their values. At the end of a stroke,
adjacent cells in a specified interval must agree.
-/
namespace BDR.Lower

abbrev State := ℕ → Trit

structure Stroke where
  lo : ℕ
  hi : ℕ
  change : Bool
  left : ℕ
  right : ℕ

namespace Stroke

def moves (p : Stroke) (i : ℕ) := p.lo ≤ i ∧ i < p.hi
def joins (p : Stroke) (i : ℕ) := p.left ≤ i ∧ i < p.right

instance (p : Stroke) (i : ℕ) : Decidable (p.moves i) := by unfold moves; infer_instance
instance (p : Stroke) (i : ℕ) : Decidable (p.joins i) := by unfold joins; infer_instance

def rule (p : Stroke) (i : ℕ) (x y : Trit) : Prop :=
  if p.moves i then p.change = true → y ≠ x else y = x

def step (p : Stroke) (s t : State) : Prop :=
  (∀ i, p.rule i (s i) (t i)) ∧ ∀ i, p.joins i → t i = t (i+1)

def Bound (n : ℕ) (p : Stroke) := p.hi ≤ n ∧ p.right < n

end Stroke

def Runs : List Stroke → State → State → Prop
  | [], s,t => s = t
  | p::ps,s,t => ∃ v, p.step s v ∧ Runs ps v t

@[simp] theorem runs_append {ps qs : List Stroke} {s t : State} :
    Runs (ps ++ qs) s t ↔ ∃ v, Runs ps s v ∧ Runs qs v t := by
  induction ps generalizing s with
  | nil => simp [Runs]
  | cons p l ih =>
    simp only [List.cons_append,Runs,ih]
    constructor
    · rintro ⟨v,h,w,e,d⟩
      exact ⟨w,⟨v,h,e⟩,d⟩
    · rintro ⟨w,⟨v,h,e⟩,d⟩
      exact ⟨v,h,w,e,d⟩

@[simp] theorem runs_one {p : Stroke} {s t : State} : Runs [p] s t ↔ p.step s t := by
  simp [Runs]

namespace Stroke

def choose (a : ℕ) (diff : Bool) : Stroke := ⟨a,a+1,diff,0,0⟩
def copy (a b : ℕ) : Stroke := ⟨a+1,b+1,false,a,b⟩
def check (a b : ℕ) : List Stroke := [copy a (b-1), ⟨b-1,b,true,b-1,b⟩]

variable {a b : ℕ} {s t : State}

theorem choose_iff (d : Bool) :
    (choose a d).step s t ↔
      (d = true → t a ≠ s a) ∧ ∀ i, i ≠ a → t i = s i := by
  simp only [step,rule,choose,moves,joins]
  constructor
  · exact fun h => ⟨by simpa using h.1 a,fun i hi => by
      simpa only [if_neg (show ¬(a ≤ i ∧ i < a+1) by omega)] using h.1 i⟩
  · rintro ⟨h,w⟩
    refine ⟨fun i => ?_,fun i _ => by omega⟩
    split
    · simpa [show i = a by omega] using h
    · exact w _ (by omega)

theorem choose_ok {d : Bool} {z : Trit} (h : d = true → z ≠ s a) :
    ∃ t, (choose a d).step s t ∧ t a = z :=
  ⟨Function.update s a z,(choose_iff _).mpr
   ⟨by simpa using h,fun _ hi => Function.update_of_ne hi _ _⟩,Function.update_self _ _ _⟩

theorem copy_iff (_h : a ≤ b) :
    (copy a b).step s t ↔
      (∀ i, a ≤ i → i ≤ b → t i = s a) ∧ ∀ i, i ≤ a ∨ b < i → t i = s i := by
  simp only [step,rule,copy,moves,joins]
  constructor
  · rintro ⟨w,r⟩
    have f (i) (hi : i ≤ a ∨ b < i) : t i = s i := by
      simpa only [if_neg (show ¬(a+1 ≤ i ∧ i < b+1) by omega)] using w i
    refine ⟨?_,f⟩
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => exact fun _ => f a (Or.inl le_rfl)
    | succ i hi ih => exact fun _ => (r i (by omega)).symm.trans (ih (by omega))
  · rintro ⟨p,q⟩
    refine ⟨fun i => ?_,fun i _ => (p i (by omega) (by omega)).trans
      (p (i+1) (by omega) (by omega)).symm⟩
    split
    · simp
    · exact q i (by omega)

theorem copy_ok (s : State) (h : a ≤ b) : ∃ t, (copy a b).step s t := by
  refine ⟨fun i => if a ≤ i ∧ i ≤ b then s a else s i, (copy_iff h).mpr ⟨?_,?_⟩⟩
  · intro i u v
    simp [u,v]
  · intro i hi
    split
    · rw [show i = a by omega]
    · rfl

theorem check_out (h : a+2 ≤ b) (r : Runs (check a b) s t) :
    s a ≠ s b ∧ ∀ i, i ≤ a ∨ b ≤ i → t i = s i := by
  obtain ⟨w,c,d⟩ := r
  obtain ⟨x,y⟩ := (copy_iff (by omega : a ≤ b-1)).mp c
  rw [runs_one] at d
  have m : t (b-1) = t b := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ b)] using d.2 (b-1)
      (by simp [joins]; omega)
  have ne := d.1 (b-1)
  simp [rule,moves,show b-1 < b by omega] at ne
  have e (i) (hi : i ≤ a ∨ b ≤ i) : t i = s i := by
    have z := d.1 i
    simp only [rule,moves,if_neg (show ¬(b-1 ≤ i ∧ i < b) by omega)] at z
    exact z.trans (y i (by omega))
  rw [m, x _ (by omega) le_rfl,e b (by omega)] at ne
  exact ⟨Ne.symm ne,e⟩

theorem check_ok (h : a+2 ≤ b) (ne : s a ≠ s b) : ∃ t, Runs (check a b) s t := by
  obtain ⟨w,c⟩ := copy_ok s (show a ≤ b-1 by omega)
  obtain ⟨x,y⟩ := (copy_iff (by omega : a ≤ b-1)).mp c
  let t := Function.update w (b-1) (s b)
  have l : t (b-1) = s b := Function.update_self _ _ _
  have u : t b = s b := (Function.update_of_ne (by omega : b ≠ b-1) _ _).trans (y _ (by omega))
  refine ⟨t,w,c,runs_one.mpr ⟨?_,?_⟩⟩
  · intro i
    simp only [rule,moves]
    split
    · rw [show i = b-1 by omega,l,x _ (by omega) le_rfl]
      exact fun _ => Ne.symm ne
    · exact Function.update_of_ne (by omega) _ _
  · intro i hi
    simp only [joins] at hi
    rw [show i+1 = b by omega,show i = b-1 by omega,l,u]

end Stroke
end BDR.Lower
