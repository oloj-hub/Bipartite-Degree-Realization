import BDR.Lower.WriteCircuit

/-!
# Walks with prescribed meetings

Lines 0 and 2f+1 stand still. Edge i joins lines i and i+1. Step t
runs from time t to time t+1. All walks start and end at height zero.
-/
namespace BDR.Lower

structure Walk where
  f : ℕ
  p : ℕ
  len : ℕ → ℕ → ℤ
  meet : ℕ → ℕ → Bool

def EitherSign (u w : ℤ) := u = w ∨ u = -w

namespace Walk

def last (w : Walk) := 2*w.f+1

structure Valid (w : Walk) : Prop where
  lines : 4 ≤ w.f
  times : 4 ≤ w.p
  bound : ∀ i t, 0 ≤ w.len i t ∧ w.len i t ≤ 3
  first : ∀ t, w.len 0 t = 0
  stop : ∀ t, w.len w.last t = 0

structure Path (w : Walk) (h : ℕ → ℕ → ℤ) : Prop where
  start : ∀ i ≤ w.last, h i 0 = 0
  finish : ∀ i ≤ w.last, h i w.p = 0
  step : ∀ i ≤ w.last, ∀ t < w.p, EitherSign (h i (t+1) - h i t) (w.len i t)
  join : ∀ i < w.last, ∀ t < w.p, w.meet i t = true → h i (t+1) = h (i+1) (t+1)

def Possible (w : Walk) := ∃ h, w.Path h

end Walk

namespace Ticks

def color (z : ℤ) : Trit :=
  ⟨(z%3).toNat,by
                   have := Int.emod_nonneg z (by decide : (3 : ℤ) ≠ 0)
                   have := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 3)
                   omega⟩

def height (x : Trit) : ℤ := if x = 0 then 0 else if x = 1 then -2 else 2

inductive Mode where
  | stay | free | diff

open Mode

def mode : Option Stroke → ℕ → Mode
  | none,_ => free
  | some p,i => if p.moves i then if p.change then diff else free else stay

def accepts (m : Mode) (x y : Trit) : Prop :=
  match m with
  | stay => y = x
  | free => True
  | diff => y ≠ x

instance (m : Mode) (x y : Trit) : Decidable (accepts m x y) := by
  cases m <;> unfold accepts <;> infer_instance

theorem accepts_rule (p : Stroke) (i : ℕ) (x y : Trit) :
    accepts (mode (some p) i) x y ↔ p.rule i x y := by
  simp only [mode,Stroke.rule]
  split
  · cases p.change <;> simp [accepts]
  · rfl

def first : Mode → ℤ
  | stay => 3
  | _ => 1

def rest : Mode → ℤ
  | free => 1
  | _ => 3

def length (m : Mode) (j : ℕ) := if j = 0 then first m else rest m

theorem length_bound (m : Mode) (j : ℕ) : 0 ≤ length m j ∧ length m j ≤ 3 := by
  unfold length
  cases m <;> split <;> decide

theorem decode {m : Mode} {a b c d e : ℤ} (u : EitherSign (b-a) (first m))
    (v : EitherSign (c-b) (rest m)) (w : EitherSign (d-c) (rest m))
    (z : EitherSign (e-d) (rest m)) : accepts m (color a) (color e) := by
  have hold {x y : ℤ} (h : EitherSign (y-x) 3) : color x = color y := by
    unfold EitherSign at h
    apply Fin.ext
    simp only [color]
    omega
  cases m with
  | free => trivial
  | stay => exact (hold z).symm.trans ((hold w).symm.trans ((hold v).symm.trans (hold u).symm))
  | diff =>
    have ne : color b ≠ color a := by
      intro eq
      have := congrArg Fin.val eq
      simp only [EitherSign,first,color] at u this
      omega
    exact fun eq => ne ((hold v).trans ((hold w).trans ((hold z).trans eq)))

def sign (b : Bool) (w : ℤ) := if b then w else -w

set_option maxRecDepth 4000 in
private theorem reach (m : Mode) : ∀ x y : Trit, accepts m x y →
    ∃ a b c d : Bool,
    height x + sign a (first m) + sign b (rest m) + sign c (rest m) + sign d (rest m)
      = height y := by
  cases m <;> decide

/-- Choice of the three intermediate heights is local to one block. -/
theorem encode {m : Mode} {x y : Trit} (h : accepts m x y) :
    ∃ u : ℕ → ℤ, u 0 = height x ∧ u 4 = height y ∧
      ∀ j < 4, EitherSign (u (j+1)-u j) (length m j) := by
  obtain ⟨a,b,c,d,e⟩ := reach m x y h
  let z := height x + sign a (first m)
  let z' := z + sign b (rest m)
  let z'' := z' + sign c (rest m)
  refine ⟨fun j => if j = 0 then height x else if j = 1 then z else
    if j = 2 then z' else if j = 3 then z'' else height y,rfl,rfl,?_⟩
  have sg (t : Bool) (w : ℤ) : EitherSign (sign t w) w := by cases t <;> simp [EitherSign,sign]
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl
  · simpa [z,length] using sg a (first m)
  · simpa [z',length] using sg b (rest m)
  · simpa [z'',length] using sg c (rest m)
  · change EitherSign (height y-z'') (rest m)
    have : height y = z'' + sign d (rest m) := e.symm
    rw [this,add_sub_cancel_left]
    exact sg _ _

end Ticks
end BDR.Lower
