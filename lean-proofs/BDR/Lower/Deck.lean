import BDR.Lower.Filling

/-!
# Enumerating a tree by levels

At level r there are 2^(s-r) nodes. The flat enumeration is useful
for generating the instance. For the proofs we use the decomposition
into two subtrees and a middle tile.
-/
namespace BDR.Lower
open Multiset

@[simp] theorem shift_nil (a : ℤ) : shift a 0 = 0 := by simp [shift]
@[simp] theorem shift_one (a x : ℤ) : shift a {x} = {a+x} := by simp [shift]

theorem shift_shift (a b : ℤ) (x : Bag) :
    shift a (shift b x) = shift (a+b) x := by simp [shift,map_map,add_assoc]

theorem shift_pref (a : ℤ) (n : ℕ) (f : ℕ → Bag) :
    shift a (pref n f) = pref n (fun i => shift a (f i)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pref_step,pref_step,shift_add,ih]

theorem shift_le (a : ℤ) {x y : Bag} (h : x ≤ y) : shift a x ≤ shift a y := map_le_map h

namespace Tree

abbrev Fill := ℕ → ℕ → Bag

variable (T : Tree)

def layer (s t : ℕ) (f : Fill) (r : ℕ) :=
  pref (2^(s-r)) fun j =>
    shift (T.loc r (s-r) j + T.before r) (f r (t+2^r*j))

def deck (s t : ℕ) (f : Fill) := pref (s+1) (T.layer s t f)

theorem top (s t : ℕ) (f : Fill) : T.layer s t f s = shift (T.before s) (f s t) := by
  simp [layer,loc,pref]

@[simp] theorem deck_zero (t : ℕ) (f : Fill) : T.deck 0 t f = f 0 t := by
  rw [deck,pref_step,pref_zero,zero_add,top,before_zero,shift_zero]

theorem layer_step (s t : ℕ) (f : Fill) (r : ℕ) (h : r < s+1) :
    T.layer (s+1) t f r = T.layer s t f r +
      shift (T.after (s+1)) (T.layer s (t+2^s) f r) := by
  unfold layer
  rw [show s+1-r = s-r+1 by omega,pow_succ,mul_two,pref_cat,shift_pref]
  apply congrArg₂ (· + ·)
  · apply pref_eq
    intro j hj
    rw [T.loc_left r hj]
  · apply pref_eq
    intro j hj
    rw [T.loc_right r hj,shift_shift,show r+(s-r)+1 = s+1 by omega,
      mul_add,← pow_add,Nat.add_sub_of_le (show r ≤ s by omega),← add_assoc]
    congr 1
    ring

theorem deck_step (s t : ℕ) (f : Fill) :
    T.deck (s+1) t f = T.deck s t f + shift (T.width s) (f (s+1) t) +
      shift (T.after (s+1)) (T.deck s (t+2^s) f) := by
  unfold deck
  rw [pref_step,T.top,T.before_next,pref_eq (T.layer_step s t f),
    pref_plus,← shift_pref]
  ac_rfl

theorem deck_add (s t : ℕ) (f g : Fill) :
    T.deck s t (fun r j => f r j + g r j) = T.deck s t f + T.deck s t g := by
  unfold deck layer
  simp only [shift_add,pref_plus]

theorem deck_le (s t : ℕ) {f g : Fill} (h : ∀ r j, f r j ≤ g r j) :
    T.deck s t f ≤ T.deck s t g := by
  induction s generalizing t with
  | zero => simp only [deck_zero]; exact h _ _
  | succ s ih =>
    rw [deck_step,deck_step]
    exact add_le_add (add_le_add (ih t) (shift_le _ (h _ _))) (shift_le _ (ih _))

theorem deck_leaf (s t : ℕ) (u : ℕ → Bag) :
    T.deck s t (fun r j => if r = 0 then u j else 0) =
      pref (2^s) (fun k => shift (T.loc 0 s k) (u (t+k))) := by
  rw [deck,pref_head]
  have z : pref s (fun i => T.layer s t (fun r j => if r = 0 then u j else 0) (i+1)) = 0 :=
    pref_zeros (fun _ _ => by simp [layer])
  rw [z,zero_add]
  simp [layer]

theorem deck_pin_bound (s t : ℕ) (f : Fill) (h : ∀ r j, num (f r j) ≤ 2) :
    num (T.deck s t f) ≤ 4*(2:ℤ)^s - 2 := by
  induction s generalizing t with
  | zero => simpa using h 0 t
  | succ s ih =>
    rw [deck_step,num_add,num_add,num_shift,num_shift,pow_succ]
    linarith [ih t,ih (t+2^s),h (s+1) t]

end Tree
end BDR.Lower
