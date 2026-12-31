import BDR.Lower.Traverse

/-!
# Placing the steps of an edge in the squares

For line i the sign σ is 1 on its outgoing edge and -1 on its incoming
edge. Hence σ times the parity of i gives the sign of the matrix in both
cases. The step slot is free. Its translation is debited from a pin in
the same tile. The first line also supplies the change in the allowance.
-/
namespace BDR.Lower.Tree
open Multiset
variable (T : Tree)

def debit (i : ℕ) (σ : ℤ) (r t : ℕ) :=
  if r = 0 then (if σ = 1 then adjust T.w i t else 0) - T.tag i t else 0

def send (s : Grid) (i : ℕ) (σ : ℤ) (r t : ℕ) :=
  if r = 0 then T.tag i t + σ * pay T.w s i t else 0

def slot (s : Grid) (i : ℕ) (σ : ℤ) (t : ℕ) : Bag :=
  {T.center i t + T.tag i t + σ * pay T.w s i t}

def pins (i : ℕ) (σ : ℤ) : Fill := fun r t =>
  {T.pinAt i (σ*eps i) r + T.debit i σ r t} +
    if r = 0 then 0 else {T.spot i r}

def fixed (i : ℕ) (σ : ℤ) : Fill := fun r t =>
  T.pins i σ r t + T.markers i (σ*eps i) r

def place (s : Grid) (i : ℕ) (σ : ℤ) : Fill := fun r t =>
  T.face i (σ*eps i) r (T.debit i σ r t) (T.send s i σ r t)

def stockPins (i : ℕ) (σ : ℤ) := T.deck T.d 0 (T.pins i σ)
def stockMarks (i : ℕ) (σ : ℤ) := T.deck T.d 0 (fun r _ => T.markers i (σ*eps i) r)
def stock (i : ℕ) (σ : ℤ) : Stock :=
  (T.stockPins i σ,T.stockMarks i σ + pref T.w.p (T.slot T.w.len i σ))

def jobs (e : ℕ) : Job := (T.stock e 1,T.stock (e+1) (-1))
def P := 4*(T.w.p : ℤ)

/-- The coordinates after giving the lines the signs s. -/
def filled (s : Grid) (i : ℕ) (σ : ℤ) := T.deck T.d 0 (T.place s i σ)

theorem place_eq (s : Grid) (i : ℕ) (σ : ℤ) :
    T.place s i σ = fun r t => T.fixed i σ r t +
      if r = 0 then ({T.spot i 0 + T.send s i σ 0 t} : Bag) else 0 := by
  funext r t
  cases r
  · simp only [place,face,fixed,pins,if_true,add_zero]
  · simp only [place,face,fixed,pins,send,Nat.succ_ne_zero,if_false,add_zero]
    ac_rfl

theorem root_slot (s : Grid) (i : ℕ) (σ : ℤ) (t : ℕ) :
    shift (T.loc 0 T.d t) {T.spot i 0 + T.send s i σ 0 t} = T.slot s i σ t := by
  simp [slot,send,center,add_assoc]

theorem filled_eq (s : Grid) (i : ℕ) (σ : ℤ) :
    T.filled s i σ = T.stockPins i σ + T.stockMarks i σ + pref T.w.p (T.slot s i σ) := by
  rw [filled,place_eq,T.deck_add,T.deck_leaf,← T.depth]
  unfold fixed
  rw [T.deck_add]
  simp only [Nat.zero_add,T.root_slot]
  rfl

theorem cut_eq (s : Grid) (i : ℕ) (σ : ℤ) {k : ℕ} (hk : k ≤ T.w.p) :
    T.deck T.d 0 (through k (T.place s i σ)) =
      T.deck T.d 0 (through k (T.fixed i σ)) + pref k (T.slot s i σ) := by
  rw [place_eq,T.through_add,T.through_leaf _ hk]
  simp only [T.root_slot]

theorem cut_le (i : ℕ) (σ : ℤ) (k : ℕ) :
    T.deck T.d 0 (through k (T.fixed i σ)) ≤ T.stockPins i σ + T.stockMarks i σ := by
  apply (T.through_sub _ _ _ _).trans_eq
  unfold fixed
  rw [T.deck_add]; rfl

theorem reference (i : ℕ) (σ : ℤ) : full (T.stock i σ) = T.filled T.w.len i σ := by
  rw [filled_eq,full,stock]
  exact (add_assoc _ _ _).symm

theorem debit_small {i : ℕ} (hi : i ≤ T.w.last) (σ : ℤ) (r t : ℕ) :
    |T.debit i σ r t| ≤ T.H := by
  have u := abs_le.mp (T.tag_bound hi t)
  have v := abs_le.mp ((adjust_le T.w i t).trans T.low_bound)
  have := T.edit_small
  have := T.edit_pos
  rw [abs_le]
  unfold debit
  split_ifs <;> omega

theorem send_small {s : Grid} (h : Limited T.w s T.w.B) {i : ℕ} (hi : i ≤ T.w.last)
    {σ : ℤ} (u : |σ| = 1) (r : ℕ) {t : ℕ} (ht : t < T.w.p) :
    |T.send s i σ r t| ≤ T.H := by
  have a : |σ * pay T.w s i t| ≤ T.edit := by
    rw [abs_mul,u,one_mul]
    exact T.pay_bound h hi ht
  have := abs_le.mp a
  have := abs_le.mp (T.tag_bound hi t)
  have := T.edit_small
  have := T.edit_pos
  rw [abs_le]
  unfold send
  split <;> omega

theorem ready {s : Grid} (h : Limited T.w s T.w.B) {i : ℕ} (hi : i < T.w.last) :
    T.Ready (T.place s i 1) (T.place s (i+1) (-1)) (expected T.w s i) := by
  intro r t bound
  have ht : t < T.w.p := by have : 0 < (2:ℕ)^r := by positivity
                            omega
  have m := T.edited_face hi.le (u := eps i) (eps_abs i) r (T.debit_small hi.le 1 r t)
    (T.send_small h hi.le (by decide : |(1:ℤ)| = 1) r ht)
  have n := T.edited_face (show i+1 ≤ T.w.last from hi) (u := eps i) (eps_abs i) r
    (T.debit_small hi (-1) r t) (T.send_small h hi (by decide : |(-1:ℤ)| = 1) r ht)
  simp only [place,one_mul,eps_next,neg_mul_neg]
  refine ⟨⟨⟨T.face_num _ _ _ _ _,T.face_num _ _ _ _ _,m.inside,n.inside⟩,?_⟩,m,n⟩
  rw [T.face_defect]
  by_cases e : r = 0
  · simp [e,debit,send,expected_step]
    ring
  · simp [e,debit,send]

theorem pins_le (i : ℕ) (σ : ℤ) : num (T.stockPins i σ) ≤ T.P := by
  have h (r t) : num (T.pins i σ r t) ≤ 2 := by
    rw [pins,num_add,num_one]
    split <;> simp
  have e := T.deck_pin_bound T.d 0 _ h
  unfold stockPins P
  rw [T.depth,Nat.cast_pow,Nat.cast_ofNat]
  omega

end BDR.Lower.Tree
