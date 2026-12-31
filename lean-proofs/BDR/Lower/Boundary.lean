import BDR.Lower.Deck

/-!
# The cut immediately after a given number of leaves
-/
namespace BDR.Lower.Tree
open Multiset

def midpoint : ℕ → ℕ
  | 0 => 0
  | s+1 => 2^s

def through (k : ℕ) (f : Fill) : Fill :=
  fun s t => if t + midpoint s < k then f s t else 0

variable (T : Tree)

def reach (s k : ℕ) :=
  if k = 0 then 0 else T.loc 0 s (k-1) + T.width 0

theorem reach_unit (s k : ℕ) : T.H ∣ T.reach s k := by
  unfold reach
  split
  · exact dvd_zero _
  · exact dvd_add (T.loc_unit _ _ _) (T.width_unit _)

theorem reach_gap {i : ℕ} (hi : i ≤ T.w.last) (k : ℕ) :
    T.center i k < T.reach T.d (k+1) := by
  have b := abs_le.mp (T.bias_bound hi)
  have l := T.Λbig
  have g := T.Hpos
  have := T.w.big
  simp only [center,reach,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,add_lt_add_iff_left,
    spot,half,q_zero,tail_zero,width,span_zero]
  linarith only [mul_pos (show 0 < T.H by omega) (show 0 < T.Λ+T.bias i by omega)]

theorem reach_left {s k : ℕ} (h : k ≤ 2^s) : T.reach (s+1) k = T.reach s k := by
  unfold reach
  split
  · rfl
  · rw [T.loc_left _ (by omega : k-1 < 2^s)]

theorem reach_right {s k : ℕ} (h : 2^s < k) (u : k ≤ 2^(s+1)) :
    T.reach (s+1) k = T.after (s+1) + T.reach s (k-2^s) := by
  rw [pow_succ] at u
  unfold reach
  rw [if_neg (by omega : k ≠ 0),if_neg (by omega : k-2^s ≠ 0),
    show k-1 = 2^s+(k-2^s-1) by omega,T.loc_right 0 (by omega : k-2^s-1 < 2^s),
    Nat.zero_add]
  ring

theorem through_sub (s t k : ℕ) (f : Fill) : T.deck s t (through k f) ≤ T.deck s t f :=
  T.deck_le _ _ (fun _ _ => by unfold through; split; exact le_rfl; exact zero_le _)

theorem through_before (s : ℕ) {t k : ℕ} (f : Fill) (u : k ≤ t) :
    T.deck s t (through k f) = 0 := by
  induction s generalizing t with
  | zero => simp [through,show ¬t + midpoint 0 < k by omega]
  | succ s ih =>
    rw [deck_step,ih u,ih (u.trans (Nat.le_add_right t (2^s)))]
    simp [through,show ¬t + midpoint (s+1) < k by omega]

theorem through_after (s : ℕ) {t k : ℕ} (f : Fill) (u : t + 2^s ≤ k) :
    T.deck s t (through k f) = T.deck s t f := by
  induction s generalizing t with
  | zero => simp [through,midpoint,show t < k by simp at u; omega]
  | succ s ih =>
    rw [pow_succ] at u
    have p : 0 < 2^s := by positivity
    rw [deck_step,deck_step,ih (by omega : t+2^s ≤ k),ih (by omega : t+2^s+2^s ≤ k)]
    simp [through,midpoint,show t+2^s < k by omega]

theorem through_leaf (k : ℕ) (hk : k ≤ T.w.p) (u : ℕ → Bag) :
    T.deck T.d 0 (through k (fun r j => if r = 0 then u j else 0)) =
      pref k (fun j => shift (T.loc 0 T.d j) (u j)) := by
  have e : through k (fun r j => if r = 0 then u j else 0) =
      fun r j => if r = 0 then (if j < k then u j else 0) else 0 := by
    funext r j
    cases r <;> simp [through,midpoint]
  rw [e,deck_leaf,← T.depth]
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hk
  rw [hl,pref_cat]
  have v : pref l (fun i => shift (T.loc 0 T.d (k+i))
      (if 0+(k+i)<k then u (0+(k+i)) else 0)) = 0 :=
    pref_zeros (fun i _ => by simp)
  rw [v,add_zero]
  exact pref_eq (fun i hi => by simp [hi])

theorem through_add (s t k : ℕ) (f g : Fill) :
    T.deck s t (through k (fun r j => f r j + g r j)) =
      T.deck s t (through k f) + T.deck s t (through k g) := by
  rw [← T.deck_add]
  congr 1
  funext r j
  unfold through
  split <;> simp

end BDR.Lower.Tree
