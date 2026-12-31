import BDR.Lower.Boundary

/-! # Computing all boundary defects by induction on the tree -/
namespace BDR.Lower.Tree

structure Prepared (x y : Bag) (w a b : ℤ) : Prop where
  tile : Tile x y w w
  val : b = a + defect x y

theorem Prepared.join {x y u v : Bag} {w l a b c : ℤ} (p : Prepared x y w a b)
    (q : Prepared u v l b c) :
    Prepared (x + shift w u) (y + shift w v) (w+l) a c :=
  ⟨p.tile.join q.tile,by rw [p.tile.defect_add,q.val,p.val,add_assoc]⟩

/-- Only a leaf advances the clock. -/
def Ready (T : Tree) (x y : Fill) (a : ℕ → ℤ) :=
  ∀ s t, t+2^s ≤ T.w.p →
    Prepared (x s t) (y s t) (T.side s) (a t) (if s = 0 then a (t+1) else a t) ∧
    Middle (x s t) (T.side s) ∧ Middle (y s t) (T.side s)

namespace Ready

variable {T : Tree} {x y : Fill} {a : ℕ → ℤ} {s t k : ℕ}

theorem middle (h : T.Ready x y a) (b : t+2^(s+1) ≤ T.w.p) :
    Prepared (x (s+1) t) (y (s+1) t) (T.side (s+1)) (a (t+2^s)) (a (t+2^s)) := by
  have p := (h (s+1) t b).1
  have e := p.val
  rw [if_neg (by omega : s+1 ≠ 0)] at e
  exact ⟨p.tile,by omega⟩

theorem entire (h : T.Ready x y a) (b : t+2^s ≤ T.w.p) :
    Prepared (T.deck s t x) (T.deck s t y) (T.width s) (a t) (a (t+2^s)) := by
  induction s generalizing t with
  | zero => simpa using (h 0 t b).1
  | succ s ih =>
    have m := h.middle b
    rw [pow_succ] at b
    have l := ih (t := t) (by omega)
    have r := ih (t := t+2^s) (by omega)
    rw [T.deck_step,T.deck_step,T.after_eq,T.before_next,T.width_step,
      show t+2^(s+1) = t+2^s+2^s by rw [pow_succ]; omega]
    exact (l.join m).join r

theorem play (h : T.Ready x y a) (nn : ∀ j ≤ T.w.p, 0 ≤ a j) (b : t+2^s ≤ T.w.p) :
    Pass (T.deck s t x) (T.deck s t y) (a t) (a (t+2^s)) := by
  have one (r j) (hj : j+2^r ≤ T.w.p) (v w : ℕ) (hv : v ≤ T.w.p) (hw : w ≤ T.w.p)
      (p : Prepared (x r j) (y r j) (T.side r) (a v) (a w)) :
      Pass (x r j) (y r j) (a v) (a w) :=
    Middle.pass (by rw [p.tile.cols]; exact (h _ _ hj).2.1)
      (by rw [p.tile.rows]; exact (h _ _ hj).2.2) (nn v hv) (nn w hw) p.val
  induction s generalizing t with
  | zero =>
    rw [deck_zero,deck_zero]
    apply one _ _ b t _ (by omega) b
    simpa using (h 0 t b).1
  | succ s ih =>
    have m := h.middle b
    have b₁ : t+2^s ≤ T.w.p := by rw [pow_succ] at b; omega
    have b₂ : t+2^s+2^s ≤ T.w.p := by rw [pow_succ] at b; omega
    have l := (h.entire b₁).tile
    have v := one _ _ b _ _ b₁ b₁ m
    rw [T.deck_step,T.deck_step,T.after_eq,T.before_next,
      show t+2^(s+1) = t+2^s+2^s by rw [pow_succ]; omega]
    exact (l.join m.tile).glue (h.entire b₂).tile (l.glue m.tile (ih b₁) v) (ih b₂)

theorem cut (h : T.Ready x y a) (b : t+2^s ≤ T.w.p) (l : t ≤ k) (r : k ≤ t+2^s) :
    Prepared (T.deck s t (through k x)) (T.deck s t (through k y))
      (T.reach s (k-t)) (a t) (a k) := by
  induction s generalizing t with
  | zero =>
    rcases l.eq_or_lt with e|e
    · subst k
      rw [T.through_before _ _ le_rfl,T.through_before _ _ le_rfl,Nat.sub_self,
        show T.reach 0 0 = 0 by simp [reach]]
      exact ⟨Tile.nil,by simp⟩
    have eq : k = t+2^0 := by simp at r; omega
    rw [T.through_after _ _ eq.ge,T.through_after _ _ eq.ge,eq,
      show t+2^0-t = 1 by simp,show T.reach 0 1 = T.width 0 by simp [reach,loc]]
    exact h.entire b
  | succ s ih =>
    have b₁ : t+2^s ≤ T.w.p := by rw [pow_succ] at b; omega
    have b₂ : t+2^s+2^s ≤ T.w.p := by rw [pow_succ] at b; omega
    rw [T.deck_step,T.deck_step]
    rcases le_or_gt k (t+2^s) with d|d
    · rw [T.through_before _ _ d,T.through_before _ _ d,T.reach_left (by omega : k-t ≤ 2^s)]
      simpa only [through,midpoint,if_neg (not_lt.mpr d),shift_nil,add_zero] using
        ih b₁ l d
    · have u : k-t ≤ 2^(s+1) := Nat.sub_le_iff_le_add'.mpr r
      rw [T.through_after _ _ d.le,T.through_after _ _ d.le,
        T.reach_right (by omega : 2^s < k-t) u,T.after_eq,T.before_next,Nat.sub_sub]
      have p := ((h.entire b₁).join (h.middle b)).join
        (ih b₂ d.le (by rw [pow_succ] at r; omega))
      simpa only [through,midpoint,if_pos d] using p

end Ready
end BDR.Lower.Tree
