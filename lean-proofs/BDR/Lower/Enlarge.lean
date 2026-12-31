import BDR.Lower.RemoveFrame

/-!
# The two tables of degrees

A different deduction at the second column anchor serves as a label.
In a square containing the first row anchor and the second column
anchor the required charge would be -1. This also works with empty
pin sets and needs no assumption about a special tall column.
-/
namespace BDR.Lower
open Multiset

structure Boards where
  p : Pool
  ra : ℤ
  ca : ℤ
  rb : ℤ
  cb : ℤ
  g : ℤ

namespace Boards

def T (w : Boards) := 10+w.ra+w.ca+w.rb+w.cb+w.g
def M (w : Boards) := 100*w.T^2
def Q (w : Boards) := w.M^5 + 1

def A (w : Boards) : Tip := ⟨w.ca, w.p.red, w.M⟩
def B (w : Boards) : Tip := ⟨w.cb, w.p.charge + 1, w.M^2⟩
def C (w : Boards) : Tip := ⟨w.ra, 0, w.M^3⟩
def D (w : Boards) : Tip := ⟨w.rb, w.p.key, w.M^4⟩

def U (w : Boards) := axis w.Q w.T w.p.key 1 w.A w.B w.p.row
def V (w : Boards) := axis w.Q w.T w.p.key (-1) w.C w.D w.p.col
def output (w : Boards) := degrees w.Q w.U w.V

structure Valid (w : Boards) : Prop where
  pos : 0 ≤ w.ra ∧ 0 ≤ w.ca ∧ 0 ≤ w.rb ∧ 0 ≤ w.cb
  pins : w.p.charge+1 < w.g
  rows : num w.p.row.all = w.ra+w.rb
  cols : num w.p.col.all = w.ca+w.cb
  row : ∀ x ∈ w.p.row.all, (0 ≤ x ∧ x ≤ w.ca+w.cb) ∧ w.g ∣ x
  col : ∀ x ∈ w.p.col.all, (0 ≤ x ∧ x ≤ w.ra+w.rb) ∧ w.g ∣ x
  bal : w.p.row.all.sum = w.p.col.all.sum

/-- A choice for all unprescribed occurrences. -/
def accepts (w : Boards) (P : Bag → Bag → Prop) : Prop :=
  ∃ r c s d : Bag, r+s = w.p.row.f ∧ c+d = w.p.col.f ∧
    num (w.p.row.a+r) = w.ra ∧ num (w.p.col.a+c) = w.ca ∧
    num (w.p.row.b+s) = w.rb ∧ num (w.p.col.b+d) = w.cb ∧
    P (w.p.row.a+r) (w.p.col.a+c) ∧ P (w.p.row.b+s) (w.p.col.b+d)

def slack (g : ℤ) (r c : Bag) : Prop :=
  r.sum = c.sum ∧ CutBound g r c

variable {w : Boards}

namespace Valid

theorem sizes (h : w.Valid) :
    10 ≤ w.T ∧ w.g < w.T ∧ w.ra+w.rb+2 ≤ w.T ∧ w.ca+w.cb+2 ≤ w.T ∧ w.p.key < w.T := by
  have := h.pos
  have := h.pins
  have := w.p.charge_nn
  have := w.p.red_le
  unfold T Pool.key
  omega

theorem good (h : w.Valid) {n x : ℤ} (hn : 0 ≤ n ∧ n < w.T) (hx : 0 ≤ x ∧ x < w.T)
    (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 4) :
    Tip.Good w.Q w.T ⟨n,x,w.M^i⟩ := by
  have ht := h.sizes.1
  have big : 11*w.T ≤ w.M := by
    unfold M
    nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ w.T by omega)]
  have hm : 1 ≤ w.M := by omega
  have ub : w.M^i ≤ w.M^4 := pow_le_pow_right₀ hm hi'
  have lb : w.M ≤ w.M^i := by simpa using pow_le_pow_right₀ hm hi
  refine ⟨hn.1, hn.2, hx.1, hx.2, by dsimp; omega, ?_⟩
  have one : 1 ≤ w.M^4 := by omega
  have mid := mul_le_mul_of_nonneg_left one (by omega : 0 ≤ 10*w.T)
  change w.T * w.M^i + _ ≤ w.M^5+1
  linarith [mul_le_mul_of_nonneg_left ub (by omega : 0 ≤ w.T),
    mul_le_mul_of_nonneg_right big (by omega : 0 ≤ w.M^4)]

theorem tips (h : w.Valid) :
    w.A.Good w.Q w.T ∧ w.B.Good w.Q w.T ∧ w.C.Good w.Q w.T ∧ w.D.Good w.Q w.T := by
  have := h.pos
  have := h.sizes
  have := w.p.key_pos
  have := w.p.red_nn
  have := w.p.red_le
  have := h.pins
  refine ⟨?_,h.good (by omega) (by omega) 2 (by decide) (by decide),
    h.good (by omega) (by omega) 3 (by decide) (by decide),
    h.good (by omega) (by omega) 4 (by decide) (by decide)⟩
  simpa only [pow_one, A] using h.good (n := w.ca) (x := w.p.red) (by omega)
    (by omega) 1 (by decide) (by decide)

theorem room (h : w.Valid) :
    num w.p.row.all + 2 ≤ w.T ∧ num w.p.col.all + 2 ≤ w.T := by
  rw [h.rows,h.cols]
  exact ⟨h.sizes.2.2.1,h.sizes.2.2.2.1⟩

theorem rbound (h : w.Valid) :
    ∀ x ∈ w.p.row.code w.T w.p.key 1, 1 ≤ x ∧ x ≤ 4*w.T := by
  apply Batch.range w.p.key_pos h.sizes.2.2.2.2 (Or.inl rfl)
  intro x hx
  have := (h.row x hx).1
  have := h.sizes
  omega

theorem cbound (h : w.Valid) :
    ∀ x ∈ w.p.col.code w.T w.p.key (-1), 1 ≤ x ∧ x ≤ 4*w.T := by
  apply Batch.range w.p.key_pos h.sizes.2.2.2.2 (Or.inr rfl)
  intro x hx
  have := (h.col x hx).1
  have := h.sizes
  omega

end Valid

private theorem axis_info {Q T k s : ℤ} {a b : Tip} {p : Batch}
    (ha : a.Good Q T) (hb : b.Good Q T)
    (hn : num p.all ≤ T) (bound : ∀ x ∈ p.code T k s, 1 ≤ x ∧ x ≤ 4*T) :
    let u := axis Q T k s a b p
    num u = 2*Q ∧
    u.sum = 2*(2*Q-1)+T*(2*T+a.target+b.target+num p.all)+p.all.sum+s*p.fee k-a.fee-b.fee ∧
    (∀ x ∈ u, 1 ≤ x ∧ x ≤ Q) ∧ copies Q 1 ≤ u := by
  have hT := ha.Tpos
  have hQ := ha.capacity
  have hp := Piece.padroom ha hn
  have hp' : 0 ≤ 2*Q-2*(1+T)-num p.all := by omega
  dsimp only [axis]
  refine ⟨?_,?_,?_,?_⟩
  · simp only [num_add, Tip.num_top _ _ hT.le, Batch.num_code, num_copies hp']
    ring
  · simp only [sum_add, Tip.sum_top _ _ hT.le, Batch.sum_code, mass_copies hp']
    ring
  · intro x hx
    simp only [mem_add] at hx
    rcases hx with ((hx|hx)|hx)|hx
    · have := ha.bounds hx
      have := ha.size
      omega
    · have := hb.bounds hx
      have := hb.size
      omega
    · have := bound x hx
      omega
    · have := eq_of_mem_replicate hx
      omega
  · apply le_trans _ (le_add_left _ _)
    exact (replicate_le_replicate _).mpr (by omega)

theorem Valid.info (h : w.Valid) :
    num w.U = 2*w.Q ∧ num w.V = 2*w.Q ∧ w.U.sum = w.V.sum ∧
    (∀ x ∈ w.U, 1 ≤ x ∧ x ≤ w.Q) ∧ (∀ x ∈ w.V, 1 ≤ x ∧ x ≤ w.Q) ∧
    copies w.Q 1 ≤ w.V := by
  obtain ⟨ha,hb,hc,hd⟩ := h.tips
  have := h.room
  obtain ⟨u,us,bu,_⟩ := axis_info ha hb (by omega) h.rbound
  obtain ⟨v,vs,bv,pad⟩ := axis_info hc hd (by omega) h.cbound
  refine ⟨u,v,?_,bu,bv,pad⟩
  unfold U V
  rw [us,vs,h.rows,h.cols,h.bal]
  simp only [A,B,C,D]
  have e := w.p.total
  have f : w.p.key = w.p.red + 1 := rfl
  linarith

end Boards
end BDR.Lower
