import BDR.Rows
import BDR.SweepDefs

/-!
# Public path edges in the expanded graph

A contact has one endpoint in an even row and one in an odd row.
On either side the order by row and then time agrees exactly with the
given endpoint order. Thus consecutive endpoints satisfy the local
edge condition used in the sweep.
-/

namespace BDR.Layout

variable {E : Type}

/-- The endpoint on the X path. -/
def xEnd (r : E → ℕ) (e : E) : E × Bool := (e, decide (r e % 2 ≠ 0))

/-- The endpoint on the Y path. -/
def yEnd (r : E → ℕ) (e : E) : E × Bool := (e, decide (r e % 2 = 0))

theorem row_xEnd (r : E → ℕ) (e : E) : row r (xEnd r e) = xr r e := by
  by_cases he : r e % 2 = 0 <;> simp [row, xEnd, xr, he]

theorem row_yEnd (r : E → ℕ) (e : E) : row r (yEnd r e) = yr r e := by
  simp [row, yEnd, yr]

theorem xEnd_even (r : E → ℕ) (e : E) : row r (xEnd r e) % 2 = 0 := by
  rw [row_xEnd]
  unfold xr
  split <;> omega

theorem yEnd_odd (r : E → ℕ) (e : E) : row r (yEnd r e) % 2 = 1 := by
  rw [row_yEnd]
  unfold yr
  split <;> omega

/-- Adjacency in the order given by ranks, which need not be consecutive integers. -/
def Next (x : E → ℕ) (a b : E) : Prop :=
  x a < x b ∧ ∀ c, x a < x c → x c < x b → False

/-- Each contact is an edge. The other edges are the two public paths. -/
def expanded (x y r : E → ℕ) : SimpleGraph (E × Bool) :=
  SimpleGraph.fromRel fun v w =>
    v.1 = w.1 ∨
    (row r v % 2 = 0 ∧ row r w % 2 = 0 ∧ Next x v.1 w.1) ∨
    (row r v % 2 = 1 ∧ row r w % 2 = 1 ∧ Next y v.1 w.1)

variable {x y r time : E → ℕ} {tag : E → Bool}

theorem even_row_eq (v : E × Bool) (hv : row r v % 2 = 0) :
    row r v = xr r v.1 := by
  rcases v with ⟨e, b⟩
  cases b <;> simp only [row, Bool.false_eq_true, ↓reduceIte, xr] at hv ⊢ <;>
    split <;> omega

theorem odd_row_eq (v : E × Bool) (hv : row r v % 2 = 1) :
    row r v = yr r v.1 := by
  rcases v with ⟨e, b⟩
  cases b <;> simp only [row, Bool.false_eq_true, ↓reduceIte, yr] at hv ⊢ <;>
    split <;> omega

/-- Work on either parity using its endpoint order x and row function p. -/
private theorem consecutive_of_next {p : E → ℕ} {side : ℕ}
    (inj : Function.Injective x)
    (rows : ∀ v : E × Bool, row r v % 2 = side → row r v = p v.1)
    (mono : ∀ a b, x a < x b → p a ≤ p b)
    (tie : ∀ a b, p a = p b → x a < x b → time a < time b)
    (gap : ∀ a b, x a < x b → (∀ c, x a < x c → x c < x b → False) → p b ≤ p a + 4)
    {v w : E × Bool} (hv : row r v % 2 = side) (hw : row r w % 2 = side)
    (h : Next x v.1 w.1) : Consecutive r time v w := by
  have order (a b : E × Bool) (ha : row r a % 2 = side) (hb : row r b % 2 = side) :
      Before r time a b ↔ x a.1 < x b.1 := by
    rw [Before, rows a ha, rows b hb]
    constructor
    · intro hab
      rcases lt_trichotomy (x a.1) (x b.1) with hlt | heq | hgt
      · exact hlt
      · rw [inj heq] at hab
        omega
      · have hrow := mono _ _ hgt
        have htime := tie _ _ (show p b.1 = p a.1 by omega) hgt
        omega
    · intro hlt
      rcases (mono _ _ hlt).lt_or_eq with hrow | hrow
      · exact .inl hrow
      · exact .inr ⟨hrow, tie _ _ hrow hlt⟩
  refine ⟨hv.trans hw.symm, ?_, (order v w hv hw).mpr h.1, ?_⟩
  · rw [rows v hv, rows w hw]
    exact gap _ _ h.1 h.2
  · intro z hz hvz hzw
    have hz' := hz.trans hv
    exact h.2 z.1 ((order v z hv hz').mp hvz) ((order z w hz' hw).mp hzw)

/-- All edges in the expanded graph obey the hypotheses of the sweep. -/
theorem expanded_local (ord : Ordered x y tag) (h : Rows x y tag r) (t : Times x y r time)
    (dx : ∀ a b, x a < x b → (∀ c, x a < x c → x c < x b → False) →
      xr r b ≤ xr r a + 4)
    (dy : ∀ a b, y a < y b → (∀ c, y a < y c → y c < y b → False) →
      yr r b ≤ yr r a + 4) :
    LocalEdges r time (expanded x y r) := by
  intro v w hadj
  rw [expanded, SimpleGraph.fromRel_adj] at hadj
  rcases hadj.2 with (he | ⟨hv, hw, hn⟩ | ⟨hv, hw, hn⟩) | (he | ⟨hw, hv, hn⟩ | ⟨hw, hv, hn⟩)
  · exact .inl he
  · exact .inr (.inl (consecutive_of_next ord.injX even_row_eq h.monoX t.monoX dx hv hw hn))
  · exact .inr (.inl (consecutive_of_next ord.injY odd_row_eq h.monoY t.monoY dy hv hw hn))
  · exact .inl he.symm
  · exact .inr (.inr (consecutive_of_next ord.injX even_row_eq h.monoX t.monoX dx hw hv hn))
  · exact .inr (.inr (consecutive_of_next ord.injY odd_row_eq h.monoY t.monoY dy hw hv hn))

end BDR.Layout
