import BDR.Lower.CoordinateBounds

/-!
# Reading a half from its inherited end

A wing comprises Y lo through Y hi, both included. The left wing
is read forward, the right one backward. In both cases the old end
is inherited from the parent and the fresh end borders the middle
group. The sign η changes when we reverse the order.
-/
namespace BDR.Lower

structure Wing where
  lo : ℕ
  hi : ℕ
  back : Bool

namespace Wing
variable (c : Wing)
def old := if c.back then c.hi else c.lo
def fresh := if c.back then c.lo else c.hi
def edge := if c.back then c.lo else c.hi+1
def η : ℤ := if c.back then -1 else 1
def start (a : Layout) := if c.back then a.before (c.hi+1) else a.turn c.lo
def stop (a : Layout) := if c.back then a.turn c.lo else a.before (c.hi+1)
def body (a : Layout) := a.block c.lo (c.hi+1)
def mid (x : ℕ → Bag) := seg (c.lo+1) c.hi x
def innerRows (a : Layout) := seg (c.lo+1) (c.hi+1) a.X + c.mid a.P
def farRows (a : Layout) := c.innerRows a + a.P c.old
def otherCols (a : Layout) := c.mid a.Y + a.Y c.fresh

theorem sign : c.η = 1 ∨ c.η = -1 := by unfold η; split <;> simp

theorem order : (c.old = c.lo ∧ c.fresh = c.hi) ∨
    (c.old = c.hi ∧ c.fresh = c.lo) := by
  simp only [old,fresh]; split <;> simp

theorem decomp (h : c.lo < c.hi) (x : ℕ → Bag) :
    seg c.lo (c.hi+1) x = x c.old + (c.mid x + x c.fresh) := by
  rw [seg_head x (Nat.lt_succ_of_lt h),seg_tail x h]
  unfold mid
  rcases c.order with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v]
  ac_rfl

theorem rows (h : c.lo < c.hi) (a : Layout) :
    (c.body a).1 = c.farRows a + a.P c.fresh := by
  simp only [body,Groups.block,c.decomp h a.P,farRows,innerRows]
  ac_rfl

theorem cols (h : c.lo < c.hi) (a : Layout) :
    (c.body a).2 = a.Y c.old + c.otherCols a := c.decomp h _

theorem y_change (h : c.lo < c.hi) (a : Layout) :
    c.η * (yAt (c.stop a)-yAt (c.start a)) = num (c.body a).1 := by
  have u := a.y_block (i := c.lo) (j := c.hi+1) (by omega)
  unfold η stop start body
  split <;> simp only [u] <;> ring

theorem x_change (h : c.lo < c.hi) (a : Layout) (o : ℤ) :
    c.η * (xAt o (c.stop a)-xAt o (c.start a)) = num (c.body a).2 := by
  have u := a.x_block o (i := c.lo) (j := c.hi+1) (by omega)
  unfold η stop start body
  split <;> simp only [u] <;> ring

end Wing

namespace Plan

structure Ranked (p : Plan) (c : Wing) : Prop where
  lt : c.lo < c.hi
  bound : c.hi < p.f
  pos : 0 < c.fresh
  drop : endRank p.d c.fresh < endRank p.d c.old
  inside : ∀ i, c.lo < i → i < c.hi → endRank p.d i < endRank p.d c.fresh

namespace Ranked
variable {p : Plan} {c : Wing} (h : p.Ranked c)
include h

theorem old : c.old < p.f := by have := c.order; have := h.lt; have := h.bound; omega
theorem fresh : c.fresh < p.f := by have := c.order; have := h.lt; have := h.bound; omega
theorem edge : c.edge ≤ p.f := by
  have := h.lt
  have := h.bound
  unfold Wing.edge
  split <;> omega

theorem limits {i : ℕ} (hi : c.lo < i) (hj : i ≤ c.hi) : 0 < i ∧ i < p.f :=
  ⟨by omega,hj.trans_lt h.bound⟩

theorem lag_small : 100000000*p.g*p.lag c.old ≤ p.lag c.fresh :=
  (mul_le_mul_of_nonneg_right p.Zbig.2 (p.Sp.le.trans (p.lag_range c.old).1)).trans
    (p.lag_drop h.drop)

end Ranked
end Plan
end BDR.Lower
