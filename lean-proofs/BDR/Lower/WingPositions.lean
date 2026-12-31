import BDR.Lower.ColumnRemainder

/-!
# Locating the two bounding cuts

Both reference heights at an end lie between low and top+g. The
terminal horizontal positions belong to the middle group. At the
initial cut we only need closeness to some horizontal coordinate,
which also covers the start of path B.
-/
namespace BDR.Lower.Plan

def Band (p : Plan) (i : ℕ) (y : ℤ) := p.low i ≤ y ∧ y ≤ p.top i+p.g

structure Model (p : Plan) (c : Wing) (z : Layout) (o : ℤ) : Prop where
  y₀ : p.Band c.old (yAt (c.start z))
  y₁ : p.Band c.fresh (yAt (c.stop z))
  x₀ : ∃ i ≤ p.f, p.left i ≤ xAt o (c.start z) ∧ xAt o (c.start z) ≤ p.right i
  x₁ : p.left c.edge ≤ xAt o (c.stop z) ∧ xAt o (c.stop z) ≤ p.right c.edge

variable (p : Plan)

theorem band (i : ℕ) : p.Band i (p.top i) ∧ p.Band i (p.low i) ∧
    p.Band i (p.top i+p.g) ∧ p.Band i (p.bottom i) := by
  unfold Band low top
  have := p.sizes
  have := p.gp
  omega

theorem base_band : p.Band 0 0 := by simpa only [bottom_zero] using (p.band 0).2.2.2

theorem lr (i : ℕ) : p.left i ≤ p.right i := le_add_of_nonneg_right p.coarse.2.1.le

namespace Ranked
variable {p : Plan} {c : Wing} (e : p.Ranked c)
include e

theorem modelA : p.Model c p.A₀ 0 := by
  have i := e.lt.trans e.bound
  have j := e.bound
  have u := p.a_turn i.le
  have v := p.a_after j
  constructor <;> simp only [Wing.start,Wing.stop,Wing.old,Wing.fresh,Wing.edge] <;> split
  · rw [v.2]; exact (p.band _).2.2.1
  · rw [u.2]; exact (p.band _).1
  · rw [u.2]; exact (p.band _).1
  · rw [v.2]; exact (p.band _).2.2.1
  · rw [v.1]; exact ⟨_,j,le_rfl,p.lr _⟩
  · rw [u.1]; exact ⟨_,i.le,le_rfl,p.lr _⟩
  · rw [u.1]; exact ⟨le_rfl,p.lr _⟩
  · rw [v.1]; exact ⟨le_rfl,p.lr _⟩

theorem modelB : p.Model c p.B₀ p.start := by
  have i := e.lt.trans e.bound
  have j := e.bound
  have v := p.b_before j
  have w : p.low c.lo ≤ yAt (p.B₀.turn c.lo) ∧
      yAt (p.B₀.turn c.lo) ≤ p.top c.lo+p.g := by
    rcases Nat.eq_zero_or_pos c.lo with l|l
    · rw [l,show p.B₀.turn 0 = 0 from p.initialB _,show yAt 0 = 0 from num_zero]
      exact p.base_band
    · rw [(p.b_turn l i.le).2]
      exact (p.band _).2.1
  constructor <;> simp only [Wing.start,Wing.stop,Wing.old,Wing.fresh,Wing.edge] <;> split
  · rw [v.2]; exact (p.band _).2.2.2
  · exact w
  · exact w
  · rw [v.2]; exact (p.band _).2.2.2
  · rw [v.1]; exact ⟨_,j,p.lr _,le_rfl⟩
  · rcases Nat.eq_zero_or_pos c.lo with l|l
    · rw [l,show p.B₀.turn 0 = 0 from p.initialB _,
        show xAt p.start 0 = p.left 1 by simp [xAt,Plan.start]]
      exact ⟨1,by have := p.many; omega,le_rfl,p.lr _⟩
    · rw [(p.b_turn l i.le).1]; exact ⟨_,i.le,p.lr _,le_rfl⟩
  · rename_i d
    have k := e.pos
    rw [Wing.fresh,if_pos d] at k
    rw [(p.b_turn k i.le).1]
    exact ⟨p.lr _,le_rfl⟩
  · rw [v.1]; exact ⟨p.lr _,le_rfl⟩

end Ranked
end BDR.Lower.Plan
