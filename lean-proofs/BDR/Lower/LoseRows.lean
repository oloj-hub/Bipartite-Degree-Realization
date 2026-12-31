import BDR.Lower.LoseColumns

/-!
# How many rows can remain?

Except for the probes at the fresh end, every row has to cross
almost the entire fresh gap. The inherited end can supply only
a bounded number of entries per column.
-/
namespace BDR.Lower.Plan
open Multiset

namespace Reading
variable {p : Plan} {c : Wing} {a : Layout} {o : ℤ} (r : p.Reading c a o)
include r

theorem inner_range {x : ℤ} (hx : x ∈ c.innerRows a) :
    p.left (c.lo+1) ≤ x ∧ x ≤ p.right c.hi := by
  rcases mem_add.mp hx with u|u
  · obtain ⟨j,hj,k,v⟩ := mem_seg u
    have e := r.inc.row_range (i := j) (by have := r.rank.bound; omega) v
    exact ⟨(p.left_mono hj).trans e.1,e.2.trans (p.right_mono (by omega))⟩
  · obtain ⟨j,hj,k,v⟩ := mem_seg u
    rw [r.inc.probe_coord (k.trans r.rank.bound) v]
    have l := p.left_mono hj
    have h := p.left_mono (i := j+1) (j := c.hi) k
    have m := p.probe_at j
    rw [right] at m ⊢
    have := p.coarse
    omega

theorem distance {x : ℤ} (hx : x ∈ c.farRows a) :
    p.K c.fresh-2*p.W ≤ c.η*(xAt o (c.stop a)-x) := by
  have v := r.stop_x
  have i := p.left_mono (i := c.lo+1) (j := c.hi) r.rank.lt
  have w : p.left c.hi ≤ p.right c.hi := le_add_of_nonneg_right p.coarse.2.1.le
  have l : x ≤ p.right c.hi ∨ x = p.probe c.old := (mem_add.mp hx).elim
    (fun e => .inl (r.inner_range e).2) (fun e => .inr (r.inc.probe_coord r.rank.old e))
  have u : p.left (c.lo+1) ≤ x ∨ x = p.probe c.old := (mem_add.mp hx).elim
    (fun e => .inl (r.inner_range e).1) (fun e => .inr (r.inc.probe_coord r.rank.old e))
  have h := p.probe_at c.old
  simp only [Wing.η,Wing.edge,Wing.old,Wing.fresh] at v h l u ⊢
  split
  · rename_i e
    rw [if_pos e] at v h u
    have := p.left_next c.lo
    omega
  · rename_i e
    rw [if_neg e] at v h l
    have := p.left_next c.hi
    omega

theorem probe_distance {x : ℤ} (hx : x ∈ a.P c.fresh) :
    -(2*p.W) ≤ c.η*(xAt o (c.stop a)-x) := by
  have h := p.probe_at c.fresh
  rw [r.inc.probe_coord r.rank.fresh hx]
  have v := r.stop_x
  simp only [Wing.η,Wing.edge,Wing.fresh] at v h ⊢
  cases k : c.back <;> simp only [k,Bool.false_eq_true,if_false,if_true] at h v ⊢ <;> omega

theorem required :
    (num (c.body a).1-2*p.W)*p.K c.fresh - 2*p.W*num (c.body a).1 ≤
      c.debit (xAt o (c.stop a)) (c.body a).1 := by
  have t := c.debit_ge (r := c.farRows a) (fun _ e => r.distance e)
  have u := c.debit_ge (r := a.P c.fresh) (fun _ e => r.probe_distance e)
  have w : num (a.P c.fresh) ≤ 2*p.W := by
    have := r.inc.probes r.rank.fresh
    have := p.coarse
    omega
  rw [c.rows r.rank.lt,Wing.debit_add,num_add]
  linarith only [t,u,mul_le_mul_of_nonneg_right w (p.K_pos c.fresh).le]

theorem few_rows (lost : num (a.Y c.fresh) ≤ p.R^2) :
    num (c.body a).1 ≤ 200*(p.C*p.W) := by
  have m := (r.required.trans r.available)
  have w : 0 ≤ p.W := by have := p.wp; omega
  have q := p.K_pos c.fresh
  have u := r.few_other lost
  have a₁ := mul_le_mul_of_nonneg_right u (num_nn (c.body a).1)
  have b₁ := mul_le_mul_of_nonneg_right (p.W_K c.fresh) (num_nn (c.body a).1)
  have d := mul_le_mul_of_nonneg_right (p.Kcmp c.fresh c.old) w
  have l := mul_le_mul_of_nonneg_right p.cw q.le
  have g := mul_le_mul_of_nonneg_right p.wp q.le
  apply le_of_mul_le_mul_right _ q
  linarith only [m,a₁,b₁,d,l,g,p.large_K c.fresh,q]

end Reading
end BDR.Lower.Plan
