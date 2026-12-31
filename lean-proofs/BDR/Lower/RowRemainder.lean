import BDR.Lower.ReadHalf

/-!
# The remainder left by the probes

All interior offsets are multiples of the new modulus. The offset
at the old end is small enough to include in the error. The fresh
offset remains, once per probe assigned to this path.
-/
namespace BDR.Lower.Plan
open Multiset

variable {p : Plan} {c : Wing} {a : Layout} {o : ℤ}

theorem Included.restore (h : p.Included a) {i : ℕ} (hi : i < p.f) (n : ℕ) :
    Near (p.modulus n) ((a.P i).sum + num (a.P i)*p.lag i) (num (a.P i)*p.R) := by
  have u := num_nn (a.P i)
  have x := (p.probe_near n hi).mul (y := num (a.P i)) (le_of_eq (abs_of_nonneg u))
  rw [mul_add] at x
  have eq : (a.P i).sum = num (a.P i) * p.probe i :=
    (congrArg Multiset.sum (h.probe_copies hi).2).trans (mass_copies u _)
  rwa [eq]

namespace Reading
variable (r : p.Reading c a o)
include r

theorem inner_near :
    Near (p.modulus c.fresh) (c.innerRows a).sum (num (c.innerRows a)*p.R) := by
  apply Near.bag
  intro x hx
  rcases mem_add.mp hx with u|u
  · obtain ⟨i,_,hi,v⟩ := mem_seg u
    exact p.row_near c.fresh r.inc (by have := r.rank.bound; omega) v
  · obtain ⟨i,j,k,v⟩ := mem_seg u
    have l := k.trans r.rank.bound
    rw [r.inc.probe_coord l v]
    exact p.probe_vanish l (r.rank.inside i j k)

theorem old_probes :
    Near (p.modulus c.fresh) (a.P c.old).sum
      (num (a.P c.old)*p.R+2*p.g*p.lag c.old) := by
  have u := r.inc.restore r.rank.old c.fresh
  have v := r.inc.probes r.rank.old
  have w := p.Sp.le.trans (p.lag_range c.old).1
  have z := u.sub (Near.nonneg (mul_nonneg (num_nn _) w) (mul_le_mul_of_nonneg_right v w))
  rwa [add_sub_cancel_right] at z

theorem row_remainder :
    Near (p.modulus c.fresh)
      ((c.body a).1.sum + num (a.P c.fresh)*p.lag c.fresh)
      (p.R^2+2*p.g*p.lag c.old) := by
  have u := (r.inner_near.add r.old_probes).add (r.inc.restore r.rank.fresh c.fresh)
  have v := r.rows
  rw [c.rows r.rank.lt,Wing.farRows,num_add,num_add] at v
  rw [c.rows r.rank.lt,Wing.farRows,sum_add,sum_add,add_assoc _ (a.P c.fresh).sum]
  exact u.mono (by
    linarith only [mul_le_mul_of_nonneg_right v (show 0 ≤ p.R by have := p.Rpos; omega)])

end Reading
end BDR.Lower.Plan
