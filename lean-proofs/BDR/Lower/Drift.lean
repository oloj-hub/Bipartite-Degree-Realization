import BDR.Lower.Ledger

/-!
# The change in a line sum

For any prefix of the slots, measure their displacement from a point z.
We use the origin of the tree when studying a whole line. Later, at a
cut, we take z to be the coordinate of the cut.
-/
namespace BDR.Lower.Tree.Ledger
open Multiset
variable {T : Tree} (l : Ledger T)

def drift (i k : ℕ) (z : ℤ) :=
  pref k (fun t => l.δ i t * (T.center i t - z))

def extra (i k : ℕ) :=
  pref k (T.change l.δ l.s i) - pref k (pay T.w T.w.len i)

/-- The net increase on the outgoing face, relative to the reference. -/
def diff (i : ℕ) :=
  l.move i + mass T.w (T.distance l.δ) i + mass T.w (T.change l.δ l.s) i -
    mass T.w (pay T.w T.w.len) i

variable {i k : ℕ}

theorem slot_count (h : i ≤ T.w.last) (hk : k ≤ T.w.p) :
    num (pref k (l.pick i).u) = num (pref k (T.slot T.w.len i 1)) + pref k (l.δ i) ∧
    num (pref k (l.pick i).v) = num (pref k (T.slot T.w.len i (-1))) - pref k (l.δ i) := by
  have p (t) (ht : t < k) : num ((l.pick i).u t) = num (T.slot T.w.len i 1 t) + l.δ i t :=
    by rw [slot,num_one]; exact ((l.uses i h).slots t (ht.trans_le hk)).count
  have q (t) (ht : t < k) : num ((l.pick i).v t) = num (T.slot T.w.len i (-1) t) - l.δ i t := by
    have v := congrArg num ((l.uses i h).slots t (ht.trans_le hk)).total
    rw [num_add,num_add,p t ht] at v
    omega
  simp only [num_pref,pref_eq p,pref_eq q,pref_plus,pref_sub,true_and]

theorem slot_sum (h : i ≤ T.w.last) (hk : k ≤ T.w.p) (z : ℤ) :
    (pref k (l.pick i).u).sum = (pref k (T.slot T.w.len i 1)).sum +
        (l.drift i k z + z*pref k (l.δ i) + l.extra i k) ∧
    (pref k (l.pick i).v).sum = (pref k (T.slot T.w.len i (-1))).sum -
        (l.drift i k z + z*pref k (l.δ i) + l.extra i k) := by
  have p (t) (ht : t < k) : ((l.pick i).u t).sum = (T.slot T.w.len i 1 t).sum +
      (l.δ i t * (T.center i t - z) + z*l.δ i t +
        (T.change l.δ l.s i t - pay T.w T.w.len i t)) := by
    rw [((l.uses i h).slots t (ht.trans_le hk)).value,slot,sum_singleton]
    unfold change tagged pay δ s
    ring
  have q (t) (ht : t < k) : ((l.pick i).v t).sum = (T.slot T.w.len i (-1) t).sum -
      (l.δ i t * (T.center i t - z) + z*l.δ i t +
        (T.change l.δ l.s i t - pay T.w T.w.len i t)) := by
    have v := congrArg Multiset.sum ((l.uses i h).slots t (ht.trans_le hk)).total
    rw [sum_add,sum_add,p t ht] at v
    omega
  simp only [mass_pref,pref_eq p,pref_eq q,pref_plus,pref_sub,pref_mul,drift,extra,true_and]

theorem count_eq (hi : i ≤ T.w.last) :
    num (l.pick i).gone = num (l.pick i).came + mass T.w l.δ i := by
  have e := congrArg num (l.uses i hi).give
  simp only [num_add,l.numbers i hi,filled_eq,(l.slot_count hi le_rfl).1] at e
  unfold mass
  omega

theorem x_sum (hi : i ≤ T.w.last) :
    (l.X i).sum = (T.filled T.w.len i 1).sum + l.diff i := by
  have e := congrArg Multiset.sum (l.uses i hi).give
  rw [sum_add,sum_add,sum_add,(l.slot_sum hi le_rfl (T.origin i T.d)).1] at e
  rw [filled_eq,sum_add,diff,move,flow,l.count_eq hi]
  unfold drift extra at e
  unfold mass distance
  linarith only [e]

theorem y_sum (hi : i ≤ T.w.last) :
    (l.Y i).sum = (T.filled T.w.len i (-1)).sum - l.diff i := by
  have e := congrArg Multiset.sum (l.totals hi)
  rw [sum_add,sum_add,l.x_sum hi] at e
  omega

theorem y_count (hi : i ≤ T.w.last) :
    num (l.Y i) = num (T.filled T.w.len i (-1)) := by
  have e := congrArg num (l.totals hi)
  rw [num_add,num_add,l.numbers i hi] at e
  omega

theorem diff_zero : l.diff 0 = 0 := by
  obtain ⟨a,b,c⟩ := l.endpoint (.inl rfl)
  unfold diff mass distance change tagged pay
  simp only [a,b,c,zero_mul,pref_empty,zero_add,sub_self]

end BDR.Lower.Tree.Ledger
