import BDR.Lower.Trial

/-!
# Every pair splits

At a fixed time the high parts are nonincreasing along the chain.
Both endpoints are zero. Now move the cut one leaf at a time. The
center of each leaf is strictly before the new cut, so any excess or
missing occurrence would change the high part.
-/
namespace BDR.Lower.Tree
namespace Ledger

variable {T : Tree} (l : Ledger T) {i k : ℕ}

theorem high_step (hi : i < T.w.last) (hk : k ≤ T.w.p) :
    l.high (i+1) k ≤ l.high i k := by
  by_contra! h
  have v := l.trial hi hk
  have b := l.remainder_bound hi hk
  have d := dvd_sub (l.high_unit (i+1) k) (l.high_unit i k)
  have z := small_multiple d (by rw [abs_of_pos (sub_pos.mpr h)]; omega)
  omega

theorem high_mono {j : ℕ} (h : i ≤ j) (hj : j ≤ T.w.last) (hk : k ≤ T.w.p) :
    l.high j k ≤ l.high i k := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (l.high_step hj hk).trans (ih (by omega))

theorem high_zero (hi : i ≤ T.w.last) (hk : k ≤ T.w.p) : l.high i k = 0 := by
  have a : l.high 0 k = 0 := by
    simp only [high,past_zero,drift,(l.endpoint (.inl rfl)).2.1,zero_mul,pref_empty,add_zero]
  have e := (l.endpoint (.inr rfl)).2.1
  have b : l.high T.w.last k = 0 := by
    have u := l.decoded.2 1 le_rfl
    rw [(axis_eq _ _).2,past_two] at u
    unfold mass distance at u
    simp only [e,zero_mul,pref_empty,add_zero] at u
    unfold high drift mass distance
    simp only [u,e,zero_mul,pref_empty,add_zero]
  exact le_antisymm ((l.high_mono (Nat.zero_le _) hi hk).trans_eq a)
    (b.symm.trans_le (l.high_mono hi le_rfl hk))

theorem drift_zero (hi : i ≤ T.w.last) (hk : k ≤ T.w.p) :
    l.drift i k (T.reach T.d k) = 0 := by
  have h := l.high_zero hi (Nat.zero_le _)
  simp only [high,drift,pref_zero,add_zero] at h
  have p := l.high_zero hi hk
  rwa [high,h,zero_add] at p

theorem split (hi : i ≤ T.w.last) (hk : k < T.w.p) : l.δ i k = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have e := l.drift_zero hi (show k+1 ≤ T.w.p from hk)
    unfold drift at e
    rw [pref_step,pref_zeros (fun j hj => by rw [ih j hj (hj.trans hk),zero_mul]),zero_add] at e
    exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr (T.reach_gap hi k).ne)

theorem signed : SignedSteps T.w l.s :=
  fun _ hi k hk => ((l.uses _ hi).slots k hk).step (l.split hi hk)

theorem paid_prefix (hi : i ≤ T.w.last) (hk : k ≤ T.w.p) :
    pref k (T.change l.δ l.s i) = pref k (pay T.w l.s i) := by
  apply pref_eq
  intro t ht
  rw [change,tagged,l.split hi (ht.trans_le hk),zero_mul,zero_add]

theorem paid_past (hi : i ≤ T.w.last+1) :
    past (mass T.w (T.change l.δ l.s)) i = past (mass T.w (pay T.w l.s)) i :=
  past_eq (fun _ h => l.paid_prefix (by omega) le_rfl)

theorem compare (hi : i < T.w.last) (hk : k ≤ T.w.p) :
    -T.w.g ≤ expected T.w l.s i k := by
  have e := l.trial hi hk
  rw [l.high_zero hi.le hk,l.high_zero hi hk,sub_self,zero_add,remainder,
    pref_zeros (f := l.δ i) (fun _ h => l.split hi.le (h.trans_le hk)),zero_mul,add_zero,
    gap_eq,entering_eq,l.paid_past (by omega),l.paid_past (by omega),
    l.paid_prefix hi.le hk,l.paid_prefix hi hk] at e
  rw [expected,gap_eq,entering_eq]
  simp only [Nat.succ_eq_add_one] at e
  omega

end Ledger

theorem backward (T : Tree) (h : feasible T.w.f T.L T.jobs T.w.g) : T.w.Possible := by
  obtain ⟨l⟩ := T.record h
  exact recover_signs T.ok l.signed l.decoded.1 (fun _ hi _ ht => l.compare hi ht)

end BDR.Lower.Tree
