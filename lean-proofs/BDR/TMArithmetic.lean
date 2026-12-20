import BDR.TMLoop
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! # Natural arithmetic and bounded search on the stack machine -/

namespace BDR.Machine
variable {E D : Env} {n m : E → ℕ}

namespace Val

theorem iter (f : E → ℕ → ℕ) (count : Val E n) (init : Val E (fun i => f i 0))
    {L : E → ℕ} (small : Small E L) (bound : ∀ i t, t < n i → f i t ≤ L i)
    (step : ∀ {D : Env} (r : Into D E) (t : D → ℕ), Val D t →
      (∀ i, t i < n (r i)) → Val D (fun i => f (r i) (t i)) →
        Val D (fun i => f (r i) (t i + 1))) :
    Val E (fun i => f i (n i)) :=
  Can.iter (fun i t => num (f i t)) count init
    ⟨L,small,by simpa only [num_length] using bound⟩ step

theorem add (a : Val E n) (b : Val E m) : Val E (fun i => n i + m i) :=
  iter (fun i t => n i + t) b a (a.small.add b.small)
    (fun _ _ ht => Nat.add_le_add_left ht.le _) (fun _ _ _ _ h => h.succ)

theorem sub (a : Val E n) (b : Val E m) : Val E (fun i => n i - m i) :=
  iter (fun i t => n i - t) b a a.small
    (fun _ _ _ => Nat.sub_le _ _) (fun _ _ _ _ h => h.pred.congr (by intro; omega))

theorem le (a : Val E n) (b : Val E m) : Check E (fun i => n i ≤ m i) :=
  (a.sub b).zero.iff (fun _ => Nat.sub_eq_zero_iff_le)

theorem lt (a : Val E n) (b : Val E m) : Check E (fun i => n i < m i) :=
  a.succ.le b

theorem eq (a : Val E n) (b : Val E m) : Check E (fun i => n i = m i) :=
  ((a.le b).and (b.le a)).iff (fun _ => le_antisymm_iff.symm)

theorem min (a : Val E n) (b : Val E m) : Val E (fun i => Min.min (n i) (m i)) :=
  ((a.le b).choose a b).congr (fun _ => (min_def _ _).symm)

theorem mul (a : Val E n) (b : Val E m) : Val E (fun i => n i * m i) :=
  iter (fun i t => n i * t) b (by simpa using const E 0) (a.small.mul b.small)
    (fun _ _ ht => Nat.mul_le_mul_left _ ht.le)
    (fun r _ _ _ h => (h.add (a.pull r)).congr (fun _ => (Nat.mul_succ _ _).symm))

theorem pow (a : Val E n) (k : ℕ) : Val E (fun i => n i ^ k) := by
  induction k with
  | zero => simpa using const E 1
  | succ k ih => exact (ih.mul a).congr (fun _ => (Nat.pow_succ _ _).symm)

theorem powVar (a : Val E n) (b : Val E m) (positive : ∀ i, 0 < n i)
    (size : Small E (fun i => n i ^ m i)) : Val E (fun i => n i ^ m i) :=
  iter (fun i t => n i ^ t) b (by simpa using const E 1) size
    (fun i _ ht => Nat.pow_le_pow_right (positive i) ht.le)
    (fun r _ _ _ h => (h.mul (a.pull r)).congr (fun _ => (Nat.pow_succ _ _).symm))

/-- Increase a counter until reaching the unknown cutoff. The test
needs to work only up to and including that cutoff. -/
theorem cutoff (b : Val E m) (bound : ∀ i, n i ≤ m i)
    (step : ∀ {D : Env} (r : Into D E) (t : D → ℕ), Val D t →
      (∀ i, t i ≤ n (r i)) → Check D (fun i => t i < n (r i))) :
    Val E n := by
  have h := iter (fun i t => Min.min t (n i)) b (by simpa using const E 0)
    b.small (fun i t _ => (min_le_right t _).trans (bound i)) (by
      intro D r t _ _ v
      have test := step r _ v (fun i => min_le_right _ _)
      exact (test.choose v.succ v).congr (by intro i; split <;> omega))
  exact h.congr (fun i => min_eq_right (bound i))

theorem logBase (a : Val E n) (base : Val E m) (large : ∀ i, 1 < m i) :
    Val E (fun i => Nat.log (m i) (n i)) := by
  apply cutoff a (fun i => Nat.log_le_self _ _)
  intro D r t v h
  have u := a.pull r
  have z := base.pull r
  have pos (i : D) : 0 < m (r i) := Nat.zero_lt_of_lt (large _)
  have b : Small D (fun i => m (r i)^(t i + 1)) := by
    apply (u.succ.small.mul z.small).mono
    intro i
    rw [Nat.pow_succ]
    apply Nat.mul_le_mul_right
    refine (Nat.pow_le_pow_right (pos i) (h i)).trans ?_
    by_cases hn : n (r i) = 0
    · simp [hn]
    · exact (Nat.pow_log_le_self _ hn).trans (Nat.le_succ _)
  refine ((z.powVar v.succ pos b).le u).iff ?_
  intro i
  by_cases hn : n (r i) = 0
  · simp [hn,ne_of_gt (pos i)]
  · exact (Nat.le_log_iff_pow_le (large _) hn).symm

theorem log (a : Val E n) : Val E (fun i => Nat.log 2 (n i)) :=
  a.logBase (const _ 2) (fun _ => by decide)

theorem root (a : Val E n) (k : ℕ) (hk : k ≠ 0) :
    Val E (fun i => Nat.nthRoot k (n i)) := by
  refine cutoff a (fun i => (Nat.le_self_pow hk _).trans (Nat.pow_nthRoot_le (.inl hk))) ?_
  intro D r t v _
  exact ((v.succ.pow k).le (a.pull r)).iff (fun _ => (Nat.le_nthRoot_iff hk).symm)

end Val
end BDR.Machine
