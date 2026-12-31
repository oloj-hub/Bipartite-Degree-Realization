import BDR.Lower.Frequency

/-! # When the comparisons force all meetings -/

namespace BDR.Lower

def SignedSteps (w : Walk) (s : Grid) :=
  ∀ i ≤ w.last, ∀ t < w.p, EitherSign (s i t) (w.len i t)

def Vanishes (w : Walk) (s : Grid) :=
  ∀ i < w.last, ∀ t < w.p, needed w i t → gap w s i (t+1) = 0

def QuietEnds (w : Walk) (s : Grid) :=
  (∀ t < w.p, s 0 t = 0) ∧ ∀ t < w.p, s w.last t = 0

variable {w : Walk} {s : Grid}

theorem SignedSteps.quiet (v : w.Valid) (h : SignedSteps w s) : QuietEnds w s := by
  constructor
  · intro t ht
    simpa [EitherSign,v.first] using h 0 (Nat.zero_le _) t ht
  · intro t ht
    simpa [EitherSign,v.stop] using h _ le_rfl t ht

theorem QuietEnds.enter (h : QuietEnds w s) :
    entering w s 0 = 0 ∧ entering w s 1 = 0 ∧
    entering w s w.last + entering w s (w.last+1) = 0 := by
  have a : mass w s 0 = 0 := pref_zeros h.1
  have b : mass w s w.last = 0 := pref_zeros h.2
  simp [entering_eq,a,b]

theorem QuietEnds.terminal (h : QuietEnds w s) (e : charge w s = 0) :
    entering w s w.last = 0 ∧ entering w s (w.last+1) = 0 := by
  have := h.enter.2.2
  have := (charge_terminal w s).trans e
  omega

theorem Vanishes.enter (v : w.Valid) (z : QuietEnds w s) (h : Vanishes w s) :
    ∀ i ≤ w.last+1, entering w s i = 0 := by
  rintro (_|_|i) hi
  · exact z.enter.1
  · exact z.enter.2.1
  have u := v.times
  rw [← gap_end]
  simpa [show w.p-1+1 = w.p by omega] using
    h i (by omega) (w.p-1) (by omega) (.inl (by omega))

theorem Vanishes.score_zero (h : Vanishes w s) : score w s = 0 := by
  apply pref_zeros
  intro i hi
  apply pref_zeros
  intro t ht
  unfold testValue
  split
  · exact h i hi t ht (by assumption)
  · rfl

theorem Vanishes.complete (v : w.Valid) (a : SignedSteps w s) (h : Vanishes w s) :
    w.Possible := by
  have z := a.quiet v
  have e := h.enter v z
  refine ⟨fun i k => pref k (s i),fun _ _ => pref_zero _,?_,?_,?_⟩
  · intro i hi
    change mass w s i = 0
    induction i with
    | zero => exact pref_zeros z.1
    | succ i ih =>
      have := entering_step w s i
      rw [e _ (by omega),e _ (by omega),ih (by omega)] at this
      omega
  · intro i hi t ht
    rw [pref_step,add_sub_cancel_left]
    exact a i hi t ht
  · intro i hi t ht he
    have r := h i hi t ht (.inr he)
    rw [gap_eq,e _ (by omega)] at r
    omega

theorem signed_of_solution (w : Walk) (p : w.Possible) :
    ∃ s, SignedSteps w s ∧ Vanishes w s := by
  obtain ⟨h,a⟩ := p
  let s : Grid := fun i j => h i (j+1)-h i j
  have height (i) (hi : i ≤ w.last) (k : ℕ) : pref k (s i) = h i k :=
    (pref_diff k (h i)).trans (by rw [a.start _ hi,sub_zero])
  have m (i) (hi : i ≤ w.last) : mass w s i = 0 :=
    (height i hi _).trans (a.finish i hi)
  have enter (i) (hi : i ≤ w.last+1) : past (mass w s) i = 0 :=
    pref_zeros (fun _ _ => m _ (by omega))
  refine ⟨s,a.step,?_⟩
  intro i hi t ht test
  simp only [gap,level,enter i (by omega),enter (i+1) (by omega),
    height i hi.le,height (i+1) hi,zero_add,sub_eq_zero]
  rcases test with e|e
  · rw [e,a.finish i hi.le,a.finish (i+1) hi]
  · exact a.join _ hi _ ht e

theorem vanish_of_nonneg (h : ∀ i < w.last, ∀ t < w.p, needed w i t → 0 ≤ gap w s i (t+1))
    (z : score w s = 0) : Vanishes w s := by
  have g (i) (hi : i < w.last) (t) (ht : t < w.p) : 0 ≤ testValue w s i t := by
    unfold testValue
    split
    · exact h i hi t ht (by assumption)
    · exact le_rfl
  intro i hi t ht u
  have e := pref_vanish (fun j hj => pref_nonneg (g j hj)) z i hi
  simpa [testValue,u] using pref_vanish (g i hi) e t ht

end BDR.Lower
