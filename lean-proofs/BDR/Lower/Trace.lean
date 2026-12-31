import BDR.Lower.Walk

/-! # From a circuit to a family of integer walks -/
namespace BDR.Lower

theorem run_states {xs : List Stroke} {s t : State} (h : Runs xs s t) :
    ∃ z : ℕ → State, z 0 = s ∧
      (∀ (j : ℕ) (p : Stroke), xs[j]? = some p → p.step (z j) (z (j+1))) ∧
      ∀ j > xs.length, z j = fun _ => 0 := by
  induction xs generalizing s with
  | nil =>
    refine ⟨fun j => if j = 0 then s else fun _ => 0,by simp,by simp,?_⟩
    intro j hj
    simp [show j ≠ 0 by omega]
  | cons p xs ih =>
    obtain ⟨u,c,d⟩ := h
    obtain ⟨z,hz,b,e⟩ := ih d
    refine ⟨fun j => if j = 0 then s else z (j-1),by simp,?_,?_⟩
    · intro j q hq
      cases j with
      | zero =>
        simp at hq
        simpa [hz,← hq] using c
      | succ i => simpa using b i q (by simpa using hq)
    · intro j hj
      simp [show j ≠ 0 by omega,e (j-1) (by simp at hj; omega)]

theorem states_run (xs : List Stroke) (z : ℕ → State)
    (h : ∀ (j : ℕ) (p : Stroke), xs[j]? = some p → p.step (z j) (z (j+1))) :
    Runs xs (z 0) (z xs.length) := by
  induction xs generalizing z with
  | nil => rfl
  | cons p xs ih =>
    exact ⟨z 1,h 0 p rfl,ih (fun j => z (j+1)) (fun j q e => h (j+1) q (by simpa using e))⟩

namespace Ticks

def instr (xs : List Stroke) (j : ℕ) : Option Stroke :=
  if j = 0 then none else xs[j-1]?

@[simp] theorem instr_succ (xs : List Stroke) (j : ℕ) : instr xs (j+1) = xs[j]? := by
  simp [instr]

def links (p : Option Stroke) (i : ℕ) : Bool :=
  match p with
  | none => false
  | some v => decide (v.joins i)

def build (f q : ℕ) (xs : List Stroke) : Walk where
  f := f
  p := 4*q
  len i t := if 1 ≤ i ∧ i ≤ 2*f then length (mode (instr xs (t/4)) (i-1)) (t%4) else 0
  meet i t := if 1 ≤ i ∧ i < 2*f ∧ t%4 = 3 then links (instr xs (t/4)) (i-1) else false

variable {xs : List Stroke} {f q : ℕ}

theorem valid (hf : 4 ≤ f) (hq : 1 ≤ q) : (build f q xs).Valid := by
  refine ⟨hf,by simp [build]; omega,?_,fun _ => rfl,?_⟩
  · intro i t
    dsimp only [build]
    split
    · exact length_bound _ _
    · omega
  · simp [Walk.last,build]

theorem fill {s t : State} (r : Runs xs s t) :
    ∃ z : ℕ → State, z 0 = (fun _ => 0) ∧ (∀ j ≥ xs.length+2, z j = fun _ => 0) ∧
    (∀ j i, accepts (mode (instr xs j) i) (z j i) (z (j+1) i)) ∧
    ∀ j i, links (instr xs j) i = true → z (j+1) i = z (j+1) (i+1) := by
  obtain ⟨v,_,h,e⟩ := run_states r
  let z := fun j => if j = 0 then (fun _ => (0 : Trit)) else v (j-1)
  refine ⟨z,rfl,?_,?_,?_⟩
  · intro j hj
    simp [z,show j ≠ 0 by omega,e (j-1) (by omega)]
  · rintro (_|j) i
    · trivial
    rw [instr_succ]
    cases eq : xs[j]? with
    | none => trivial
    | some p =>
      rw [accepts_rule]
      simpa [z] using (h j p eq).1 i
  · rintro (_|j) i
    · simp [instr,links]
    rw [instr_succ]
    cases eq : xs[j]? with
    | none => simp [links]
    | some p =>
      simp only [links,decide_eq_true_eq]
      intro hi
      simpa [z] using (h j p eq).2 i hi

theorem forward (hq : xs.length+2 ≤ q) (r : ∃ s t, Runs xs s t) :
    (build f q xs).Possible := by
  obtain ⟨s,t,r⟩ := r
  obtain ⟨z,start,finish,steps,joins⟩ := fill r
  choose u a b c using fun j i => encode (steps j i)
  let h (i t : ℕ) := if 1 ≤ i ∧ i ≤ 2*f then u (t/4) (i-1) (t%4) else 0
  have end_block (i t) (hi : 1 ≤ i ∧ i ≤ 2*f) (ht : t%4 = 3) :
      h i (t+1) = height (z (t/4+1) (i-1)) := by
    simp [h,hi,show (t+1)%4 = 0 by omega,show (t+1)/4 = t/4+1 by omega,a]
  refine ⟨h,?_,?_,?_,?_⟩
  · intro i _
    simp [h,a,start,height]
  · intro i _
    change h i (4*q) = 0
    simp [h,a,finish q hq,height]
  · intro i _ t _
    dsimp only [build]
    by_cases hi : 1 ≤ i ∧ i ≤ 2*f
    · rw [if_pos hi]
      have eq : h i (t+1) = u (t/4) (i-1) (t%4+1) := by
        by_cases d : t%4 = 3
        · rw [end_block _ _ hi d,d,b]
        · simp [h,hi,show (t+1)%4 = t%4+1 by omega,show (t+1)/4 = t/4 by omega]
      rw [eq]
      simpa only [h,if_pos hi] using c (t/4) (i-1) (t%4) (by omega)
    · simp [h,hi,EitherSign]
  · intro i _ t _ e
    simp only [build] at e
    have hi : 1 ≤ i ∧ i < 2*f ∧ t%4 = 3 := by
      by_contra n
      simp [n] at e
    have l : links (instr xs (t/4)) (i-1) = true := by simpa [hi] using e
    rw [end_block _ _ (by omega) hi.2.2,end_block _ _ (by omega) hi.2.2,
      joins _ _ l,show i-1+1 = i+1-1 by omega]

end Ticks
end BDR.Lower
