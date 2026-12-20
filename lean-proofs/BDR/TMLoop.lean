import BDR.TMClosure

/-!
# A bounded iteration rule

The loop carries a countdown, its index, an accumulator and the
original input. A common size bound on the reachable accumulators
suffices, regardless of the size of an arbitrary accumulator.
-/

namespace BDR.Machine
open Ops

def Val (E : Env) (n : E → ℕ) : Prop := Can E (fun i => num (n i))

variable {E D : Env} {n m : E → ℕ}

theorem Val.can (h : Val E n) : Can E (fun i => num (n i)) := h

theorem Val.small (h : Val E n) : Small E n := by
  simpa only [num_length] using h.can.size

theorem Val.pull (h : Val E n) (r : Into D E) : Val D (fun i => n (r i)) := h.can.pull r

theorem Val.const (E : Env) (n : ℕ) : Val E (fun _ => n) := Can.fixed _ _

theorem Val.congr (h : Val E n) (e : ∀ i, n i = m i) : Val E m := funext e ▸ h

theorem Val.succ (h : Val E n) : Val E (fun i => n i + 1) :=
  (h.can.push false).congr (y := fun i => num (n i + 1)) (fun _ => rfl)

theorem Val.pred (h : Val E n) : Val E (fun i => n i - 1) := by
  exact h.can.tail.congr (y := fun i => num (n i - 1)) (by intro i; cases n i <;> rfl)

theorem Val.zero (h : Val E n) : Check E (fun i => n i = 0) :=
  h.can.empty.iff (by intro i; cases n i <;> simp)

theorem Check.choose {P : E → Prop} [∀ i, Decidable (P i)] (h : Check E P)
    (u : Val E n) (v : Val E m) : Val E (fun i => if P i then n i else m i) :=
  (h.ite u.can v.can).congr (y := fun i => num (if P i then n i else m i))
    (by intro i; split <;> rfl)

private theorem repeat_run (s : ℕ → Word) (t k : ℕ) (body : Prog)
    (step : ∀ j < t, Does body (s j) (s (j+1)) k)
    (guard : ∀ j, ∀ a b c d, readOne (heads ⟨block (s j) a,b,c,d⟩) = decide (j < t)) :
    Does (.loop readOne body) (s 0) (s t) ((k+1)*t+1) := by
  intro a b c d
  suffices H : ∀ u j, j+u = t → Run (.loop readOne body) ⟨block (s j) a,b,c,d⟩
      ⟨block (s t) a,b,c,d⟩ ((k+1)*u+1) from H _ _ (Nat.zero_add t)
  intro u
  induction u with
  | zero =>
    intro j e
    rw [Nat.add_zero] at e
    subst j
    exact .stop ((guard _ _ _ _ _).trans (decide_eq_false (Nat.lt_irrefl t)))
  | succ u ih =>
    intro j e
    have lt : j < t := by omega
    rw [Nat.mul_succ,show (k+1)*u+(k+1)+1 = k+1+((k+1)*u+1) by omega]
    exact Run.more ((guard j _ _ _ _).trans (decide_eq_true lt))
      (step j lt _ _ _ _) (ih (j+1) (by omega))

private def frame (x : Word) (n t : ℕ) (y : Word) : Word :=
  pair (num (n-t)) (pair (num t) (pair y x))

/-- Only intermediate results passed back into the body require
a separate size bound. The final one is bounded by the run itself. -/
def Fits (E : Env) (n : E → ℕ) (f : E → ℕ → Word) : Prop :=
  ∃ L, Small E L ∧ ∀ i t, t < n i → (f i t).length ≤ L i

theorem Can.iter (f : E → ℕ → Word) (count : Val E n)
    (init : Can E (fun i => f i 0)) (size : Fits E n f)
    (step : ∀ {D : Env} (r : Into D E) (t : D → ℕ), Val D t →
      (∀ i, t i < n (r i)) → Can D (fun i => f (r i) (t i)) →
        Can D (fun i => f (r i) (t i + 1))) :
    Can E (fun i => f i (n i)) := by
  obtain ⟨L,hL,h⟩ := size
  let J := Σ i : E, Fin (n i)
  let s (i : E) (t : ℕ) := frame (E.arg i) (n i) t (f i t)
  have hs : Poly (fun j : J => E.base j.1) (fun j => (s j.1 j.2.val).length) := by
    have a := ((((Poly.const 4).mul count.small).add ((Poly.const 2).mul hL)).add
      E.fit).add (Poly.const 3)
    apply (a.sub (fun j : J => j.1)).mono
    intro j
    have := h j.1 j.2.val j.2.isLt
    simp only [s,frame,pair_length,num_length]
    omega
  let D : Env := ⟨J,fun j => E.base j.1, fun j => s j.1 j.2.val,hs⟩
  have fields : Can D (fun j : J => pair (num (n j.1 - j.2.val)) (pair (num j.2.val)
      (pair (f j.1 j.2.val) (E.arg j.1)))) := Can.arg _
  let r : Into D E := ⟨fun j : J => j.1,fun _ => rfl,fields.right.right.right⟩
  have ht : Val D (fun j : J => j.2.val) := fields.right.left
  have next := step r _ ht (fun j => j.2.isLt) fields.right.right.left
  have body : Can D (fun j : J => s j.1 (j.2.val+1)) := by
    have a : Val D (fun j : J => n j.1 - j.2.val) := fields.left
    exact (a.pred.congr (m := fun j : J => n j.1 - (j.2.val+1))
      (by intro; omega)).can.join (ht.succ.can.join (next.join r.arg))
  have initial : Can E (fun i => s i 0) :=
    count.can.join ((Val.const E 0).can.join (init.join (Can.arg _)))
  obtain ⟨p,k,hp⟩ := body
  obtain ⟨q,l,hq⟩ := initial
  have last : Can E (fun i => s i (n i)) := by
    apply Can.of_time (p := q >>ₛ .loop readOne p) ((Poly.pow_base l).add
      ((((Poly.pow_base k).add (Poly.const 1)).mul count.small).add (Poly.const 1)))
    intro i
    apply (hq i).seq
    apply repeat_run
    · exact fun j hj => hp ⟨i,⟨j,hj⟩⟩
    · intro j a b c d
      unfold s frame
      rw [read_pair]
      by_cases h' : j < n i
      · rw [decide_eq_true h']
        have : n i - j ≠ 0 := by omega
        cases e : n i - j
        · contradiction
        · rfl
      · rw [decide_eq_false h',show n i - j = 0 by omega]
        rfl
  unfold s frame at last
  exact last.right.right.left

end BDR.Machine
