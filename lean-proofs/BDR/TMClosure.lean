import BDR.TMPoly

/-! # Computing with words and propositions -/

namespace BDR.Machine
open Ops

variable {E D : Env} {x y : E → Word} {P Q : E → Prop}

theorem Can.zero (E : Env) : Can E (fun _ => []) :=
  Can.of_time (((Poly.const 2).mul E.fit).add (Poly.const 1)) (fun _ => erase _)

theorem Can.push (h : Can E x) (b : Bool) : Can E (fun i => b :: x i) := by
  obtain ⟨p,k,hp⟩ := h
  exact Can.of_time ((Poly.pow_base k).add (Poly.const 1))
    (fun i => (hp i).seq (prepend _ b))

theorem Can.fixed (E : Env) (w : Word) : Can E (fun _ => w) := by
  induction w with
  | nil => exact Can.zero _
  | cons b w h => exact h.push b

theorem Can.tail (h : Can E x) : Can E (fun i => (x i).tail) := by
  obtain ⟨p,k,hp⟩ := h
  exact Can.of_time ((Poly.pow_base k).add (Poly.const 1))
    (fun i => (hp i).seq (Ops.tail _))

theorem Can.join (h : Can E x) (k : Can E y) : Can E (fun i => pair (x i) (y i)) := by
  have b := h.size
  obtain ⟨p,u,hp⟩ := h
  obtain ⟨q,v,hq⟩ := k
  exact Can.of_time ((((((Poly.const 6).mul E.fit).add ((Poly.const 7).mul b)).add
    (Poly.pow_base u)).add (Poly.pow_base v)).add (Poly.const 11))
    (fun i => both_run (hp i) (hq i))

theorem parts {N : E → ℕ} (h : Small E N)
    (m : ∀ i, (pair (x i) (y i)).length ≤ N i) :
    Small E (fun i => (x i).length) ∧ Small E (fun i => (y i).length) := by
  simp only [pair_length] at m
  exact ⟨h.mono (by intro i; specialize m i; omega),
    h.mono (by intro i; specialize m i; omega)⟩

theorem Can.left (h : Can E (fun i => pair (x i) (y i))) : Can E x := by
  obtain ⟨a,b⟩ := parts (x := x) (y := y) h.size (fun _ => le_rfl)
  obtain ⟨p,k,hp⟩ := h
  exact Can.of_time ((Poly.pow_base k).add ((((Poly.const 5).mul a).add
    ((Poly.const 2).mul b)).add (Poly.const 6))) (fun i => (hp i).seq (first_run _ _))

theorem Can.right (h : Can E (fun i => pair (x i) (y i))) : Can E y := by
  obtain ⟨a,_⟩ := parts (x := x) (y := y) h.size (fun _ => le_rfl)
  obtain ⟨p,k,hp⟩ := h
  exact Can.of_time ((Poly.pow_base k).add (((Poly.const 3).mul a).add (Poly.const 2)))
    (fun i => (hp i).seq (second_run _ _))

open scoped Classical in
noncomputable def bit (p : Prop) : Word := flag (decide p)

@[simp] theorem bit_true : bit True = [false] := by simp [bit,flag]
@[simp] theorem bit_false : bit False = [] := by simp [bit,flag]
@[simp] theorem bit_bool (b : Bool) : bit (b = true) = flag b := by
  cases b <;> simp [flag]

def Check (E : Env) (P : E → Prop) : Prop := Can E (fun i => bit (P i))

theorem Check.can (h : Check E P) : Can E (fun i => bit (P i)) := h

theorem Check.pull (h : Check E P) (r : Into D E) : Check D (fun i => P (r i)) := h.can.pull r

theorem Check.fixed (E : Env) (p : Prop) : Check E (fun _ => p) := Can.fixed _ _

theorem Check.iff (h : Check E P) (e : ∀ i, P i ↔ Q i) : Check E Q :=
  h.can.congr (fun i => congrArg bit (propext (e i)))

theorem Can.empty (h : Can E x) : Check E (fun i => x i = []) := by
  have b := h.size
  obtain ⟨p,k,hp⟩ := h
  have H : Can E (fun i => flag (x i).isEmpty) :=
    Can.of_time ((Poly.pow_base k).add (((Poly.const 2).mul b).add (Poly.const 2)))
      (fun i => (hp i).seq (isNil_run _))
  exact H.congr (y := fun i => bit (x i = [])) (by intro i; cases x i <;> simp [flag])

/-- Programs in a conditional are only required to work on the
inputs for which the corresponding branch will be selected. -/
theorem Check.split (h : Check E P) (f : E → Word)
    (yes : ∀ {D} (r : Into D E), (∀ i, P (r i)) → Can D (fun i => f (r i)))
    (no : ∀ {D} (r : Into D E), (∀ i, ¬P (r i)) → Can D (fun i => f (r i))) :
    Can E f := by
  classical
  obtain ⟨p,k,hp⟩ := h.can
  obtain ⟨q,l,hq⟩ := yes (E.incl P) (fun i => i.property)
  obtain ⟨r,m,hr⟩ := no (E.incl (fun i => ¬P i)) (fun i => i.property)
  apply Can.of_time (p := branch p q r) (((((Poly.const 6).mul E.fit).add
    (Poly.pow_base k)).add ((Poly.pow_base l).add (Poly.pow_base m))).add (Poly.const 25))
  intro i
  apply branch_run (hp i)
  by_cases a : P i
  · simp only [decide_eq_true a,cond_true]
    exact (hq ⟨i,a⟩).le (Nat.le_add_right _ _)
  · simp only [decide_eq_false a,cond_false]
    exact (hr ⟨i,a⟩).le (Nat.le_add_left _ _)

theorem Check.ite [∀ i, Decidable (P i)] (h : Check E P) (u : Can E x) (v : Can E y) :
    Can E (fun i => if P i then x i else y i) :=
  h.split _ (fun r hr => (u.pull r).congr (fun i => (if_pos (hr i)).symm))
    (fun r hr => (v.pull r).congr (fun i => (if_neg (hr i)).symm))

theorem Check.not (h : Check E P) : Check E (fun i => ¬ P i) :=
  h.can.empty.iff (by intro i; by_cases hp : P i <;> simp [hp])

theorem Check.and (h : Check E P) (k : Check E Q) : Check E (fun i => P i ∧ Q i) := by
  classical
  exact (h.ite k.can (Can.zero _)).congr (y := fun i => bit (P i ∧ Q i))
    (by intro i; by_cases hp : P i <;> simp [hp])

theorem Check.or (h : Check E P) (k : Check E Q) : Check E (fun i => P i ∨ Q i) :=
  (h.not.and k.not).not.iff (by intro; tauto)

theorem Check.imp (h : Check E P) (k : Check E Q) : Check E (fun i => P i → Q i) :=
  (h.not.or k).iff (by intro; tauto)

theorem Check.eqv (h : Check E P) (k : Check E Q) : Check E (fun i => P i ↔ Q i) :=
  ((h.imp k).and (k.imp h)).iff (by intro; tauto)

end BDR.Machine
