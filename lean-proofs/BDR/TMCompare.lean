import BDR.TMCollect
import Mathlib.Data.List.OfFn

/-! # Comparing and decoding data stored in words -/

namespace BDR.Machine

variable {E : Env} {x y : E → Word} {P : E → Prop}

private theorem word_ext (a b : Word) :
    a.length = b.length ∧
      (∀ j : Fin a.length, (a.drop j.val).headD false = (b.drop j.val).headD false) ↔
      a = b := by
  constructor
  · rintro ⟨len,h⟩
    apply List.ext_getElem len
    intro j ha hb
    have t := h ⟨j,ha⟩
    dsimp only at t
    rw [List.drop_eq_getElem_cons ha,List.drop_eq_getElem_cons hb] at t
    exact t
  · rintro rfl
    exact ⟨rfl,fun _ => rfl⟩

theorem Can.eq (a : Can E x) (b : Can E y) : Check E (fun i => x i = y i) := by
  have p := a.length.allFin
    (fun i j => ((x i).drop j.val).headD false = ((y i).drop j.val).headD false) (by
      intro D r j hj
      exact ((((a.pull r).drop hj).head).eqv (((b.pull r).drop hj).head)).iff
        (fun _ => by simp))
  exact ((a.length.eq b.length).and p).iff (fun _ => word_ext _ _)

theorem pair_eq {x y u v : Word} :
    pair x y = pair u v ↔ x = u ∧ y = v := by
  induction x generalizing u with
  | nil => cases u <;> simp [pair]
  | cons a l ih =>
    cases u with
    | nil => simp [pair]
    | cons b r =>
      change (true :: a :: pair l y = true :: b :: pair r v) ↔ _
      simp only [List.cons.injEq, ih]
      tauto

theorem vec_injective : Function.Injective vec := by
  intro l m e
  induction l generalizing m with
  | nil => exact (vec_eq_nil.mp e.symm).symm
  | cons x l ih =>
    cases m with
    | nil => exact (List.cons_ne_nil _ _ (vec_eq_nil.mp e)).elim
    | cons y m =>
      obtain ⟨rfl,h⟩ := pair_eq.mp e
      exact congrArg (x :: ·) (ih h)

theorem tab_injective {n : ℕ} : Function.Injective (@tab n) :=
  vec_injective.comp List.ofFn_injective

theorem num_injective : Function.Injective num := by
  intro x y e
  simpa using congrArg List.length e

theorem bit_inj {p q : Prop} : bit p = bit q ↔ (p ↔ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]

theorem Can.truth (a : Can E (fun i => bit (P i))) : Check E P := a

theorem Can.bool {b : E → Bool} (a : Can E (fun i => flag (b i))) :
    Check E (fun i => b i = true) := by simpa only [Check,bit_bool] using a

theorem Can.nat {n : E → ℕ} (a : Can E (fun i => num (n i))) : Val E n := a

theorem Check.flagCan {b : E → Bool} (a : Check E (fun i => b i = true)) :
    Can E (fun i => flag (b i)) := by simpa only [Check,bit_bool] using a

theorem Check.cases (h : Check E P) (Q : E → Prop)
    (yes : ∀ {D} (r : Into D E), (∀ i, P (r i)) → Check D (fun i => Q (r i)))
    (no : ∀ {D} (r : Into D E), (∀ i, ¬P (r i)) → Check D (fun i => Q (r i))) :
    Check E Q :=
  h.split (fun i => bit (Q i)) yes no

end BDR.Machine
