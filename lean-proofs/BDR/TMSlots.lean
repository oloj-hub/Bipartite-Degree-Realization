import BDR.TMOption
import BDR.Enumerate
import BDR.Tests

/-!
# Public path codes on stacks

Keep every short code. A repeated or out-of-order slot is harmless,
provided the reconstructed entry passes all the entry invariants.
The search may therefore visit an entry more than once.
-/

namespace BDR.Machine
open Entry

def gradeWord {m : ℕ} (x : Grade m) := num x.val

def slotWord {A : Type} (e : A → Word) {m : ℕ} :
    Option (Grade m × A × Bool) → Word :=
  optionWord (prodWord gradeWord (prodWord e flag))

def codeWord {A : Type} (e : A → Word) {m k : ℕ} (c : Entry.Code m A k) :=
  pair (flag c.1) (arrayWord (slotWord e) c.2)

variable {E D : Env} {m k : E → ℕ} {A : E → Type} {e : ∀ i, A i → Word}
  {c : ∀ i, Entry.Code (m i) (A i) (k i)}

theorem Pool.codes [∀ i, Fintype (A i)] (a : Pool E e) (vm : Val E m) (vk : Val E k)
    (bound : Small E (fun i => Fintype.card (Entry.Code (m i) (A i) (k i)))) :
    Pool E (fun i c => codeWord (e i) (c : Entry.Code (m i) (A i) (k i))) := by
  have s := ((Pool.fin vm.succ).prod (a.prod (Pool.bool E))).option
  apply (Pool.bool E).prod (s.power vk _)
  apply bound.mono
  intro i
  unfold Entry.Code
  rw [Fintype.card_prod,Fintype.card_bool]
  exact Nat.le_mul_of_pos_left _ (by decide)

def HasCode (E : Env) {m k : E → ℕ} {A : E → Type} (e : ∀ i, A i → Word)
    (c : ∀ i, Entry.Code (m i) (A i) (k i)) : Prop :=
  Can E (fun i => codeWord (e i) (c i))

namespace HasCode

theorem can (h : HasCode E e c) :
    Can E (fun i => pair (flag (c i).1) (arrayWord (slotWord (e i)) (c i).2)) := h

theorem pull (h : HasCode E e c) (r : Into D E) :
    HasCode D (fun i => e (r i)) (fun i => c (r i)) := h.can.pull r

theorem slot (h : HasCode E e c) {j : ∀ i, Fin (k i)} (vj : Val E (fun i => (j i).val))
    {x : ∀ i, Grade (m i)} (vx : Val E (fun i => (x i).val)) :
    Can E (fun i => optionWord (prodWord (e i) flag) (readSlot (x i) ((c i).2 (j i)))) := by
  have a := Can.tabGet (f := fun i t => slotWord (e i) ((c i).2 t)) h.can.right vj
  unfold slotWord at a
  apply a.optCases
  · intro D r none
    exact (Can.zero _).congr (by intro i; rw [none i]; rfl)
  · intro D r z eq hz
    unfold prodWord gradeWord at hz
    have test := hz.left.nat.eq (vx.pull r)
    apply (test.ite (hz.right.join (Can.zero D)) (Can.zero D)).congr
    intro i
    rw [eq i]
    simp only [readSlot,Option.bind_some,Fin.ext_iff]
    split <;> rfl

theorem find (h : HasCode E e c) (vk : Val E k)
    {x : ∀ i, Grade (m i)} (vx : Val E (fun i => (x i).val)) :
    Can E (fun i => optionWord (prodWord (e i) flag) (lookup (c i) (x i))) := by
  have u := (Series.finRange vk).map (B := fun i => Option (A i × Bool))
    (fun i => optionWord (prodWord (e i) flag))
    (fun i j => readSlot (x i) ((c i).2 j))
    (fun r j _ v => (h.pull r).slot (j := j) v.nat (vx.pull r))
  apply u.findFirst.congr
  intro i
  rw [List.findSome?_map]
  rfl

theorem visible (h : HasCode E e c) (vm : Val E m) (vk : Val E k) :
    Mask E (fun i => Entry.visible (c i)) :=
  Mask.make vm.succ _ (fun r x hx =>
    ((h.pull r).find (vk.pull r) hx).present.iff (by intro i; simp [Entry.visible]))

variable [∀ i, Inhabited (A i)]

theorem label (h : HasCode E e c) (vk : Val E k) (deflt : Can E (fun i => e i default))
    {x : ∀ i, Grade (m i)} (hx : Val E (fun i => (x i).val)) :
    Can E (fun i => e i (Entry.label (c i) (x i))) := by
  have v := (h.find vk hx).getD (z := fun _ => (default,false)) (deflt.join (Can.zero E))
  unfold prodWord at v
  exact v.left

end HasCode
end BDR.Machine
