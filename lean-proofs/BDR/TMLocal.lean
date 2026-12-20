import BDR.TMEntries

/-! # Uniform implementations of the two directed tests -/

namespace BDR.Machine

structure LocalTests (E : Env) {m : E → ℕ} {A : E → Type}
    (P : ∀ i, Tests (m i) (A i)) (e : ∀ i, A i → Word) : Prop where
  count : Val E m
  pool : Pool E e
  inj : ∀ i, Function.Injective (e i)
  ask : ∀ {D} (r : Into D E) (x : ∀ i, Grade (m (r i))) (a : ∀ i, A (r i))
    (y : ∀ i, Grade (m (r i))), Val D (fun i => (x i).val) →
    Can D (fun i => e (r i) (a i)) → Val D (fun i => (y i).val) →
    Check D (fun i => (P (r i)).ask (x i) (a i) (y i) = true)
  check : ∀ {D} (r : Into D E) (x : ∀ i, Grade (m (r i))) (a : ∀ i, A (r i))
    (y : ∀ i, Grade (m (r i))) (b : ∀ i, A (r i)), Val D (fun i => (x i).val) →
    Can D (fun i => e (r i) (a i)) → Val D (fun i => (y i).val) →
    Can D (fun i => e (r i) (b i)) →
    Check D (fun i => (P (r i)).check (x i) (a i) (y i) (b i) = true)

variable {E D : Env} {m k : E → ℕ} {A : E → Type} {e : ∀ i, A i → Word}
  {P : ∀ i, Tests (m i) (A i)}

theorem LocalTests.pull (h : LocalTests E P e) (r : Into D E) :
    LocalTests D (fun i => P (r i)) (fun i => e (r i)) :=
  ⟨h.count.pull r,h.pool.pull r,fun i => h.inj (r i),
    fun p => h.ask (r.thenDo p),fun p => h.check (r.thenDo p)⟩

theorem LocalTests.needs (h : LocalTests E P e) {D} (r : Into D E)
    {x : ∀ i, Grade (m (r i))} {a : ∀ i, A (r i)} {y : ∀ i, Grade (m (r i))}
    (hx : Val D (fun i => (x i).val)) (ha : Can D (fun i => e (r i) (a i)))
    (hy : Val D (fun i => (y i).val)) :
    Check D (fun i => (P (r i)).needs (x i) (a i) (y i)) :=
  ((hx.eq hy).or ((hx.succ.eq hy).or ((hy.succ.eq hx).or (h.ask r x a y hx ha hy)))).iff
    (by intro; simp only [Tests.needs,Fin.ext_iff])

variable [∀ i, Inhabited (A i)] {s : ∀ i, Entry (m i) (A i) (k i)}

def HasEntry (E : Env) {m k : E → ℕ} {A : E → Type} [∀ i, Inhabited (A i)]
    (e : ∀ i, A i → Word) (s : ∀ i, Entry (m i) (A i) (k i)) : Prop :=
  Can E (fun i => entryWord (e i) (s i))

namespace HasEntry

theorem can (h : HasEntry E e s) : Can E (fun i => pair (mask (s i).U)
    (pair (mask (s i).W) (tab (fun x => e i (Tests.read (s i) x))))) := h

theorem pull (h : HasEntry E e s) (r : Into D E) :
    HasEntry D (fun i => e (r i)) (fun i => s (r i)) := h.can.pull r

theorem U (h : HasEntry E e s) : Mask E (fun i => (s i).U) := h.can.left

theorem W (h : HasEntry E e s) : Mask E (fun i => (s i).W) := h.can.right.left

theorem read (h : HasEntry E e s) {x : ∀ i, Grade (m i)}
    (hx : Val E (fun i => (x i).val)) :
    Can E (fun i => e i (Tests.read (s i) (x i))) :=
  Can.tabGet (f := fun i x => e i (Tests.read (s i) x)) h.can.right.right hx

theorem write (h : HasEntry E e s) {z x : ∀ i, Grade (m i)} {a : ∀ i, A i}
    (hz : Val E (fun i => (z i).val)) (ha : Can E (fun i => e i (a i)))
    (hx : Val E (fun i => (x i).val)) :
    Can E (fun i => e i (Tests.write (s i) (z i) (a i) (x i))) := by
  apply ((hx.eq hz).ite ha (h.read hx)).congr
  intro i
  simp only [Tests.write,Fin.ext_iff]
  split <;> rfl

theorem initial (h : HasEntry E e s) (v : Val E m) :
    Check E (fun i => Tests.Initial (s i)) := h.U.eq (Mask.empty v.succ)

theorem final (h : HasEntry E e s) (v : Val E m) :
    Check E (fun i => Tests.Final (s i)) :=
  (h.U.eq (Mask.full v.succ)).and (h.W.eq (Mask.empty v.succ))

end HasEntry
end BDR.Machine
