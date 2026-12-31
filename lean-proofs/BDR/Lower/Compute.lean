import BDR.Lower.Prefix

/-! # Computing finite sums and tests on indices -/
namespace BDR.Lower
open BDR.Machine
variable {D E : Env} {n m : E → ℕ} {P : E → Prop}

theorem val_if [∀ i, Decidable (P i)] (p : Check E P) (a : Val E n) (b : Val E m) :
    Val E (fun i => if P i then n i else m i) :=
  (p.ite a.can b.can).congr (fun i => by dsimp only; split <;> rfl)

theorem Gen.ite {x y : E → Bag} [∀ i, Decidable (P i)] (p : Check E P)
    (a : Gen E x) (b : Gen E y) : Gen E (fun i => if P i then x i else y i) := by
  obtain ⟨l,h,e⟩ := a
  obtain ⟨m,k,d⟩ := b
  exact ⟨fun i => if P i then l i else m i,(p.ite h.can k.can).congr (by
    intro i; dsimp only; split <;> rfl),fun i => by dsimp only; split <;> simp [e,d]⟩

theorem Gen.prefixSum (v : Val E n) (f : E → ℕ → Bag)
    (body : ∀ {D : Env} (r : Into D E) (j : D → ℕ), Val D j → (∀ i, j i < n (r i)) →
      Gen D (fun i => f (r i) (j i))) : Gen E (fun i => pref (n i) (f i)) :=
  (Gen.sumFin v (fun i j => f i j.val)
    (fun r j h => body r _ h (fun i => (j i).isLt))).congr
      (fun _ => Fin.sum_univ_eq_sum_range _ _)

theorem ZVal.prefixSum (v : Val E n) (f : E → ℕ → ℤ)
    (body : ∀ {D : Env} (r : Into D E) (j : D → ℕ), Val D j → (∀ i, j i < n (r i)) →
      ZVal D (fun i => f (r i) (j i))) : ZVal E (fun i => pref (n i) (f i)) :=
  (Gen.prefixSum v (fun i j => {f i j})
    (fun r j h e => Gen.single (body r j h e))).total.congr (fun _ => by simp)

theorem Gen.pick {x : E → Bag} [∀ i, Decidable (P i)] (h : Check E P)
    (ok : ∀ {D : Env} (r : Into D E), (∀ i, P (r i)) → Gen D (fun i => x (r i))) :
    Gen E (fun i => if P i then x i else 0) := by
  obtain ⟨l,v,e⟩ := ok (E.incl P) (fun i => i.property)
  refine ⟨fun i => if a : P i then l ⟨i,a⟩ else [],?_,?_⟩
  · apply h.split
    · intro D r a
      let s : Into D (E.restrict P) := ⟨fun i => ⟨r i,a i⟩,r.base,r.arg⟩
      exact (v.pull s).can.congr (fun i => by simp [a i,s])
    · intro D r a
      exact (Can.zero D).congr (fun i => by simp [a i])
  · intro i
    by_cases a : P i
    · simpa [a,Env.incl] using e ⟨i,a⟩
    · simp [a]

structure GenStock (E : Env) (s : E → Stock) : Prop where
  pins : Gen E (fun i => (s i).1)
  free : Gen E (fun i => (s i).2)

variable {s t : E → Stock}

theorem GenStock.pull (h : GenStock E s) (r : Into D E) :
    GenStock D (fun i => s (r i)) := ⟨h.pins.pull r,h.free.pull r⟩

theorem GenStock.full (h : GenStock E s) : Gen E (fun i => BDR.Lower.full (s i)) :=
  h.pins.add h.free

theorem GenStock.add (h : GenStock E s) (v : GenStock E t) :
    GenStock E (fun i => s i + t i) := ⟨h.pins.add v.pins,h.free.add v.free⟩

theorem GenStock.shift {w : E → ℤ} (h : GenStock E s) (v : ZVal E w) :
    GenStock E (fun i => shiftStock (w i) (s i)) :=
  ⟨h.pins.shiftBy v,h.free.shiftBy v⟩

def GenJob (E : Env) (s : E → Job) :=
  GenStock E (fun i => (s i).1) ∧ GenStock E (fun i => (s i).2)

def GenChain (E : Env) (f : E → ℕ) (J : E → ℕ → Job) :=
  ∀ {D : Env} (r : Into D E) (j : D → ℕ), Val D j → (∀ i, j i ≤ 2*f (r i)) →
    GenJob D (fun i => J (r i) (j i))

end BDR.Lower
