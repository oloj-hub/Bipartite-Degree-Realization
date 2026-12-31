import BDR.Lower.Integers
import BDR.Lower.Enlarge

/-!
# Generating a multiset

A witness is one program that prints an enumeration, with repetitions.
The order may depend on the input, and the proof only uses the multiset.
-/

namespace BDR.Lower
open BDR.Machine

def Gen (E : Env) (f : E → Bag) : Prop :=
  ∃ l : E → List ℤ, Series E (fun _ => signed) l ∧ ∀ i, (l i : Bag) = f i

namespace Gen
variable {E D : Env} {f g : E → Bag} {x y : E → ℤ}

theorem pull (a : Gen E f) (r : Into D E) : Gen D (fun i => f (r i)) := by
  obtain ⟨l,h,e⟩ := a
  exact ⟨_,h.pull r,fun i => e (r i)⟩

theorem congr (a : Gen E f) (h : ∀ i, f i = g i) : Gen E g := funext h ▸ a

theorem zero (E : Env) : Gen E (fun _ => 0) :=
  ⟨_,Series.nil _ _,fun _ => rfl⟩

theorem single (a : ZVal E x) : Gen E (fun i => {x i}) :=
  ⟨_, (Series.nil _ _).cons (x := x) a.can, fun _ => rfl⟩

theorem rep (a : ZVal E x) (b : ZVal E y) : Gen E (fun i => copies (x i) (y i)) := by
  have h := (Series.finRange a.pos).map (fun _ => signed) (fun i _ => y i)
    (fun r _ _ _ => (b.pull r).can)
  exact ⟨_, h, fun i => by simp [List.map_const', copies, Multiset.coe_replicate]⟩

theorem add (a : Gen E f) (b : Gen E g) : Gen E (fun i => f i + g i) := by
  obtain ⟨l,h,e⟩ := a
  obtain ⟨m,k,d⟩ := b
  exact ⟨_, h.append k, fun i => by dsimp only; rw [← e i, ← d i, Multiset.coe_add]⟩

theorem size (a : Gen E f) : ZVal E (fun i => num (f i)) := by
  obtain ⟨l,h,e⟩ := a
  exact (ZVal.nat h.length).congr (fun i => by simp [← e i,num])

theorem map (a : Gen E f) (u : E → ℤ → ℤ)
    (body : ∀ {D : Env} (r : Into D E) (t : D → ℤ), (∀ i, t i ∈ f (r i)) →
      ZVal D t → ZVal D (fun i => u (r i) (t i))) :
    Gen E (fun i => (f i).map (u i)) := by
  obtain ⟨l,h,e⟩ := a
  refine ⟨_, h.map (fun _ => signed) u ?_, fun i => by dsimp only; rw [← e i, Multiset.map_coe]⟩
  intro D r t ht vt
  exact (body r t (fun i => by rw [← e]; exact ht i) (ZVal.of_can vt)).can

theorem shiftBy (v : ZVal E x) (h : Gen E f) : Gen E (fun i => shift (x i) (f i)) :=
  h.map _ (fun r _ _ t => (v.pull r).add t)

theorem reverse (v : ZVal E x) (h : Gen E f) : Gen E (fun i => rev (x i) (f i)) :=
  h.map _ (fun r _ _ t => (v.pull r).sub t)

theorem total (a : Gen E f) : ZVal E (fun i => (f i).sum) := by
  obtain ⟨l,h,e⟩ := a
  have t := h.map (fun _ => Machine.num) (fun _ z => z.toNat)
    (fun _ _ _ h => (ZVal.of_can h).pos.can)
  have u := h.map (fun _ => Machine.num) (fun _ z => (-z).toNat)
    (fun _ _ _ h => (ZVal.of_can h).neg.can)
  apply ZVal.diff t.sum u.sum
  intro i
  rw [← e i, Multiset.sum_coe]
  generalize l i = m
  induction m with
  | nil => simp
  | cons z m ih =>
    simp only [List.sum_cons, List.map_cons, Nat.cast_add]
    omega

private def indexed {n : E → ℕ} (v : Val E n) : Env where
  I := Σ i, Fin (n i)
  base i := E.base i.1
  arg i := pair (E.arg i.1) (Machine.num i.2.val)
  fit := by
    have h := (((Poly.const 2).mul E.fit).add (Poly.const 1)).add v.small
    apply (h.sub (fun i : Σ i, Fin (n i) => i.1)).mono
    intro i
    rw [pair_length,num_length]
    exact Nat.add_le_add_left i.2.isLt.le _

private def up {n : E → ℕ} (v : Val E n) : Into (indexed v) E :=
  ⟨Sigma.fst, fun _ => rfl, Can.left (Can.arg (indexed v))⟩

private theorem flatten_sum {α : Type} (l : List α) (f : α → List ℤ) :
    (↑(l.flatMap f) : Bag) = (l.map (fun i => (↑(f i) : Bag))).sum := by
  induction l <;> simp_all [← Multiset.coe_add]

/-- Uniform bounded concatenation. The extended input includes the old word
and one counter, so that a single enumeration works for all indices. -/
theorem sumFin {n : E → ℕ} (v : Val E n) (F : ∀ i, Fin (n i) → Bag)
    (body : ∀ {D : Env} (r : Into D E) (t : ∀ i, Fin (n (r i))),
      Val D (fun i => (t i).val) → Gen D (fun i => F (r i) (t i))) :
    Gen E (fun i => ∑ j, F i j) := by
  have t : Val (indexed v) (fun i => i.2.val) := Can.right (Can.arg (indexed v))
  obtain ⟨l,h,e⟩ := body (up v) (fun i => i.2) t
  let L (i : E) (j : Fin (n i)) := l ⟨i,j⟩
  refine ⟨_, (Series.finRange v).flatMap (fun _ => signed) L ?_, ?_⟩
  · intro D r j _ hj
    let z : Into D (indexed v) := ⟨fun i => ⟨r i, j i⟩,r.base,r.arg.join hj⟩
    exact h.pull z
  · intro i
    rw [flatten_sum]
    have eq : (fun j => (↑(L i j) : Bag)) = F i := funext fun j => e ⟨i,j⟩
    rw [eq, ← List.sum_toFinset _ (List.nodup_finRange _)]
    have hu : (List.finRange (n i)).toFinset = Finset.univ := by ext; simp
    rw [hu]
end Gen
end BDR.Lower
