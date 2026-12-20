import BDR.TMDecision
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Card

/-! # Generating finite alphabets without duplicates

A pool is a machine-computable enumeration of an entire type.
For dependent products and sums we keep the encodings explicit.
-/

namespace BDR.Machine

def Pool (E : Env) {A : E → Type} (e : ∀ i, A i → Word) : Prop :=
  ∃ l, Series E e l ∧ (∀ i, (l i).Nodup) ∧ ∀ i x, x ∈ l i

def optionWord {α : Type} (e : α → Word) : Option α → Word
  | none => []
  | some a => pair (e a) []

def prodWord {α β : Type} (e : α → Word) (f : β → Word) (x : α × β) :=
  pair (e x.1) (f x.2)

namespace Pool

variable {E D : Env} {A B : E → Type} {e : ∀ i, A i → Word} {f : ∀ i, B i → Word}

theorem pull (h : Pool E e) (r : Into D E) : Pool D (fun i => e (r i)) := by
  obtain ⟨l,c,u,m⟩ := h
  exact ⟨fun i => l (r i),c.pull r,fun i => u _,fun i => m _⟩

theorem any (h : Pool E e) (P : ∀ i, A i → Prop)
    (body : ∀ {D : Env} (r : Into D E) (x : ∀ i, A (r i)),
      Can D (fun i => e (r i) (x i)) → Check D (fun i => P (r i) (x i))) :
    Check E (fun i => ∃ x, P i x) := by
  obtain ⟨l,a,_,m⟩ := h
  exact (a.any P (fun r x _ => body r x)).iff (by simp [m])

theorem all (h : Pool E e) (P : ∀ i, A i → Prop)
    (body : ∀ {D : Env} (r : Into D E) (x : ∀ i, A (r i)),
      Can D (fun i => e (r i) (x i)) → Check D (fun i => P (r i) (x i))) :
    Check E (fun i => ∀ x, P i x) := by
  obtain ⟨l,a,_,m⟩ := h
  exact (a.all P (fun r x _ => body r x)).iff (by simp [m])

theorem transfer (h : Pool E e) (f : ∀ i, B i → Word) (g : ∀ i, A i → B i)
    (bij : ∀ i, Function.Bijective (g i))
    (body : ∀ {D : Env} (r : Into D E) (x : ∀ i, A (r i)),
      Can D (fun i => e (r i) (x i)) → Can D (fun i => f (r i) (g (r i) (x i)))) :
    Pool E f := by
  obtain ⟨l,a,u,m⟩ := h
  refine ⟨_,a.map f g (fun r x _ => body r x),fun i => (u i).map (bij i).1,?_⟩
  intro i x
  obtain ⟨y,rfl⟩ := (bij i).2 x
  exact List.mem_map.mpr ⟨y,m i y,rfl⟩

theorem fin {n : E → ℕ} (h : Val E n) : Pool E (fun i x => num (x : Fin (n i)).val) :=
  ⟨_,Series.finRange h, fun _ => List.nodup_finRange _, fun _ => List.mem_finRange⟩

theorem bool (E : Env) : Pool E (fun _ => flag) :=
  ⟨fun _ => [false,true],Can.fixed E _,by simp,by intro i x; cases x <;> simp⟩

theorem option (h : Pool E e) : Pool E (fun i => optionWord (e i)) := by
  obtain ⟨l,a,u,m⟩ := h
  have k := a.map (B := fun i => Option (A i)) (fun i => optionWord (e i))
    (fun _ => some) (fun r x _ val => val.join (Can.zero _))
  refine ⟨fun i => none :: (l i).map some,k.cons (Can.zero _),?_,?_⟩
  · intro i
    exact List.nodup_cons.mpr ⟨by simp,(u i).map (fun _ _ h => Option.some.inj h)⟩
  · intro i x
    cases x <;> simp [m]

theorem prod (h : Pool E e) (k : Pool E f) : Pool E (fun i => prodWord (e i) (f i)) := by
  obtain ⟨l,a,u,m⟩ := h
  obtain ⟨l',b,u',m'⟩ := k
  refine ⟨fun i => (l i).flatMap (fun x => (l' i).map (Prod.mk x)),?_,?_,?_⟩
  · apply a.flatMap
    intro D r x _ hx
    apply (b.pull r).map
    intro F s y _ hy
    exact (hx.pull s).join hy
  · intro i
    apply List.nodup_flatMap.mpr
    refine ⟨fun x _ => (u' i).map (fun _ _ e => (Prod.mk.inj e).2), (u i).imp ?_⟩
    intro x y ne
    apply List.disjoint_left.mpr
    intro z hx hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,eq⟩ := List.mem_map.mp hy
    exact ne (Prod.mk.inj eq).1.symm
  · rintro i ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨x,m i x,List.mem_map.mpr ⟨y,m' i y,rfl⟩⟩

theorem elements {l : ∀ i, List (A i)} (_a : Series E e l) (m : ∀ i x, x ∈ l i) :
    ∀ i x, (e i x).length ≤ (serial (e i) (l i)).length :=
  fun i x => vec_mem (List.mem_map_of_mem (m i x))

theorem subtype {l : ∀ i, List (A i)} (a : Series E e l)
    (nd : ∀ i, (l i).Nodup) (P : ∀ i, A i → Prop)
    (mem : ∀ i x, x ∈ l i ↔ P i x) :
    Pool E (fun i (x : Subtype (P i)) => e i x.val) := by
  let L (i : E) := (l i).attachWith (P i) (fun x => (mem i x).mp)
  refine ⟨L,?_,?_,fun i x => (List.mem_attachWith _ _).mpr ((mem i _).mpr x.property)⟩
  · apply a.can.congr
    intro i
    simp only [L, serial,List.map_subtype (f := fun x : Subtype (P i) => e i x.val) (g := e i) (fun _ _ => rfl),
      List.unattach_attachWith]
  · intro i
    apply List.Nodup.of_map Subtype.val
    change (L i).unattach.Nodup
    rw [show (L i).unattach = l i from List.unattach_attachWith]
    exact nd i

theorem sigma {B : ∀ i, A i → Type} (h : Pool E e)
    (f : ∀ i x, B i x → Word)
    (k : ∀ {D : Env} (r : Into D E) (x : ∀ i, A (r i)),
      Can D (fun i => e (r i) (x i)) → Pool D (fun i => f (r i) (x i))) :
    Pool E (fun i (z : Sigma (B i)) => pair (e i z.1) (f i z.1 z.2)) := by
  obtain ⟨l,a,u,m⟩ := h
  let J := Σ i : E, A i
  let inner (j : J) := pair (e j.1 j.2) (E.arg j.1)
  have fit : Poly (fun j : J => E.base j.1) (fun j => (inner j).length) := by
    apply (((((Poly.const 2).mul a.can.size).add (Poly.const 1)).add E.fit).sub
      (fun j : J => j.1)).mono
    intro j
    have := elements a m j.1 j.2
    simp only [inner,pair_length]
    omega
  let D : Env := ⟨J,fun j => E.base j.1,inner,fit⟩
  have arg : Can D (fun j : J => pair (e j.1 j.2) (E.arg j.1)) := Can.arg D
  let p : Into D E := ⟨fun j => j.1,fun _ => rfl,arg.right⟩
  obtain ⟨l',a',u',m'⟩ := k p (fun j => j.2) arg.left
  let L (i : E) (x : A i) : List (Sigma (B i)) :=
    (l' ⟨i,x⟩).map (Sigma.mk x)
  refine ⟨fun i => (l i).flatMap (L i),?_,?_,?_⟩
  · apply a.flatMap
    intro F r x _ hx
    let q : Into F D := ⟨fun i => ⟨r i,x i⟩,r.base,hx.join r.arg⟩
    exact (a'.pull q).map (B := fun i => Sigma (B (r i))) _ (fun i => Sigma.mk (x i))
      (fun s _ _ hy => (hx.pull s).join hy)
  · intro i
    apply List.nodup_flatMap.mpr
    refine ⟨fun x _ => (u' ⟨i,x⟩).map (fun _ _ eq => eq_of_heq (Sigma.mk.inj eq).2),
      (u i).imp ?_⟩
    intro x y ne
    apply List.disjoint_left.mpr
    intro z hx hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,eq⟩ := List.mem_map.mp hy
    exact ne (Sigma.mk.inj eq).1.symm
  · rintro i ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨x,m i x,List.mem_map.mpr ⟨y,m' ⟨i,x⟩ y,rfl⟩⟩

end Pool
end BDR.Machine
