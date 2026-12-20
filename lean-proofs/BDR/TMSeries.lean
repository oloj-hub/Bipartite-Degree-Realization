import BDR.TMVector

/-! # Uniform list computations on dependent families of inputs -/

namespace BDR.Machine

def serial {α : Type} (e : α → Word) (l : List α) := vec (l.map e)

@[simp] theorem serial_nil {α : Type} (e : α → Word) : serial e [] = [] := rfl
@[simp] theorem serial_cons {α : Type} (e : α → Word) (x : α) (l : List α) :
    serial e (x::l) = pair (e x) (serial e l) := rfl

theorem serial_append {α : Type} (e : α → Word) (l m : List α) :
    serial e (l ++ m) = serial e l ++ serial e m := by
  simp [serial,vec_append]

theorem serial_bound {α : Type} {m : ℕ} (e : α → Word) (l : List α)
    (b : ∀ x ∈ l, (e x).length ≤ m) :
    (serial e l).length ≤ (2*m+1)*l.length := by
  apply (vec_bound _ (u := m) ?_).trans
  · rw [List.length_map]
  · intro y h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact b x hx

theorem serial_suffix {α : Type} (e : α → Word) {l m : List α} (h : l <:+ m) :
    (serial e l).length ≤ (serial e m).length := by
  obtain ⟨s,rfl⟩ := h
  rw [serial_append,List.length_append]
  omega

def Series (E : Env) {A : E → Type} (e : ∀ i, A i → Word) (l : ∀ i, List (A i)) : Prop :=
  Can E (fun i => serial (e i) (l i))

variable {E D : Env} {A B : E → Type} {e : ∀ i, A i → Word} {l m : ∀ i, List (A i)}

namespace Series

theorem can (h : Series E e l) : Can E (fun i => serial (e i) (l i)) := h

theorem pull (h : Series E e l) (r : Into D E) :
    Series D (fun i => e (r i)) (fun i => l (r i)) := h.can.pull r

theorem congr (h : Series E e l) (he : ∀ i, l i = m i) : Series E e m := funext he ▸ h

theorem length (h : Series E e l) : Val E (fun i => (l i).length) := by
  have v := h.can
  unfold serial at v
  simpa using v.vecLength

theorem isNil (h : Series E e l) : Check E (fun i => l i = []) :=
  h.can.empty.iff (by intro; simp [serial,vec_eq_nil])

theorem get (h : Series E e l) (j : ∀ i, Fin (l i).length) (hj : Val E (fun i => (j i).val)) :
    Can E (fun i => e i ((l i).get (j i))) := by
  have v := h.can
  unfold serial at v
  exact (v.vecGet hj (by simp)).congr (by intro; simp)

theorem nil (E : Env) {A : E → Type} (e : ∀ i, A i → Word) :
    Series E e (fun _ => []) := Can.zero _

theorem cons {x : ∀ i, A i} (h : Series E e l) (k : Can E (fun i => e i (x i))) :
    Series E e (fun i => x i :: l i) := k.join h.can

theorem append (h : Series E e l) (k : Series E e m) :
    Series E e (fun i => l i ++ m i) :=
  (h.can.append k.can).congr (fun _ => (serial_append _ _ _).symm)

theorem map (h : Series E e l) (b : ∀ i, B i → Word) (f : ∀ i, A i → B i)
    (body : ∀ {D : Env} (r : Into D E) (x : ∀ i, A (r i)), (∀ i, x i ∈ l (r i)) →
      Can D (fun i => e (r i) (x i)) → Can D (fun i => b (r i) (f (r i) (x i)))) :
    Series E b (fun i => (l i).map (f i)) := by
  have p := Can.tabulate h.length (fun i j => b i (f i ((l i).get j)))
    (fun r j hj => body r _ (fun _ => List.get_mem _ _) ((h.pull r).get j hj))
  apply p.congr
  intro i
  unfold serial tab
  congr 1
  apply List.ext_getElem (by simp)
  intro i h k
  simp

/-- Iteration over a list from right to left. The bound only concerns
the accumulator values attained on suffixes of the input list. -/
theorem fold (h : Series E e l) (f : ∀ i, List (A i) → Word)
    (init : Can E (fun i => f i []))
    {u : E → ℕ} (hu : Small E u) (bound : ∀ i t, t <:+ l i → (f i t).length ≤ u i)
    (step : ∀ {D : Env} (r : Into D E) (x : ∀ i, A (r i)) (t : ∀ i, List (A (r i))),
      (∀ i, x i :: t i <:+ l (r i)) → Can D (fun i => e (r i) (x i)) →
      Series D (fun i => e (r i)) t → Can D (fun i => f (r i) (t i)) →
      Can D (fun i => f (r i) (x i :: t i))) : Can E (fun i => f i (l i)) := by
  have iter := Can.iter (fun i k => f i ((l i).drop ((l i).length - k))) h.length
    (by simpa using init) ⟨_,hu,fun i _ _ => bound _ _ (List.drop_suffix _ _)⟩ (by
    intro D p k hk lt prev
    let j (i : D) : Fin (l (p i)).length := ⟨(l (p i)).length - k i - 1,by have := lt i; omega⟩
    let x i := (l (p i)).get (j i)
    let t i := (l (p i)).drop ((l (p i)).length - k i)
    have eq (i) : x i :: t i = (l (p i)).drop ((l (p i)).length - (k i + 1)) := by
      have := lt i
      rw [List.drop_eq_getElem_cons (by omega : (l (p i)).length - (k i+1) < (l (p i)).length),
        show (l (p i)).length - (k i+1)+1 = (l (p i)).length - k i by omega]
      rfl
    have xs := h.pull p
    have idx := xs.length.sub hk
    have ht : Series D (fun i => e (p i)) t := by
      have a := xs.can
      unfold serial at a
      exact (a.vecDrop idx).congr (y := fun i => serial (e (p i)) (t i))
        (by intro; simp only [serial,t,List.map_drop])
    exact (step p x t (by intro i; rw [eq]; exact List.drop_suffix _ _)
      (xs.get j idx.pred) ht prev).congr (fun i => congrArg (f (p i)) (eq i)))
  simpa using iter

end Series
end BDR.Machine
