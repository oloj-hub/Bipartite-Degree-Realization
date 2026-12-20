import BDR.TMSeries

/-! # List generation, filtering and quantification -/

namespace BDR.Machine

variable {E D : Env} {A B : E → Type} {e : ∀ i, A i → Word} {l : ∀ i, List (A i)}

private theorem flatten_length {α : Type} (b : α → Word) (L : List (List α)) :
    (serial b L.flatten).length ≤ (serial (serial b) L).length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatten_cons,serial_append,List.length_append,serial_cons,pair_length]
    omega

theorem Series.flatten {l : ∀ i, List (List (A i))}
    (h : Series E (fun i => serial (e i)) l) :
    Series E e (fun i => (l i).flatten) := by
  apply h.fold (fun i t => serial (e i) t.flatten) (Can.zero _) h.can.size
    (fun _ _ ht => (flatten_length _ _).trans (serial_suffix _ ht))
  intro D r x t _ a _ b
  exact (a.append b).congr (by intro; rw [List.flatten_cons,serial_append])

theorem Series.flatMap (h : Series E e l) (b : ∀ i, B i → Word) (f : ∀ i, A i → List (B i))
    (body : ∀ {D : Env} (r : Into D E) (x : ∀ i, A (r i)), (∀ i, x i ∈ l (r i)) →
      Can D (fun i => e (r i) (x i)) →
      Series D (fun i => b (r i)) (fun i => f (r i) (x i))) :
    Series E b (fun i => (l i).flatMap (f i)) := by
  have v := h.map (B := fun i => List (B i)) (fun i => serial (b i)) f body
  exact v.flatten.congr (by intro; rw [List.flatMap_def])

def pick {α : Type} (p : α → Prop) [DecidablePred p] (x : α) : List α := if p x then [x] else []

private theorem pick_filter {α : Type} (p : α → Prop) [DecidablePred p] (l : List α) :
    l.flatMap (pick p) = l.filter (fun x => decide (p x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.filter_cons,ih]
    unfold pick
    by_cases h : p x <;> simp [h]

theorem Series.filter (h : Series E e l) (P : ∀ i, A i → Prop) [∀ i, DecidablePred (P i)]
    (body : ∀ {D : Env} (r : Into D E) (x : ∀ i, A (r i)), (∀ i, x i ∈ l (r i)) →
      Can D (fun i => e (r i) (x i)) → Check D (fun i => P (r i) (x i))) :
    Series E e (fun i => (l i).filter (fun x => decide (P i x))) := by
  have run : Series E e (fun i => (l i).flatMap (pick (P i))) := by
    apply h.flatMap
    intro D r x mem val
    have c := body r x mem val
    exact (c.ite (val.join (Can.zero D)) (Can.zero D)).congr
      (y := fun i => serial (e (r i)) (pick (P (r i)) (x i)))
      (by intro i; unfold pick; split <;> rfl)
  exact run.congr (fun _ => pick_filter _ _)

theorem Series.any (h : Series E e l) (P : ∀ i, A i → Prop)
    (body : ∀ {D : Env} (r : Into D E) (x : ∀ i, A (r i)), (∀ i, x i ∈ l (r i)) →
      Can D (fun i => e (r i) (x i)) → Check D (fun i => P (r i) (x i))) :
    Check E (fun i => ∃ x ∈ l i, P i x) := by
  classical
  apply (h.filter P body).isNil.not.iff
  intro i
  simp

theorem Series.all (h : Series E e l) (P : ∀ i, A i → Prop)
    (body : ∀ {D : Env} (r : Into D E) (x : ∀ i, A (r i)), (∀ i, x i ∈ l (r i)) →
      Can D (fun i => e (r i) (x i)) → Check D (fun i => P (r i) (x i))) :
    Check E (fun i => ∀ x ∈ l i, P i x) :=
  (h.any (fun i x => ¬P i x)
    (fun r x hx a => (body r x hx a).not)).not.iff (by intro; simp)

theorem Series.finRange {n : E → ℕ} (v : Val E n) :
    Series E (fun i (x : Fin (n i)) => num x.val) (fun i => List.finRange (n i)) := by
  have a := Can.tabulate v (fun _ x => num x.val) (fun _ _ h => h.can)
  apply a.congr
  intro i
  simp [List.finRange,serial,tab,List.map_ofFn,Function.comp_def]

theorem Val.anyFin {n : E → ℕ} (v : Val E n) (P : ∀ i, Fin (n i) → Prop)
    (body : ∀ {D : Env} (r : Into D E) (x : ∀ i, Fin (n (r i))),
      Val D (fun i => (x i).val) → Check D (fun i => P (r i) (x i))) :
    Check E (fun i => ∃ x, P i x) :=
  ((Series.finRange v).any P (fun r x _ => body r x)).iff (by simp)

theorem Val.allFin {n : E → ℕ} (v : Val E n) (P : ∀ i, Fin (n i) → Prop)
    (body : ∀ {D : Env} (r : Into D E) (x : ∀ i, Fin (n (r i))),
      Val D (fun i => (x i).val) → Check D (fun i => P (r i) (x i))) :
    Check E (fun i => ∀ x, P i x) :=
  ((Series.finRange v).all P (fun r x _ => body r x)).iff (by simp)

end BDR.Machine
