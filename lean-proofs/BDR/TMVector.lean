import BDR.TMStrings

/-! # Lists of words and bounded tabulation -/

namespace BDR.Machine

theorem vec_append (a b : List Word) : vec (a ++ b) = vec a ++ vec b := by
  induction a <;> simp_all [pair]

theorem vec_eq_nil {a : List Word} : vec a = [] ↔ a = [] := by
  cases a <;> simp [pair]

theorem vec_count (a : List Word) : a.length ≤ (vec a).length := by
  induction a <;> simp_all; omega

theorem vec_mem {x : Word} {a : List Word} (mem : x ∈ a) :
    x.length ≤ (vec a).length := by
  induction a with
  | nil => contradiction
  | cons y a ih =>
    rw [vec_cons,pair_length]
    rcases List.mem_cons.mp mem with rfl|h
    · omega
    · have := ih h; omega

theorem vec_drop (a : List Word) (t : ℕ) :
    (vec (a.drop t)).length ≤ (vec a).length := by
  have := vec_append (a.take t) (a.drop t)
  rw [List.take_append_drop] at this
  rw [this,List.length_append]
  omega

theorem vec_bound (a : List Word) {u : ℕ} (hu : ∀ x ∈ a, x.length ≤ u) :
    (vec a).length ≤ (2*u+1)*a.length := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have hx := hu x (by simp)
    have h := ih (fun z hz => hu z (List.mem_cons_of_mem _ hz))
    rw [vec_cons,pair_length,List.length_cons,Nat.mul_succ]
    omega

variable {E D : Env} {n : E → ℕ} {L : E → List Word}

theorem Can.vecTail (h : Can E (fun i => vec (L i))) :
    Can E (fun i => vec (L i).tail) := by
  apply (h.empty.iff (fun i => vec_eq_nil)).split
  · intro D p empty
    exact (Can.zero _).congr (by intro i; rw [empty i]; rfl)
  · intro D p ne
    let x (i : D) := (L (p i)).headD []
    have v : Can D (fun i => pair (x i) (vec (L (p i)).tail)) :=
      (h.pull p).congr (by
        intro i
        unfold x
        cases eq : L (p i)
        · exact (ne i eq).elim
        · rfl)
    exact v.right

theorem Can.vecDrop (h : Can E (fun i => vec (L i))) (m : Val E n) :
    Can E (fun i => vec ((L i).drop (n i))) :=
  Can.iter (fun i t => vec ((L i).drop t)) m (by simpa using h)
    ⟨_,h.size,fun i t _ => vec_drop _ _⟩ (fun _ _ _ _ p =>
      p.vecTail.congr (fun _ => congrArg vec List.tail_drop))

theorem Can.vecLength (h : Can E (fun i => vec (L i))) :
    Val E (fun i => (L i).length) := by
  apply Val.cutoff h.length (fun _ => vec_count _)
  intro D r t v _
  exact ((h.pull r).vecDrop v).empty.not.iff (fun i => by
    rw [vec_eq_nil,List.drop_eq_nil_iff,not_le])

theorem Can.vecGet (h : Can E (fun i => vec (L i))) (m : Val E n)
    (lt : ∀ i, n i < (L i).length) : Can E (fun i => (L i)[n i]'(lt i)) := by
  have a : Can E (fun i => pair ((L i)[n i]'(lt i)) (vec ((L i).drop (n i+1)))) :=
    (h.vecDrop m).congr (by intro i; rw [List.drop_eq_getElem_cons (lt i)]; rfl)
  exact a.left

def tab {n : ℕ} (f : Fin n → Word) := vec (List.ofFn f)

theorem Can.tabGet {f : ∀ i, Fin (n i) → Word} (h : Can E (fun i => tab (f i)))
    {j : ∀ i, Fin (n i)} (m : Val E (fun i => (j i).val)) :
    Can E (fun i => f i (j i)) := by
  unfold tab at h
  exact (h.vecGet m (by simp)).congr (by intro i; simp)

theorem Can.tabulate (size : Val E n) (f : ∀ i, Fin (n i) → Word)
    (body : ∀ {D : Env} (r : Into D E) (j : ∀ i, Fin (n (r i))),
      Val D (fun i => (j i).val) → Can D (fun i => f (r i) (j i))) :
    Can E (fun i => tab (f i)) := by
  let J := Σ i : E, Fin (n i)
  let inner (j : J) := pair (num j.2.val) (E.arg j.1)
  have fit : Poly (fun j : J => E.base j.1) (fun j => (inner j).length) := by
    apply (((((Poly.const 2).mul size.small).add (Poly.const 1)).add E.fit).sub
      (fun j : J => j.1)).mono
    intro j
    have := j.2.isLt
    simp only [inner,pair_length,num_length]
    omega
  let D : Env := ⟨J,fun j => E.base j.1,inner,fit⟩
  have arg : Can D (fun j : J => pair (num j.2.val) (E.arg j.1)) := Can.arg D
  let r : Into D E := ⟨fun j => j.1,fun _ => rfl,arg.right⟩
  obtain ⟨k,hk⟩ := (body r (fun j => j.2) arg.left).size
  have bound (i : E) : (tab (f i)).length ≤ (2*(E.base i+2)^k+1)*n i := by
    unfold tab
    refine (vec_bound _ (u := (E.base i+2)^k) ?_).trans (by rw [List.length_ofFn])
    intro w hw
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    exact hk ⟨i,j⟩
  have last := Can.iter (fun i t => vec ((List.ofFn (f i)).drop (n i - t))) size
    ((Can.zero _).congr (by intro i; symm; simp [vec_eq_nil,List.drop_eq_nil_iff]))
    ⟨_,((((Poly.const 2).mul (Poly.pow_base k)).add (Poly.const 1)).mul size.small),
      fun i _ _ => (vec_drop _ _).trans (bound i)⟩ (by
    intro D p t ht lt prev
    let j (i : D) : Fin (n (p i)) := ⟨n (p i)-t i-1,by have := lt i; omega⟩
    have next := body p j (((size.pull p).sub ht).pred)
    apply (next.join prev).congr
    intro i
    have := lt i
    have ok : n (p i) - (t i+1) < (List.ofFn (f (p i))).length := by
      rw [List.length_ofFn]; omega
    rw [List.drop_eq_getElem_cons ok,vec_cons,List.getElem_ofFn,
      show n (p i) - (t i + 1) + 1 = n (p i)-t i by omega]
    rfl)
  simpa only [Nat.sub_self,List.drop_zero,tab] using last

end BDR.Machine
