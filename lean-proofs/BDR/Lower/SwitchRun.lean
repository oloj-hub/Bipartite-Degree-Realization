import BDR.Lower.Stroke

/-! # Implementing the switch with adjacent meetings -/
namespace BDR.Lower

/-- Data cells have numbers 2, 5, 8, ... . The other cells are temporary. -/
def data (s : State) : State := fun j => s (3*j+2)

namespace Switch
open Op Stroke

def code (a : ℕ) : Op → List Stroke
  | H₀ => [Stroke.choose a true]
  | H₁ => [Stroke.choose (a+2) true]
  | H₂ => [Stroke.choose (a+5) true]
  | N₀ => check a (a+2)
  | N₁ => check (a+2) (a+5)

def read (a : ℕ) (s : State) : Triple := (s a, s (a+2), s (a+5))

variable {a : ℕ} {s t : State}

theorem hold {q : Op} (h : Runs (code a q) s t) (i : ℕ) (hi : i < a ∨ a+5 < i) :
    t i = s i := by
  cases q with
  | N₀ | N₁ => exact (check_out (by omega) h).2 i (by omega)
  | _ => exact ((choose_iff _).mp (runs_one.mp h)).2 i (by omega)

theorem next {q : Op} (h : Runs (code a q) s t) :
    read a t ∈ move q (read a s) := by
  cases q with
  | H₀ =>
    obtain ⟨ne,e⟩ := (choose_iff _).mp (runs_one.mp h)
    exact List.mem_map.mpr ⟨t a,mem_others.mpr (ne rfl),
      by simp [read,e (a+2) (by omega),e (a+5) (by omega)]⟩
  | H₁ =>
    obtain ⟨ne,e⟩ := (choose_iff _).mp (runs_one.mp h)
    exact List.mem_map.mpr ⟨t (a+2),mem_others.mpr (ne rfl),
      by simp [read,e a (by omega),e (a+5) (by omega)]⟩
  | H₂ =>
    obtain ⟨ne,e⟩ := (choose_iff _).mp (runs_one.mp h)
    exact List.mem_map.mpr ⟨t (a+5),mem_others.mpr (ne rfl),
      by simp [read,e a (by omega),e (a+2) (by omega)]⟩
  | N₀ | N₁ =>
    obtain ⟨ne,e⟩ := check_out (by omega) h
    simp [move,read,ne,e a (by omega),e (a+2) (by omega),e (a+5) (by omega)]

theorem possible {q : Op} {p : Triple} (h : p ∈ move q (read a s)) :
    ∃ t, Runs (code a q) s t ∧ read a t = p := by
  cases q with
  | H₀ =>
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    obtain ⟨t,d,e⟩ := choose_ok (s := s) (a := a) (d := true) (z := z) (fun _ => mem_others.mp hz)
    have f := ((choose_iff _).mp d).2
    exact ⟨t,runs_one.mpr d,by simp [read,e,f (a+2) (by omega),f (a+5) (by omega)]⟩
  | H₁ =>
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    obtain ⟨t,d,e⟩ := choose_ok (s := s) (a := a+2) (d := true) (z := z) (fun _ => mem_others.mp hz)
    have f := ((choose_iff _).mp d).2
    exact ⟨t,runs_one.mpr d,by simp [read,e,f a (by omega),f (a+5) (by omega)]⟩
  | H₂ =>
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    obtain ⟨t,d,e⟩ := choose_ok (s := s) (a := a+5) (d := true) (z := z) (fun _ => mem_others.mp hz)
    have f := ((choose_iff _).mp d).2
    exact ⟨t,runs_one.mpr d,by simp [read,e,f a (by omega),f (a+2) (by omega)]⟩
  | N₀ | N₁ =>
    simp only [move,read] at h
    split at h
    · contradiction
    · rename_i ne
      obtain ⟨t,d⟩ := check_ok (by omega) ne
      have f := (check_out (by omega) d).2
      exact ⟨t,d,by rw [List.mem_singleton.mp h]
                    simp [read,f a (by omega),f (a+2) (by omega),f (a+5) (by omega)]⟩

theorem pass (qs : List Op) {l : List Triple} (hs : read a s ∈ l)
    (h : Runs (qs.flatMap (code a)) s t) :
    read a t ∈ run qs l ∧ ∀ i, i < a ∨ a+5 < i → t i = s i := by
  induction qs generalizing s l with
  | nil =>
    change s = t at h
    exact ⟨h ▸ hs,fun _ _ => by rw [h]⟩
  | cons q qs ih =>
    rw [List.flatMap_cons,runs_append] at h
    obtain ⟨v,u,w⟩ := h
    obtain ⟨e,f⟩ := ih (l := (l.flatMap (move q)).eraseDups)
      (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,hs,next u⟩)) w
    exact ⟨e,fun i hi => (f i hi).trans (hold u i hi)⟩

theorem lift (qs : List Op) {l : List Triple} {p : Triple} (h : p ∈ run qs l)
    {P : State → Prop} (start : ∀ x ∈ l, ∃ s, P s ∧ read a s = x) :
    ∃ s t, P s ∧ Runs (qs.flatMap (code a)) s t ∧ read a t = p := by
  induction qs generalizing l P with
  | nil =>
    obtain ⟨s,h,e⟩ := start p h
    exact ⟨s,s,h,rfl,e⟩
  | cons q qs ih =>
    have v (x) (hx : x ∈ (l.flatMap (move q)).eraseDups) :
        ∃ t, (∃ s, P s ∧ Runs (code a q) s t) ∧ read a t = x := by
      obtain ⟨y,hy,e⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hx)
      obtain ⟨s,f,rfl⟩ := start y hy
      obtain ⟨t,d,b⟩ := possible e
      exact ⟨t,⟨s,f,d⟩,b⟩
    obtain ⟨u,t,⟨s,w,c⟩,d,e⟩ := ih h v
    exact ⟨s,t,w,by rw [List.flatMap_cons,runs_append]; exact ⟨u,c,d⟩,e⟩

end Switch
end BDR.Lower
