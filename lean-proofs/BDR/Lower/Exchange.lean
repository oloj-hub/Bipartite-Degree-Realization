import BDR.Lower.SwitchRun

/-! # An adjacent transposition preserves all the other data cells -/
namespace BDR.Lower
open Stroke

namespace Switch
variable {a : ℕ} {s t : State}

def core (a : ℕ) :=
  [Stroke.choose a false] ++ program.flatMap (code a) ++
    [copy (a+2) (a+5),copy a (a+2)]

private theorem begin_in (h : (Stroke.choose a false).step s t) :
    read a t ∈ initial (s (a+2)) (s (a+5)) := by
  have e := ((choose_iff _).mp h).2
  exact List.mem_map.mpr ⟨t a,mem_all _,by simp [read,e (a+2) (by omega),e (a+5) (by omega)]⟩

private theorem begin_all (a : ℕ) (s : State) :
    ∀ x ∈ initial (s (a+2)) (s (a+5)), ∃ v, (Stroke.choose a false).step s v ∧ read a v = x := by
  intro x hx
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨w,h,e⟩ := choose_ok (s := s) (a := a) (z := z) (d := false) (by simp)
  have f := ((choose_iff _).mp h).2
  exact ⟨w,h,by simp [read,e,f (a+2) (by omega),f (a+5) (by omega)]⟩

theorem core_out (h : Runs (core a) s t) :
    t (a+2) = s (a+5) ∧ t (a+5) = s (a+2) ∧ ∀ i, i < a ∨ a+5 < i → t i = s i := by
  rw [core,runs_append] at h
  obtain ⟨v,r,⟨w,c,d⟩⟩ := h
  obtain ⟨u,i,p⟩ := runs_append.mp r
  have f := runs_one.mp i
  obtain ⟨m,fix⟩ := pass program (begin_in f) p
  have mp := List.mem_eraseDups.mpr
    (List.mem_map_of_mem (f := fun z : Triple => (z.1,z.2.1)) m)
  rw [table,List.mem_singleton,Prod.mk.injEq] at mp
  obtain ⟨l,k⟩ := (copy_iff (by omega : a+2 ≤ a+5)).mp c
  obtain ⟨l',k'⟩ := (copy_iff (by omega : a ≤ a+2)).mp (runs_one.mp d)
  refine ⟨(l' _ (by omega) le_rfl).trans ((k _ (by omega)).trans mp.1),
    (k' _ (by omega)).trans ((l _ (by omega) le_rfl).trans mp.2),?_⟩
  intro j hj
  exact (k' _ (by omega)).trans ((k _ (by omega)).trans
    ((fix j hj).trans (((choose_iff _).mp f).2 j (by omega))))

theorem core_ok (a : ℕ) (s : State) : ∃ t, Runs (core a) s t := by
  have r := table (s (a+2)) (s (a+5))
  have m := List.mem_eraseDups.mp (r.symm ▸ List.mem_singleton_self (s (a+5),s (a+2)) :
    (s (a+5),s (a+2)) ∈ ((run program (initial (s (a+2)) (s (a+5)))).map
      (fun z => (z.1,z.2.1))).eraseDups)
  obtain ⟨x,hx,_⟩ := List.mem_map.mp m
  obtain ⟨v,w,i,p,_⟩ := lift program hx (begin_all a s)
  obtain ⟨u,e⟩ := copy_ok w (show a+2 ≤ a+5 by omega)
  obtain ⟨t,f⟩ := copy_ok u (show a ≤ a+2 by omega)
  exact ⟨t,runs_append.mpr ⟨w,runs_append.mpr ⟨v,runs_one.mpr i,p⟩,u,e,runs_one.mpr f⟩⟩

end Switch

def exchange (k : ℕ) := Switch.core (3*k)
def adjacent (k : ℕ) := Equiv.swap k (k+1)

theorem exchange_data {k : ℕ} {s t : State} (h : Runs (exchange k) s t) :
    data t = data s ∘ adjacent k := by
  obtain ⟨u,v,w⟩ := Switch.core_out h
  funext j
  simp only [Function.comp_apply,adjacent,Equiv.swap_apply_def,data]
  split
  · subst j
    rw [u,show 3*(k+1)+2 = 3*k+5 by omega]
  split
  · subst j
    rw [show 3*(k+1)+2 = 3*k+5 by omega,v]
  · exact w _ (by omega)

theorem exchange_bound {k n : ℕ} (kn : 3*k+5 < n) :
    ∀ p ∈ exchange k, p.Bound n := by
  intro p hp
  rw [exchange,Switch.core,List.mem_append,List.mem_append] at hp
  rcases hp with (h|h)|h
  · rw [List.mem_singleton] at h
    subst p
    simp [Bound,Stroke.choose]
    omega
  · obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp h
    cases q <;> simp [Switch.code,check,copy] at hq <;>
      first | (subst p; simp [Bound,Stroke.choose]; omega)
            | (rcases hq with rfl|rfl <;> simp [Bound] <;> omega)
  · simp at h
    rcases h with rfl|rfl <;> simp [Bound,copy] <;> omega

end BDR.Lower
