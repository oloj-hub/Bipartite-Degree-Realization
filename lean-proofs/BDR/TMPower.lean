import BDR.TMPool
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

/-!
# Listing every word of a given length

Each round prepends one letter in all possible ways. There are no
duplicate words. The full word count plus one bounds every intermediate
count, even when the alphabet is empty.
-/

namespace BDR.Machine

variable {α : Type}

def arrayWord (e : α → Word) {n : ℕ} (x : Fin n → α) : Word := tab (fun i => e (x i))

def words (l : List α) : (n : ℕ) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n+1 => l.flatMap fun a => (words l n).map fun f => Fin.cons (α := fun _ => α) a f

theorem words_mem {l : List α} (h : ∀ a, a ∈ l) (k : ℕ) (x : Fin k → α) : x ∈ words l k := by
  induction k with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [words]
    exact List.mem_flatMap.mpr ⟨x 0,h _,List.mem_map.mpr
      ⟨Fin.tail x,ih _,Fin.cons_self_tail x⟩⟩

theorem words_nodup {l : List α} (h : l.Nodup) (k : ℕ) : (words l k).Nodup := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words]
    apply List.nodup_flatMap.mpr
    refine ⟨fun x _ => ih.map (fun _ _ e => (Fin.cons_inj.mp e).2),h.imp ?_⟩
    intro a b ne
    apply List.disjoint_left.mpr
    intro z ha hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,e⟩ := List.mem_map.mp hb
    exact ne (Fin.cons_inj.mp e).1.symm

theorem enum_length [Fintype α] {l : List α} (nd : l.Nodup) (h : ∀ a, a ∈ l) :
    l.length = Fintype.card α := by
  classical
  have e : l.toFinset = Finset.univ := by ext; simp [h]
  rw [← List.toFinset_card_of_nodup nd,e,Finset.card_univ]

private theorem words_bound [Fintype α] {l : List α} (nd : l.Nodup) (h : ∀ a, a ∈ l)
    {n k : ℕ} (lt : k < n) (e : α → Word) :
    (serial (arrayWord e) (words l k)).length ≤
      (2*((2*(serial e l).length+1)*n)+1) * (Fintype.card (Fin n → α)+1) := by
  apply (serial_bound (arrayWord e) _ (m := (2*(serial e l).length+1)*n) ?_).trans
  · apply Nat.mul_le_mul_left
    rw [enum_length (words_nodup nd k) (words_mem h k), Fintype.card_fun,
      Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    by_cases a : Fintype.card α = 0
    · rw [a]
      cases k <;> simp [Nat.zero_pow (by omega : 0 < n)]
    · exact (Nat.pow_le_pow_right (by omega) lt.le).trans (Nat.le_succ _)
  · intro x _
    apply (vec_bound _ (u := (serial e l).length) ?_).trans
    · rw [List.length_ofFn]
      exact Nat.mul_le_mul_left _ lt.le
    · intro y hy
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
      exact vec_mem (List.mem_map_of_mem (h _))

theorem array_cons (e : α → Word) {n : ℕ} (x : α) (f : Fin n → α) :
    arrayWord e (Fin.cons (α := fun _ => α) x f) = pair (e x) (arrayWord e f) := by
  simp [arrayWord,tab,List.ofFn_succ]

variable {E : Env} {n : E → ℕ} {A : E → Type} {e : ∀ i, A i → Word}

/-- No enumeration instance is executed as a primitive. The finite
cardinality is used solely in the proof of the space bound. -/
theorem Pool.power [∀ i, Fintype (A i)] (h : Pool E e) (k : Val E n)
    (bound : Small E (fun i => Fintype.card (Fin (n i) → A i))) :
    Pool E (fun i (x : Fin (n i) → A i) => arrayWord (e i) x) := by
  obtain ⟨l,a,nd,m⟩ := h
  refine ⟨fun i => words (l i) (n i),?_,fun _ => words_nodup (nd _) _,fun _ => words_mem (m _) _⟩
  let f (i : E) (t : ℕ) := serial (arrayWord (e i)) (words (l i) t)
  have small := (((Poly.const 2).mul ((((Poly.const 2).mul a.can.size).add
    (Poly.const 1)).mul k.small)).add (Poly.const 1)).mul (bound.add (Poly.const 1))
  refine Can.iter f k ?_ ⟨_,small,fun i t ht => words_bound (nd i) (m i) ht _⟩ ?_
  · exact (Can.zero _).join (Can.zero _)
  intro D p t _ _ prev
  have u : Series D (fun i (x : Fin (t i) → A (p i)) => arrayWord (e (p i)) x)
      (fun i => words (l (p i)) (t i)) := prev
  have next : Series D (fun i (x : Fin (t i+1) → A (p i)) => arrayWord (e (p i)) x)
      (fun i => words (l (p i)) (t i+1)) := by
    simp only [words]
    apply (a.pull p).flatMap
    intro F r x _ hx
    apply (u.pull r).map
    intro G s y _ hy
    exact ((hx.pull s).join hy).congr (fun _ => (array_cons _ _ _).symm)
  exact next

end BDR.Machine
