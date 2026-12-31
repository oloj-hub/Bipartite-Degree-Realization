import BDR.Lower.Color

/-! # Uniform generation of the graph and compression of vertex names -/

namespace BDR.Lower
open BDR.Machine

def edgeWord {α : Type} (e : α → Word) (a : α × α) := pair (e a.1) (e a.2)

namespace Color
open V
variable {E : Env} {k : E → ℕ} {x : E → Symbol}

def label : V → Word
  | T => pair (Machine.num 0) []
  | F => pair (Machine.num 1) []
  | B => pair (Machine.num 2) []
  | atom v b => pair (Machine.num 3) (b :: (v+1).bits)
  | slot k j => pair (Machine.num (j.val+4)) (Machine.num k)

theorem label_inj : Function.Injective label := by
  have ni : Function.Injective Nat.bits := Function.LeftInverse.injective binary_bits
  intro a b e
  cases a <;> cases b <;>
    simp only [label,pair_eq,num_injective.eq_iff,List.cons.injEq,ni.eq_iff] at e ⊢ <;>
    first | rfl | contradiction | (congr 1 <;> first | omega | tauto)

private theorem addEdge {x y : E → V} {l : E → Edges V}
    (a : Can E (fun i => label (x i))) (b : Can E (fun i => label (y i)))
    (t : Series E (fun _ => edgeWord label) l) :
    Series E (fun _ => edgeWord label) (fun i => (x i,y i) :: l i) :=
  t.cons (x := fun i => (x i,y i)) (a.join b)

private theorem computedSlot (v : Val E k) (j : Fin 5) :
    Can E (fun i => label (slot (k i) j)) :=
  (Can.fixed _ _).join v.can

private theorem litEdges {u : E → ℕ} {b : E → Bool}
    (v : Val E k) (a : Can E (fun i => b i :: (u i+1).bits)) :
    Series E (fun _ => edgeWord label) (fun i => localEdges (k i) (some (u i,b i))) := by
  have pos : Can E (fun i => label (atom (u i) true)) := (Can.fixed _ _).join (a.tail.push true)
  have neg : Can E (fun i => label (atom (u i) false)) := (Can.fixed _ _).join (a.tail.push false)
  have lit : Can E (fun i => label (atom (u i) (b i))) := (Can.fixed _ _).join a
  simp only [localEdges,acc]
  have Bc := Can.fixed E (label B)
  have s := computedSlot v.succ
  exact addEdge pos Bc <| addEdge neg Bc <| addEdge pos neg <|
    addEdge (s 0) Bc <| addEdge (s 1) Bc <| addEdge (s 0) (s 1) <|
    addEdge (s 2) (s 3) <| addEdge (s 3) (s 4) <| addEdge (s 2) (s 4) <|
    addEdge (s 2) (computedSlot v 0) <| addEdge (s 3) lit <| addEdge (s 4) (s 1) (Series.nil _ _)

theorem computedLocal (v : Val E k) (a : Can E (fun i => symbolWord (x i))) :
    Series E (fun _ => edgeWord label) (fun i => localEdges (k i) (x i)) := by
  have d : Check E (fun i => x i = none) := a.empty.iff (by
    intro i
    rcases x i with _|⟨u,b⟩ <;> simp [symbolWord])
  apply d.split
  · intro D r h
    have t : Series D (fun _ => edgeWord label) (fun i => localEdges (k (r i)) none) := by
      simp only [localEdges,acc]
      have s := computedSlot (v.pull r).succ 0
      exact addEdge (computedSlot (v.pull r) 0) (Can.fixed D (label F)) <|
        addEdge s (Can.fixed D (label T)) <| addEdge s (Can.fixed D (label B)) (Series.nil _ _)
    exact t.can.congr (fun i => by dsimp only; rw [h])
  · intro D r h
    have someX (i : D) : ∃ u b, x (r i) = some (u,b) := by
      specialize h i
      rcases e : x (r i) with _ | ⟨u,b⟩
      · exact (h e).elim
      · exact ⟨_,_,rfl⟩
    choose u b he using someX
    have t := litEdges (u := u) (b := b) (v.pull r) ((a.pull r).congr (fun i => by rw [he]; rfl))
    exact t.can.congr (fun i => by dsimp only; rw [he])

theorem tests_eq (xs : List Symbol) :
    (List.finRange xs.length).flatMap
      (fun j => localEdges (xs.length-(j.val+1)) (xs.get j)) = tests xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.finRange_succ,List.flatMap_cons,Fin.val_zero,
      List.get_cons_zero,List.flatMap_map,Fin.val_succ,Nat.succ_sub_succ_eq_sub,tests]
    exact congrArg (localEdges xs.length x ++ ·) ih

theorem computedGraph {xs : E → List Symbol}
    (a : Series E (fun _ => symbolWord) xs) :
    Series E (fun _ => edgeWord label) (fun i => graph (xs i)) := by
  have t := (Series.finRange a.length).flatMap (fun _ => edgeWord label)
    (fun i j => localEdges ((xs i).length-(j.val+1)) ((xs i).get j))
    (fun r j _ v => computedLocal ((a.length.pull r).sub v.nat.succ) ((a.pull r).get j v.nat))
  have b : Series E (fun _ => edgeWord label) (fun _ => start) := Can.fixed _ _
  exact (b.append (t.congr (fun _ => tests_eq _))).append
    (addEdge (computedSlot a.length 0) (Can.fixed _ _) (Series.nil _ _))

end Color
end BDR.Lower
