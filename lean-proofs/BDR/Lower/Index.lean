import BDR.Lower.ReadColor

/-! # One register per vertex that actually occurs -/

namespace BDR.Lower
open BDR.Machine

variable {E : Env} {α : Type} [DecidableEq α] {e : α → Word}

theorem index_value {l : E → List α} (h : Series E (fun _ => e) l)
    (inj : Function.Injective e) {x : E → α} (a : Can E (fun i => e (x i))) :
    Val E (fun i => (l i).idxOf (x i)) := by
  apply h.fold (fun i xs => Machine.num (xs.idxOf (x i))) (Can.fixed _ _) h.length.small
  · intro i t ht
    rw [num_length]
    exact List.idxOf_le_length.trans ht.length_le
  · intro D r y t _ b _ w
    apply ((b.eq (a.pull r)).ite (Can.fixed D (Machine.num 0)) w.nat.succ.can).congr
    intro i
    by_cases hxy : y i = x (r i) <;>
      simp [inj.eq_iff,hxy]

def vertices (g : Edges α) := g.map Prod.fst ++ g.map Prod.snd

def numbered (g : Edges α) : Edges ℕ :=
  g.map fun (x,y) => ((vertices g).idxOf x,(vertices g).idxOf y)

abbrev InRange (g : Edges ℕ) (n : ℕ) := ∀ e ∈ g, e.1 < n ∧ e.2 < n

theorem numbered_bound (g : Edges α) : InRange (numbered g) (vertices g).length := by
  intro e he
  obtain ⟨⟨x,y⟩,h,rfl⟩ := List.mem_map.mp he
  have m : x ∈ vertices g ∧ y ∈ vertices g :=
    ⟨List.mem_append_left _ (List.mem_map_of_mem h),List.mem_append_right _ (List.mem_map_of_mem h)⟩
  exact ⟨List.idxOf_lt_length_iff.mpr m.1,List.idxOf_lt_length_iff.mpr m.2⟩

theorem numbered_iff (g : Edges α) :
    (∃ c, Proper c (numbered g)) ↔ ∃ c, Proper c g := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨fun x => c ((vertices g).idxOf x),fun e he => h _ (List.mem_map_of_mem he)⟩
  · rintro ⟨c,h⟩
    refine ⟨fun i => ((vertices g)[i]?.map c).getD 0, ?_⟩
    intro e he
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := List.mem_map.mp he
    have m : x ∈ vertices g ∧ y ∈ vertices g :=
      ⟨List.mem_append_left _ (List.mem_map_of_mem hxy),List.mem_append_right _ (List.mem_map_of_mem hxy)⟩
    simpa [List.getElem?_idxOf m.1,List.getElem?_idxOf m.2] using h (x,y) hxy

theorem numbered_gen {l : E → Edges α} (h : Series E (fun _ => edgeWord e) l)
    (inj : Function.Injective e) :
    Val E (fun i => (vertices (l i)).length) ∧
    Series E (fun _ => edgeWord Machine.num) (fun i => numbered (l i)) := by
  have v : Series E (fun _ => e) (fun i => vertices (l i)) :=
    (h.map (fun _ => e) (fun _ => Prod.fst) (fun _ _ _ a => a.left)).append
      (h.map (fun _ => e) (fun _ => Prod.snd) (fun _ _ _ a => a.right))
  refine ⟨v.length,h.map (fun _ => edgeWord Machine.num) (fun i p =>
    ((vertices (l i)).idxOf p.1,(vertices (l i)).idxOf p.2)) ?_⟩
  intro D r z _ b
  exact (index_value (v.pull r) inj b.left).can.join (index_value (v.pull r) inj b.right).can

def constraintList (i : Source) := numbered (Color.graph (stream i.2))
def registers (i : Source) := (vertices (Color.graph (stream i.2))).length

theorem constraints :
    Val plain registers ∧ Series plain (fun _ => edgeWord Machine.num) constraintList :=
  numbered_gen (Color.computedGraph read_stream) Color.label_inj

theorem constraints_iff (i : Source) :
    (∃ c, Proper c (constraintList i)) ↔ satisfiable i.2 :=
  (numbered_iff _).trans ((Color.graph_iff _).trans (stream_iff _).symm)

end BDR.Lower
