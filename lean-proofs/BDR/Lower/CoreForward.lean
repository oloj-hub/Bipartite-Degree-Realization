import BDR.Lower.CoreValid

/-! # Following a solution through the chain -/
namespace BDR.Lower.Tree
open Multiset
variable (T : Tree) {s : Grid}

theorem slot_pair (h : SignedSteps T.w s) {i t : ℕ} (hi : i ≤ T.w.last) (ht : t < T.w.p) :
    T.slot s i 1 t + T.slot s i (-1) t =
      T.slot T.w.len i 1 t + T.slot T.w.len i (-1) t := by
  rcases h i hi t ht with a|a
  · simp only [slot,pay,a]
  · simp only [slot,pay,a,mul_neg,neg_neg,one_mul,neg_one_mul]
    rw [add_comm]

theorem gives (h : SignedSteps T.w s) {i : ℕ} (hi : i ≤ T.w.last) :
    Share (T.stock i 1) (T.stock i (-1)) (T.filled s i 1) (T.filled s i (-1)) := by
  refine ⟨T.stockMarks i 1 + pref T.w.p (T.slot s i 1),
    T.stockMarks i (-1) + pref T.w.p (T.slot s i (-1)),?_,?_,?_⟩
  · simp only [stock]
    rw [add_add_add_comm,← pref_plus,pref_eq (fun _ ht => T.slot_pair h hi ht),
      pref_plus,add_add_add_comm]
  · rw [filled_eq,add_assoc]; rfl
  · rw [filled_eq,add_assoc]; rfl

theorem still (h : SignedSteps T.w s) {i : ℕ} (hi : i = 0 ∨ i = T.w.last) (σ : ℤ) :
    T.filled s i σ = full (T.stock i σ) := by
  rw [T.reference,filled_eq,filled_eq]
  congr 1
  apply pref_eq
  intro t ht
  have a := h.quiet T.ok
  rcases hi with rfl|rfl
  · simp only [slot,pay,a.1 _ ht,T.ok.first]
  · simp only [slot,pay,a.2 _ ht,T.ok.stop]

theorem forward (p : T.w.Possible) : feasible T.w.f T.L T.jobs 0 := by
  obtain ⟨s,h,v⟩ := signed_of_solution T.w p
  obtain ⟨a,b,_⟩ := expected_out (h.quiet T.ok)
  obtain ⟨c,d⟩ := v.ends T.ok (h.quiet T.ok)
  have l := h.limited T.ok
  refine ⟨fun i => T.filled s i 1, fun i => T.filled s (i+1) (-1),
    fun i => expected T.w s i 0,
    ⟨T.still h (.inl rfl) _,T.still h (.inr rfl) _,?_,?_⟩,a,b,c,d,?_⟩
  · intro i hi
    exact T.gives h (Nat.succ_le_succ hi.le)
  · intro i hi
    have e := (T.built l (Nat.lt_succ_of_le hi)).tile
    exact ⟨e.rows,e.cols⟩
  · intro i hi
    have b := Nat.lt_succ_of_le hi
    simpa only [filled,Nat.zero_add,← T.depth,expected_end T.ok] using
      (T.ready l b).play (fun _ hk => v.nonneg T.ok h b hk) T.range

end BDR.Lower.Tree
