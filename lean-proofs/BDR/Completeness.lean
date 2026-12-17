import BDR.Tests

/-!
# Completeness of the search for directed tests

Enumerate grades in order of first appearance in a path decomposition.
At each prefix the table retains exactly the boundary of that prefix
in the witness graph, together with the given labels there.
-/

namespace BDR.Tests

section

variable {n k : ℕ} {α : Type} (P : Tests n α)
  (f : Grade n → α) (e : Fin (n + 1) ≃ Grade n)
  (bound : ∀ t, (prefixBoundary (P.witness f) e t).card ≤ k)

/-- The intended entry after the first `t` introductions. -/
private noncomputable def profile (t : ℕ) : Entry n α k where
  U := Finset.univ.filter fun i => (e.symm i).val < t
  W := prefixBoundary (P.witness f) e t
  subset := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_prefixBoundary.mp hi).1⟩
  size := bound t
  lab := fun i => f i.val
  boundary := by
    intro i hi j hij hj
    have hlt := (Finset.mem_filter.mp hi).2
    have hle : t ≤ (e.symm j).val := by
      exact le_of_not_gt fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hne : i ≠ j := by
      rintro rfl
      exact (not_lt.mpr hle) hlt
    have need : P.needs i (f i) j := by
      rcases hij with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    exact mem_prefixBoundary.mpr ⟨hlt, j, ⟨hne, Or.inl need⟩, hle⟩

variable [Inhabited α]

private theorem profile_read (t : ℕ) (i : Grade n)
    (hi : i ∈ (profile P f e bound t).W) :
    read (profile P f e bound t) i = f i := by
  rw [read, dif_pos hi]
  rfl

omit [Inhabited α] in
private theorem profile_processed (t : ℕ) (i : Grade n) :
    i ∈ (profile P f e bound t).U ↔ (e.symm i).val < t := by
  simp [profile]

private theorem profile_step (hf : P.Valid f) (t : ℕ) (ht : t < n + 1) :
    P.Step (profile P f e bound t) (profile P f e bound (t + 1)) := by
  let z := e ⟨t, ht⟩
  let s := profile P f e bound t
  let r := profile P f e bound (t + 1)
  have hz : (e.symm z).val = t := by simp [z]
  have hnew : z ∉ s.U := by
    rw [profile_processed]
    exact Nat.not_lt.mpr hz.ge
  have hu : r.U = insert z s.U := by
    ext i
    rw [Finset.mem_insert, profile_processed, profile_processed]
    have heq : i = z ↔ (e.symm i).val = t := by
      rw [← hz, Fin.ext_iff.symm, e.symm.injective.eq_iff]
    rw [heq]
    omega
  have hw : r.W ⊆ insert z s.W := by
    intro i hi
    obtain ⟨hbefore, j, adj, hafter⟩ := mem_prefixBoundary.mp hi
    apply Finset.mem_insert.mpr
    rcases Nat.lt_succ_iff.mp hbefore |>.eq_or_lt with he | hlt
    · exact Or.inl (e.symm.injective (Fin.ext (he.trans hz.symm)))
    · exact Or.inr (mem_prefixBoundary.mpr ⟨hlt, j, adj, Nat.le_of_succ_le hafter⟩)
  have hwrite : ∀ i ∈ insert z s.W, write s z (f z) i = f i := by
    intro i hi
    by_cases he : i = z
    · simp [write, he]
    · rw [write, if_neg he]
      exact profile_read P f e bound t i ((Finset.mem_insert.mp hi).resolve_left he)
  refine ⟨z, f z, hnew, hu, hw, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (profile_read P f e bound (t + 1) i hi).trans (hwrite i (hw hi)).symm
  · intro i hi j hj
    rw [hwrite i hi, hwrite j hj]
    exact hf i j
  · intro j hj need
    rw [hwrite z (Finset.mem_insert_self _ _)] at need
    have hjz : j ≠ z := by
      rintro rfl
      exact hnew hj
    exact mem_prefixBoundary.mpr
      ⟨(profile_processed P f e bound t j).mp hj, z, ⟨hjz, Or.inr need⟩, hz.ge⟩
  · intro i hi forgotten j need
    rw [hwrite i hi] at need
    have hi' : i ∈ r.U := by
      rw [hu]
      exact Finset.insert_subset_insert z s.subset hi
    by_contra hj
    have hne : i ≠ j := fun h => hj (h ▸ hi')
    have hle : t + 1 ≤ (e.symm j).val :=
      le_of_not_gt fun h => hj ((profile_processed P f e bound (t + 1) j).mpr h)
    exact forgotten (mem_prefixBoundary.mpr
      ⟨(profile_processed P f e bound (t + 1) i).mp hi', j, ⟨hne, Or.inl need⟩, hle⟩)

end

/-- A valid labeling whose witness graph has pathwidth at most `k`
gives an accepting run with at most `k` retained labels per entry. -/
theorem accept_of_fits {n k : ℕ} {α : Type} [Inhabited α] (P : Tests n α)
    (h : P.Fits k) : P.Accept k := by
  obtain ⟨f, hf, width⟩ := h
  obtain ⟨m, e, bound⟩ := width.vertexSeparation
  have hm : m = n + 1 := by simpa [Grade] using Fintype.card_congr e
  subst m
  have marked (t : ℕ) (ht : t ≤ n + 1) :
      P.Marked k t (profile P f e bound t) := by
    induction t with
    | zero =>
      rw [Marked, Initial]
      exact Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
        Nat.not_lt_zero _ ((profile_processed P f e bound 0 i).mp hi)
    | succ t ih =>
      rw [Marked]
      exact ⟨_, ih (Nat.le_of_succ_le ht), profile_step P f e bound hf t ht⟩
  refine ⟨_, marked (n + 1) le_rfl, ?_, ?_⟩
  · exact Finset.eq_univ_of_forall fun i =>
      (profile_processed P f e bound (n + 1) i).mpr (e.symm i).isLt
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨_, j, _, hj⟩ := mem_prefixBoundary.mp hi
    exact (Nat.not_lt.mpr hj) (e.symm j).isLt

end BDR.Tests

