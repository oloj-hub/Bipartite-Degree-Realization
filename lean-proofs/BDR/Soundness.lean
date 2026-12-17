import BDR.Tests

/-!
# Soundness of the dynamic program on a public path

Once a grade is forgotten, all its outgoing requests are confined to
processed grades. The reverse direction needs a separate test at introduction.
These two facts ensure that every requested comparison is checked while
both labels are available.
-/

namespace BDR.Tests

variable {n k : ℕ} {α : Type} [Inhabited α] (P : Tests n α)

/-- A partial solution represented by a table entry. The values outside
the processed set are arbitrary. -/
structure Represents (s : Entry n α k) (f : Grade n → α) : Prop where
  retained : ∀ i ∈ s.W, f i = read s i
  checked : ∀ i ∈ s.U, ∀ j ∈ s.U,
    P.needs i (f i) j → P.check i (f i) j (f j) = true
  forgotten : ∀ i ∈ s.U, i ∉ s.W → ∀ j, P.needs i (f i) j → j ∈ s.U

/-- Extend a represented partial solution by the newly introduced label. -/
theorem represents_of_update {s t : Entry n α k} {z : Grade n} {a : α}
    {f : Grade n → α} (hs : P.Represents s f) (h : P.Update s t z a) :
    P.Represents t (fun i => if i = z then a else f i) := by
  obtain ⟨hz, hu, hw, hread, hcheck, hback, hforget⟩ := h
  let g : Grade n → α := fun i => if i = z then a else f i
  let X := insert z s.W
  have old (i : Grade n) (hi : i ∈ s.U) : g i = f i := by
    have hne : i ≠ z := fun e => hz (e ▸ hi)
    exact if_neg hne
  have available (i : Grade n) (hi : i ∈ X) : g i = write s z a i := by
    rcases Finset.mem_insert.mp hi with rfl | hwi
    · simp [g, write]
    · simp only [g, write, hs.retained i hwi]
  have localCheck (i : Grade n) (hi : i ∈ X) (j : Grade n) (hj : j ∈ X)
      (hij : P.needs i (g i) j) : P.check i (g i) j (g j) = true := by
    rw [available i hi] at hij
    rw [available i hi, available j hj]
    exact hcheck i hi j hj hij
  have hzx : z ∈ X := Finset.mem_insert_self _ _
  change P.Represents t g
  constructor
  · intro i hi
    exact (available i (hw hi)).trans (hread i hi).symm
  · intro i hi j hj hij
    rw [hu, Finset.mem_insert] at hi hj
    rcases hi with rfl | hi
    · -- A new label cannot request a comparison with a forgotten grade.
      apply localCheck _ hzx _ _ hij
      rcases hj with rfl | hj
      · exact hzx
      · rw [available _ hzx] at hij
        exact Finset.mem_insert_of_mem (hback j hj hij)
    · rcases hj with rfl | hj
      · -- A forgotten label could not have requested this new grade.
        have hwi : i ∈ s.W := by
          by_contra hnot
          rw [old i hi] at hij
          exact hz (hs.forgotten i hi hnot _ hij)
        exact localCheck i (Finset.mem_insert_of_mem hwi) _ hzx hij
      · rw [old i hi] at hij
        rw [old i hi, old j hj]
        exact hs.checked i hi j hj hij
  · intro i hi hnot j hij
    by_cases hxi : i ∈ X
    · rw [available i hxi] at hij
      exact hforget i hxi hnot j hij
    · have hwi : i ∉ s.W := fun hmem => hxi (Finset.mem_insert_of_mem hmem)
      rw [hu, Finset.mem_insert] at hi
      have hui := hi.resolve_left (fun e => hxi (e.symm ▸ hzx))
      rw [old i hui] at hij
      rw [hu]
      exact Finset.mem_insert_of_mem (hs.forgotten i hui hwi j hij)

/-- Every marked entry has a compatible assignment to all processed grades. -/
theorem represents_of_marked {s : Entry n α k} {t : ℕ} (h : P.Marked k t s) :
    ∃ f, P.Represents s f := by
  induction t generalizing s with
  | zero =>
    have hu : s.U = ∅ := h
    refine ⟨read s, fun i _ => rfl, ?_, ?_⟩
    · simp [hu]
    · simp [hu]
  | succ t ih =>
    obtain ⟨r, hr, z, a, hup⟩ := h
    obtain ⟨f, hf⟩ := ih hr
    exact ⟨_, P.represents_of_update hf hup⟩

/-- At acceptance all grades have been processed, so every directed test holds. -/
theorem valid_of_accept (h : P.Accept k) : ∃ f, P.Valid f := by
  obtain ⟨s, hs, hu, _⟩ := h
  obtain ⟨f, hf⟩ := P.represents_of_marked hs
  have hall (i : Grade n) : i ∈ s.U := hu.symm ▸ Finset.mem_univ i
  exact ⟨f, fun i j => hf.checked i (hall i) j (hall j)⟩

end BDR.Tests
