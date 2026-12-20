import BDR.Tests

/-!
# Partitioning the grades into consecutive blocks

The search can describe a partition by giving only the endpoints of
each block and checking consecutive endpoints. For the existence proof,
take the longest allowed initial interval of the remaining grades at
each step, subject to keeping the diagonal grade in a block of its own.
Then two adjacent blocks away from the diagonal cannot be merged.
-/

namespace BDR.Sharp

variable {n m : ℕ}

/-- The fibers of a monotone surjection are consecutive intervals.
In particular their endpoints pass the local boundary checks. -/
theorem block_boundaries (b : Grade n → Grade m) (l u : Grade m → Grade n)
    (hb : Monotone b) (hs : Function.Surjective b)
    (hf : ∀ i y, b y = i ↔ l i ≤ y ∧ y ≤ u i) :
    (∀ i, l i ≤ u i) ∧ l 0 = 0 ∧ u (Fin.last m) = Fin.last n ∧
      (∀ i j : Grade m, i.val + 1 = j.val → (u i).val + 1 = (l j).val) := by
  unfold Grade at *
  have ord (i) : l i ≤ u i := by
    obtain ⟨y, hy⟩ := hs i
    exact le_trans ((hf i y).mp hy).1 ((hf i y).mp hy).2
  have left (i) : b (l i) = i := (hf i _).mpr ⟨le_rfl, ord i⟩
  have right (i) : b (u i) = i := (hf i _).mpr ⟨ord i, le_rfl⟩
  refine ⟨ord, ?_, ?_, ?_⟩
  · have h := hb (Fin.zero_le (l 0))
    rw [left] at h
    have e := le_antisymm h (Fin.zero_le _)
    exact le_antisymm ((hf 0 0).mp e).1 (Fin.zero_le _)
  · have h := hb (Fin.le_last (u (Fin.last m)))
    rw [right] at h
    have e := le_antisymm (Fin.le_last _) h
    exact le_antisymm (Fin.le_last _) ((hf _ _).mp e).2
  · intro i j hij
    have hlt : u i < l j := by
      by_contra! h
      have := hb h
      rw [left, right] at this
      omega
    let v : Fin (n+1) := ⟨(u i).val + 1, by omega⟩
    have hv : (u i).val + 1 = v.val := rfl
    have hv₁ := hb (show u i ≤ v by omega)
    have hv₂ := hb (show v ≤ l j by omega)
    rw [right] at hv₁
    rw [left] at hv₂
    have ne : b v ≠ i := fun he => by
      have := ((hf i v).mp he).2
      omega
    have eq : b v = j := by omega
    have := ((hf j v).mp eq).1
    omega

/-- Nonempty intervals that begin at zero, end at n and meet at successive
grades define a unique block for each grade. -/
theorem blocks_of_boundaries (l u : Grade m → Grade n)
    (ord : ∀ i, l i ≤ u i) (first : l 0 = 0) (last : u (Fin.last m) = Fin.last n)
    (adj : ∀ i j : Grade m, i.val + 1 = j.val → (u i).val + 1 = (l j).val) :
    ∃ b : Grade n → Grade m, Monotone b ∧ Function.Surjective b ∧
      (∀ i y, b y = i ↔ l i ≤ y ∧ y ≤ u i) := by
  unfold Grade at *
  have mono : Monotone l := by
    apply Fin.monotone_iff_le_succ.mpr
    intro j
    have := adj j.castSucc j.succ rfl
    exact (ord _).trans (by omega)
  have sep {i j} (h : i < j) : u i < l j := by
    let v : Fin (m+1) := ⟨i.val + 1, by omega⟩
    have hv := adj i v rfl
    exact lt_of_lt_of_le (by omega : u i < l v) (mono (show v ≤ j from Fin.le_def.mpr h))
  have cover (y : Fin (n+1)) : ∃ i, l i ≤ y ∧ y ≤ u i := by
    induction y using Fin.induction with
    | zero => exact ⟨0, first.le, Fin.zero_le _⟩
    | succ y ih =>
      obtain ⟨i, hl, hu⟩ := ih
      by_cases hi : y.succ ≤ u i
      · exact ⟨i, hl.trans Fin.castSucc_lt_succ.le, hi⟩
      have hm : i.val < m := by
        by_contra! bad
        have eq : i = Fin.last m := Fin.ext (show i.val = m by omega)
        rw [eq, last] at hi
        exact hi (Fin.le_last _)
      let j : Fin (m+1) := ⟨i.val + 1, by omega⟩
      have := adj i j rfl
      have hy : y.succ.val = y.castSucc.val + 1 := rfl
      have eq : l j = y.succ := by omega
      exact ⟨j, eq.le, eq.ge.trans (ord j)⟩
  obtain ⟨b, mem⟩ := Classical.axiomOfChoice cover
  have ordered {i j x y} (hxy : x ≤ y) (hl : l i ≤ x) (hu : y ≤ u j) : i ≤ j := by
    by_contra! hji
    exact (sep hji).not_ge (hl.trans (hxy.trans hu))
  have fiber (i y) : b y = i ↔ l i ≤ y ∧ y ≤ u i := by
    constructor
    · rintro rfl
      exact mem y
    · rintro ⟨lo, hi⟩
      exact le_antisymm (ordered le_rfl (mem y).1 hi)
        (ordered le_rfl lo (mem y).2)
  refine ⟨b, ?_, fun i => ⟨l i, (fiber i _).mpr ⟨le_rfl, ord i⟩⟩, fiber⟩
  intro x y h
  exact ordered h (mem x).1 (mem y).2

private theorem longest_blocks (Allowed : Grade n → Grade n → Prop)
    (single : ∀ i, Allowed i i) (p : ℕ) (a : Grade n) (hp : n ≤ p + a.val) :
    ∃ m ≤ p, ∃ l u : Grade m → Grade n, (∀ i, l i ≤ u i) ∧
      l 0 = a ∧ u (Fin.last m) = Fin.last n ∧
      (∀ i, Allowed (l i) (u i)) ∧
      ∀ i j : Grade m, i.val + 1 = j.val →
        (u i).val + 1 = (l j).val ∧ ¬ Allowed (l i) (u j) := by
  classical
  unfold Grade at *
  induction p using Nat.strongRecOn generalizing a with
  | ind p ih =>
    let S := Finset.univ.filter fun r => a ≤ r ∧ Allowed a r
    have sne : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, single _⟩⟩
    let r := S.max' sne
    have hr : a ≤ r ∧ Allowed a r := (Finset.mem_filter.mp (S.max'_mem sne)).2
    have maximal (x : Fin (n+1)) (hx : a ≤ x) (ha : Allowed a x) : x ≤ r :=
      Finset.le_max' S x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, ha⟩)
    by_cases he : r = Fin.last n
    · exact ⟨0, Nat.zero_le _, fun _ => a, fun _ => r, fun _ => hr.1,
          rfl, he, fun _ => hr.2, by intro i j hij; omega⟩
    have hlt : r.val < n := by
      by_contra! h
      exact he (Fin.ext (show r.val = n by omega))
    let v : Fin (n+1) := ⟨r.val + 1, by omega⟩
    have hv : v.val = r.val + 1 := rfl
    obtain ⟨m, hm, l, u, ord, first, last, good, disj⟩ := ih (p-1) (by omega) v (by omega)
    let L := Fin.cons (α := fun _ => Fin (n+1)) a l
    let U := Fin.cons (α := fun _ => Fin (n+1)) r u
    refine ⟨m + 1, by omega, L, U, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa [L, U] using hr.1
      | succ j => simpa [L, U] using ord j
    · simp [L]
    · rw [← Fin.succ_last]
      simp [U, last]
    · intro i
      cases i using Fin.cases with
      | zero => simpa [L, U] using hr.2
      | succ j => simpa [L, U] using good j
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        have hj : j = (0 : Fin (m+1)).succ := Fin.ext (show j.val = 0 + 1 from hij.symm)
        subst j
        simp only [L, U, Fin.cons_zero, Fin.cons_succ]
        constructor
        · rw [first]
        · intro merge
          have hvu := ord 0
          rw [first] at hvu
          have := maximal (u 0) (by omega) merge
          omega
      | succ i =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j =>
          simp only [Fin.val_succ, Nat.succ.injEq] at hij
          simpa only [L, U, Fin.cons_succ] using disj i j hij

/-- Keep the designated grade in its own block and merge no further
pair of neighboring blocks away from it. No closure property of `Good`
is needed. -/
theorem block_partition (t : Grade n) (Good : Grade n → Grade n → Prop)
    (single : ∀ i, Good i i) :
    ∃ m ≤ n, ∃ (b : Grade n → Grade m) (l u : Grade m → Grade n),
      Monotone b ∧ Function.Surjective b ∧
      (∀ i y, b y = i ↔ l i ≤ y ∧ y ≤ u i) ∧
      l (b t) = t ∧ u (b t) = t ∧ (∀ i, Good (l i) (u i)) ∧
      ∀ i j : Grade m, i.val + 1 = j.val → i ≠ b t → j ≠ b t → ¬ Good (l i) (u j) := by
  unfold Grade at *
  let Allowed (a r : Fin (n+1)) := Good a r ∧ (a ≤ t → t ≤ r → a = t ∧ r = t)
  have singleAllowed (i) : Allowed i i :=
    ⟨single i, fun hl hu => ⟨le_antisymm hl hu, le_antisymm hl hu⟩⟩
  obtain ⟨m, hm, l, u, ord, first, last, good, pair⟩ :=
    longest_blocks Allowed singleAllowed n 0 (by omega)
  obtain ⟨b, hb, hs, hf⟩ :=
    blocks_of_boundaries l u ord first last fun i j e => (pair i j e).1
  obtain ⟨htl, htu⟩ := (hf (b t) t).mp rfl
  obtain ⟨lt, ut⟩ := (good (b t)).2 htl htu
  refine ⟨m, hm, b, l, u, hb, hs, hf, lt, ut, fun i => (good i).1, ?_⟩
  intro i j hij hi hj merge
  apply (pair i j hij).2
  refine ⟨merge, ?_⟩
  intro ha hz
  have hu : ¬ t ≤ u i := fun h => hi ((hf i t).mpr ⟨ha, h⟩).symm
  have hl : ¬ l j ≤ t := fun h => hj ((hf j t).mpr ⟨h, hz⟩).symm
  have := (pair i j hij).1
  have h₁ := Fin.lt_def.mp (lt_of_not_ge hu)
  have h₂ := Fin.lt_def.mp (lt_of_not_ge hl)
  omega

end BDR.Sharp
