import BDR.TableCost
import BDR.LocalUpdate
import BDR.DecodeWork

/-!
# Executable, counted table search

The decoder and update scans accumulate their own charges. We also count
each code, destination, candidate update and final entry visited by the
outer loops. Both outputs are accumulated in the same folds.
-/

namespace BDR.Tests

open Finset

section Loops

variable {β γ : Type}

/-- One iteration emits at most one item, charging one visit as well
as any visits performed inside the callback. -/
private def gatherStep (visit : β → Option γ × ℕ) (x : β)
    (acc : Multiset γ × ℕ) : Multiset γ × ℕ :=
  let result := visit x
  let cost := (result.2 + 1) + acc.2
  match result.1 with
  | none => (acc.1, cost)
  | some y => (y ::ₘ acc.1, cost)

private instance (visit : β → Option γ × ℕ) : LeftCommutative (gatherStep visit) where
  left_comm x y acc := by
    cases hx : (visit x).1 <;> cases hy : (visit y).1 <;>
      simp only [gatherStep, hx, hy, Nat.add_left_comm, Multiset.cons_swap]

private def gather (s : Multiset β) (visit : β → Option γ × ℕ) : Multiset γ × ℕ :=
  s.foldr (gatherStep visit) (0, 0)

private theorem gather_fst (s : Multiset β) (visit : β → Option γ × ℕ) :
    (gather s visit).1 = s.filterMap (fun x => (visit x).1) := by
  unfold gather
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons x xs ih =>
    rw [Multiset.foldr_cons, Multiset.filterMap_cons]
    cases hx : (visit x).1 <;> simp [gatherStep, hx, ih]

private theorem gather_snd (s : Multiset β) (visit : β → Option γ × ℕ)
    (m : ℕ) (cost : ∀ x, (visit x).2 = m) :
    (gather s visit).2 = s.card * (m+1) := by
  unfold gather
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
    rw [Multiset.foldr_cons, Multiset.card_cons, Nat.succ_mul]
    cases hx : (visit x).1 <;> simp [gatherStep, hx, ih, cost, Nat.add_comm]

/-- The predicate may itself run a counted search. -/
private def asVisit (test : β → Bool × ℕ) (x : β) : Option β × ℕ :=
  let result := test x
  (Option.guard (fun _ => result.1) x, result.2)

private theorem select_val (s : Finset β) (test : β → Bool × ℕ) :
    (gather s.val (asVisit test)).1 = (s.filter fun x => (test x).1 = true).val := by
  rw [gather_fst, filter_val, ← Multiset.filterMap_eq_filter]
  simp only [asVisit, Bool.decide_eq_true, Option.guard]
  rfl

private def selectCounted (s : Finset β) (test : β → Bool × ℕ) : Finset β × ℕ :=
  let r := gather s.val (asVisit test)
  (⟨r.1, by rw [show r.1 = _ from select_val s test]; exact Finset.nodup _⟩, r.2)

private theorem selectCounted_spec (s : Finset β) (test : β → Bool × ℕ)
    (m : ℕ) (cost : ∀ x, (test x).2 = m) :
    selectCounted s test = (s.filter (fun x => (test x).1 = true), s.card * (m+1)) := by
  apply Prod.ext
  · exact Finset.val_inj.mp (select_val s test)
  · exact gather_snd s.val (asVisit test) m cost

/-- A full scan for an accepting choice. Every choice is tested, even
when another one has succeeded. -/
private def tryStep (test : β → Bool × ℕ) (x : β) (acc : Bool × ℕ) : Bool × ℕ :=
  let result := test x
  (result.1 || acc.1, result.2 + 1 + acc.2)

private instance (test : β → Bool × ℕ) : LeftCommutative (tryStep test) where
  left_comm _ _ _ := Prod.ext (Bool.or_left_comm _ _ _) (Nat.add_left_comm _ _ _)

private def tryAll (s : Finset β) (test : β → Bool × ℕ) : Bool × ℕ :=
  s.val.foldr (tryStep test) (false, 0)

private theorem tryAll_spec (s : Finset β) (test : β → Bool × ℕ)
    (m : ℕ) (cost : ∀ x, (test x).2 = m) :
    tryAll s test = (decide (∃ x ∈ s, (test x).1 = true), s.card * (m+1)) := by
  classical
  have aux (xs : Multiset β) :
      xs.foldr (tryStep test) (false, 0) =
        (decide (∃ x ∈ xs, (test x).1 = true), xs.card * (m+1)) := by
    induction xs using Multiset.induction_on with
    | empty => simp
    | cons x xs ih =>
      rw [Multiset.foldr_cons, ih]
      apply Prod.ext
      · apply Bool.eq_iff_iff.mpr
        simp [tryStep, Multiset.mem_cons, or_and_right, exists_or]
      · simp [tryStep, cost, Nat.succ_mul, Nat.add_comm]
  rw [tryAll, aux]
  apply Prod.ext
  · exact decide_eq_decide.mpr Iff.rfl
  · rfl

end Loops


variable {n k : ℕ} {α : Type} [Inhabited α] [DecidableEq α] [Fintype α]

/-- Scan the short codes once. A rejected code costs the same
as an accepted code. Canonical decoding makes duplicate checks unnecessary. -/
private def poolCounted (n : ℕ) (α : Type) (k : ℕ)
    [Inhabited α] [DecidableEq α] [Fintype α] : Finset (Entry n α k) × ℕ :=
  let codes : Finset (Entry.Code n α k) := univ
  let r := gather codes.val Entry.decodeCounted
  (⟨r.1, by
    have h : r.1 = (Entry.entries n α k).val := by
      rw [Entry.entries, filterMap_val]
      simpa only [Entry.decodeCounted_fst] using gather_fst codes.val Entry.decodeCounted
    rw [h]
    exact Finset.nodup _⟩, r.2)

private theorem poolCounted_spec (n : ℕ) (α : Type) (k : ℕ)
    [Inhabited α] [DecidableEq α] [Fintype α] :
    poolCounted n α k = (Entry.entries n α k,
      Fintype.card (Entry.Code n α k) * (Entry.decodeWork n k + 1)) := by
  let codes : Finset (Entry.Code n α k) := univ
  apply Prod.ext
  · apply Finset.val_inj.mp
    change (gather codes.val Entry.decodeCounted).1 = (Entry.entries n α k).val
    rw [Entry.entries, filterMap_val]
    simpa only [Entry.decodeCounted_fst] using gather_fst codes.val Entry.decodeCounted
  · have h := gather_snd codes.val Entry.decodeCounted (Entry.decodeWork n k) Entry.decodeCounted_snd
    rw [card_val, card_univ] at h
    exact h

private abbrev CheckUpdate (n : ℕ) (α : Type) (k : ℕ) :=
  Entry n α k → Entry n α k → Grade n → α → Bool × ℕ

/-- Each destination gets one scan of the preceding table crossed with
all grade-label pairs. Each triple runs an instrumented update. -/
private def successorCounted (checkUpdate : CheckUpdate n α k)
    (pool prev : Finset (Entry n α k)) :
    Finset (Entry n α k) × ℕ :=
  let choices : Finset (Entry n α k × Grade n × α) := prev ×ˢ (univ ×ˢ univ)
  selectCounted pool fun dest =>
    tryAll choices fun c => checkUpdate c.1 dest c.2.1 c.2.2

private theorem successorCounted_spec (P : Tests n α) (k t : ℕ)
    (checkUpdate : CheckUpdate n α k) (m : ℕ)
    (spec : ∀ s d z a, checkUpdate s d z a = (decide (P.Update s d z a), m)) :
    let pool := Entry.entries n α k
    successorCounted checkUpdate pool (P.tabulate pool t) =
      (P.tabulate pool (t+1), pool.card + (P.updateCandidates k t).card * (m+1)) := by
  let pool := Entry.entries n α k
  let prev := P.tabulate pool t
  let choices : Finset (Entry n α k × Grade n × α) := prev ×ˢ (univ ×ˢ univ)
  let test := fun (dest : Entry n α k) (c : Entry n α k × Grade n × α) =>
    checkUpdate c.1 dest c.2.1 c.2.2
  have charge (d c) : (test d c).2 = m := by simp only [test, spec]
  change selectCounted pool (fun d => tryAll choices (test d)) = _
  rw [selectCounted_spec _ _ (choices.card * (m+1))
    (by intro d; rw [tryAll_spec choices _ m (charge d)])]
  apply Prod.ext
  · change (pool.filter _) = P.tabulate pool (t+1)
    rw [tabulate]
    apply Finset.filter_congr
    intro d _
    rw [tryAll_spec choices _ m (charge d)]
    simp [test, spec, choices, Step, prev]
  · change pool.card * (choices.card * (m+1) + 1) =
      pool.card + (P.updateCandidates k t).card * (m+1)
    have h : (P.updateCandidates k t).card = pool.card * choices.card := by
      simp only [choices, prev, pool, updateCandidates, card_product]
      ac_rfl
    rw [h, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.add_comm]

/-- Carry the previous table and its accumulated count together. -/
private def tableCounted (checkUpdate : CheckUpdate n α k)
    (pool : Finset (Entry n α k)) :
    ℕ → Finset (Entry n α k) × ℕ
  | 0 => selectCounted pool (fun s => (decide (Initial s), 0))
  | t+1 =>
    let prev := tableCounted checkUpdate pool t
    let next := successorCounted checkUpdate pool prev.1
    (next.1, prev.2 + next.2)

private theorem tableCounted_spec (P : Tests n α) (k t : ℕ)
    (checkUpdate : CheckUpdate n α k) (m : ℕ)
    (spec : ∀ s d z a, checkUpdate s d z a = (decide (P.Update s d z a), m)) :
    let pool := Entry.entries n α k
    tableCounted checkUpdate pool t =
      (P.tabulate pool t,
       (t+1) * pool.card + (∑ i ∈ range t, (P.updateCandidates k i).card) * (m+1)) := by
  dsimp only
  induction t with
  | zero =>
    rw [tableCounted, selectCounted_spec _ _ 0 (by intro x; rfl)]
    simp [tabulate]
  | succ t ih =>
    rw [tableCounted, ih]
    dsimp only
    rw [successorCounted_spec P k t _ m spec, sum_range_succ, Nat.succ_mul (t+1),
      Nat.add_mul (∑ i ∈ range t, (P.updateCandidates k i).card)]
    apply Prod.ext
    · rfl
    · dsimp only
      omega

private def execute (checkUpdate : CheckUpdate n α k) : Bool × ℕ :=
  let pool := poolCounted n α k
  let last := tableCounted checkUpdate pool.1 (n+1)
  let result := selectCounted last.1 (fun s => (decide (Final s), 0))
  (decide result.1.Nonempty, pool.2 + last.2 + result.2)

private theorem execute_spec (P : Tests n α) (k : ℕ)
    (checkUpdate : CheckUpdate n α k) (m : ℕ)
    (spec : ∀ s d z a, checkUpdate s d z a = (decide (P.Update s d z a), m)) :
    execute checkUpdate = (P.run k,
      Fintype.card (Entry.Code n α k) * Entry.decodeWork n k +
      (Fintype.card (Entry.Code n α k) + P.entryCount k + P.updateCount k * (m+1))) := by
  unfold execute
  rw [poolCounted_spec]
  dsimp only
  rw [tableCounted_spec P k _ _ m spec]
  dsimp only
  rw [selectCounted_spec _ _ 0 (by intro x; rfl)]
  apply Prod.ext
  · simp [run]
  · simp only [entryCount, updateCount, show n + 1 + 1 = n + 2 by rfl,
      Nat.mul_succ (Fintype.card (Entry.Code n α k))]
    omega

/-- Test each ordered pair of grades, including the diagonal. The update
succeeds precisely when the scan detects no failed pair test. -/
private def pairsCounted (P : Tests n α) (s d : Entry n α k) (z : Grade n) (a : α) :
    Bool × ℕ :=
  let pairs : Finset (Grade n × Grade n) := univ ×ˢ univ
  let failed := tryAll pairs fun u => (!P.pairTest s d z a u.1 u.2, 0)
  (!failed.1, failed.2)

omit [Fintype α] in
private theorem pairsCounted_spec (P : Tests n α) (s d : Entry n α k) (z : Grade n) (a : α) :
    P.pairsCounted s d z a = (decide (P.Update s d z a), (n+1)^2) := by
  unfold pairsCounted
  dsimp only
  rw [tryAll_spec _ _ 0 (by intro x; rfl)]
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp [P.update_iff_pairs]
  · simp [Grade, Nat.pow_two]

/-- Run the table search using the full decoder and the pair tests. -/
def runCounted (P : Tests n α) (k : ℕ) : Bool × ℕ :=
  execute (k := k) P.pairsCounted

theorem runCounted_spec (P : Tests n α) (k : ℕ) :
    P.runCounted k = (P.run k,
      Fintype.card (Entry.Code n α k) * Entry.decodeWork n k +
      (Fintype.card (Entry.Code n α k) + P.entryCount k + P.updateCount k * ((n+1)^2 + 1))) :=
  execute_spec P k _ _ P.pairsCounted_spec

theorem runCounted_fst (P : Tests n α) (k : ℕ) :
    (P.runCounted k).1 = P.run k := congrArg Prod.fst (P.runCounted_spec k)

theorem runCounted_le (P : Tests n α) (k : ℕ) (hn : 1 ≤ n) :
    (P.runCounted k).2 ≤ Fintype.card (Entry.Code n α k) * Entry.decodeWork n k +
      P.tableWork k := by
  rw [runCounted_spec]
  apply Nat.add_le_add_left
  have h : (n+1)^2 + 1 ≤ (n+1)^3 * (k+1) := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right ((n+1)^3) (Nat.succ_pos k))
    have hp : 0 < (n+1)^2 := Nat.pow_pos (Nat.succ_pos _)
    rw [Nat.pow_succ]
    exact Nat.le_trans (by omega : (n+1)^2 + 1 ≤ (n+1)^2 * 2)
      (Nat.mul_le_mul_left _ (by omega))
  unfold tableWork
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)))
    (Nat.mul_le_mul_left _ h)

end BDR.Tests
