import BDR.Enumerate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Ring

/-!
# A counted decoder for the public-path codes

The counted version scans all slots of a code for each lookup. At a
successor grade it evaluates both lookups and the recursive status, even
if the first lookup already determines the result. It materializes the
two grade sets once and checks the boundary on all grade pairs. Finally
it compares all slots with the canonical re-encoding, including padding.

The charge counts slot and initial-bit reads, status updates, and visits
to grade and slot predicates. Membership in either materialized set and
access to its ordered grades are treated as indexed reads. This model
does not measure the representation cost of Lean finite sets or labels.
-/

namespace BDR.Entry
open Finset

variable {n k : ℕ} {α : Type*}

namespace Audit

/-- The scan keeps the first match and reads all subsequent slots too. -/
private def scan (c : Code n α k) (x : Fin (n + 1)) :
    List (Fin k) → Option (α × Bool) × ℕ
  | [] => (none, 0)
  | i :: is =>
    let tail := scan c x is
    let result := match readSlot x (c.2 i) with
      | none => tail.1
      | some y => some y
    (result, tail.2 + 1)

private theorem scan_spec (c : Code n α k) (x : Fin (n + 1)) (is : List (Fin k)) :
    scan c x is = (is.findSome? fun i => readSlot x (c.2 i), is.length) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    cases h : readSlot x (c.2 i) <;> simp [scan, List.findSome?, ih, h]

def lookupCounted (c : Code n α k) (x : Fin (n + 1)) :=
  scan c x (List.finRange k)

theorem lookupCounted_spec (c : Code n α k) (x : Fin (n + 1)) :
    lookupCounted c x = (lookup c x, k) := by
  rw [lookupCounted, scan_spec, List.length_finRange]
  rfl

/-- One read of the initial bit, then two slot scans and one status
update at each step from grade zero to the requested grade. -/
def statusCounted (c : Code n α k) : (i : ℕ) → i < n + 1 → Bool × ℕ
  | 0, _ => (c.1, 1)
  | t + 1, ht =>
    let hi := Nat.lt_of_succ_lt ht
    let prev := statusCounted c t hi
    let here := lookupCounted c ⟨t+1,ht⟩
    let before := lookupCounted c ⟨t,hi⟩
    let result := match here.1 with
      | some _ => true
      | none => match before.1 with
        | some p => p.2
        | none => prev.1
    (result, prev.2 + (here.2 + before.2 + 1))

theorem statusCounted_spec (c : Code n α k) (i : ℕ) (hi : i < n+1) :
    statusCounted c i hi = (status c i hi, 1 + i * (k + k + 1)) := by
  induction i with
  | zero => simp [statusCounted, status]
  | succ i ih =>
    rw [statusCounted, status, ih, lookupCounted_spec, lookupCounted_spec,
      Nat.succ_mul]
    simp only [Nat.add_assoc]
    rfl

section Filter

variable {β : Type}

/-- Filter once, accumulating both the selected items and one visit
per item in addition to any probes used by the predicate. -/
private def takeStep (test : β → Bool × ℕ) (x : β)
    (acc : Multiset β × ℕ) : Multiset β × ℕ :=
  let t := test x
  (if t.1 then x ::ₘ acc.1 else acc.1, (t.2 + 1) + acc.2)

private instance (test : β → Bool × ℕ) : LeftCommutative (takeStep test) where
  left_comm x y acc := by
    cases hx : (test x).1 <;> cases hy : (test y).1 <;>
      simp [takeStep, hx, hy, Nat.add_left_comm, Multiset.cons_swap]

private theorem fold_spec (s : Multiset β) (test : β → Bool × ℕ) :
    s.foldr (takeStep test) (0,0) =
    (s.filter (fun x => (test x).1 = true), (s.map (fun x => (test x).2 + 1)).sum) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
    rw [Multiset.foldr_cons, ih]
    cases h : (test x).1 <;> simp [takeStep, h]

private def selectCounted (s : Finset β) (test : β → Bool × ℕ) : Finset β × ℕ :=
  let r := s.val.foldr (takeStep test) (0,0)
  (⟨r.1, by
    dsimp [r]
    rw [fold_spec]
    exact s.nodup.filter _⟩, r.2)

private theorem select_spec (s : Finset β) (test : β → Bool × ℕ) :
    selectCounted s test =
      (s.filter (fun x => (test x).1 = true), ∑ x ∈ s, ((test x).2 + 1)) := by
  apply Prod.ext
  · apply Finset.val_inj.mp
    simp only [selectCounted, fold_spec, filter_val]
  · simp only [selectCounted, fold_spec]
    rfl

private def allCounted [Fintype β] (test : β → Bool × ℕ) : Bool × ℕ :=
  let r := selectCounted univ test
  (decide (r.1.card = Fintype.card β), r.2)

private theorem all_spec [Fintype β] (test : β → Bool × ℕ) :
    allCounted test =
      (decide (∀ x, (test x).1 = true), ∑ x, ((test x).2 + 1)) := by
  rw [allCounted, select_spec]
  apply Prod.ext
  · apply decide_eq_decide.mpr
    rw [card_eq_iff_eq_univ]
    simp
  · rfl

end Filter


def processedCounted (c : Code n α k) : Finset (Fin (n+1)) × ℕ :=
  selectCounted univ fun i => statusCounted c i.val i.isLt

/-- Share the results of slot searches between the visible-set computation
and all later label reads. -/
def lookupTable (c : Code n α k) : Vector (Option (α × Bool) × ℕ) (n+1) :=
  Vector.ofFn (lookupCounted c)

def visibleCounted (table : Vector (Option (α × Bool) × ℕ) (n+1)) :
    Finset (Fin (n+1)) × ℕ :=
  selectCounted univ fun i =>
    let r := table[i.val]
    (r.1.isSome, r.2)

theorem processedCounted_spec (c : Code n α k) :
    processedCounted c = (processed c, ∑ i : Fin (n+1), (1 + i.val * (k + k + 1) + 1)) := by
  simp only [processedCounted, select_spec, statusCounted_spec, processed]

theorem visibleCounted_spec (c : Code n α k) :
    visibleCounted (lookupTable c) = (visible c, (n+1) * (k+1)) := by
  simp only [visibleCounted, lookupTable, Vector.getElem_ofFn, select_spec, lookupCounted_spec,
    visible, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul]

variable (U W : Finset (Fin (n+1)))

private abbrev Valid (k : ℕ) : Prop :=
  W ⊆ U ∧ W.card ≤ k ∧ ∀ i ∈ U, ∀ j : Fin (n+1),
    (i.val + 1 = j.val ∨ j.val + 1 = i.val) → j ∉ U → i ∈ W

/-- Three indexed reads per grade pair, one visit for their joint test,
and a single size test. Checking containment on every pair pads the scan. -/
def guardCounted (k : ℕ) : Bool × ℕ :=
  let r := allCounted fun p : Fin (n+1) × Fin (n+1) =>
    let i := p.1
    let j := p.2
    let wi := decide (i ∈ W)
    let ui := decide (i ∈ U)
    let uj := decide (j ∈ U)
    (decide ((wi = true → ui = true) ∧
      (ui = true → (i.val + 1 = j.val ∨ j.val + 1 = i.val) → ¬ uj = true → wi = true)), 3)
  (r.1 && decide (W.card ≤ k), r.2 + 1)

private theorem guard_spec (k : ℕ) :
    guardCounted U W k = (decide (Valid U W k), (n+1)*(n+1)*4 + 1) := by
  rw [guardCounted, all_spec]
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, Prod.forall, Valid]
    constructor
    · rintro ⟨h,hk⟩
      exact ⟨fun i hi => (h i 0).1 hi,hk,fun i hi j => (h i j).2 hi⟩
    · rintro ⟨hs,hk,hb⟩
      exact ⟨fun i j => ⟨fun hi => hs hi,fun hi => hb i hi j⟩,hk⟩
  · simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]

private theorem guard_ok (k : ℕ) : (guardCounted U W k).1 = true ↔ Valid U W k := by
  rw [guard_spec]
  exact decide_eq_true_iff

variable [Inhabited α]

private def candidate (c : Code n α k) (h : Valid U W k) : Entry n α k :=
  ⟨U,W,h.1,h.2.1,fun x => label c x.val,h.2.2⟩

private def cachedCandidate (table : Vector (Option (α × Bool) × ℕ) (n+1))
    (h : Valid U W k) : Entry n α k :=
  ⟨U,W,h.1,h.2.1,fun x => (table[x.val.val].1.getD (default,false)).1,h.2.2⟩

private theorem cachedCandidate_eq (c : Code n α k) (h : Valid U W k) :
    cachedCandidate U W (lookupTable c) h = candidate U W c h := by
  simp only [cachedCandidate, candidate, lookupTable, Vector.getElem_ofFn, lookupCounted_spec, label]

private theorem build_valid (c : Code n α k) (h : Valid U W k) :
    build k U W (label c) = some (candidate U W c h) := by
  rw [build, dif_pos h.1, dif_pos h.2.1, dif_pos h.2.2]
  rfl

private theorem build_invalid (c : Code n α k) (h : ¬ Valid U W k) :
    build k U W (label c) = none := by
  unfold build
  split
  · split
    · split
      · exact (h ⟨by assumption, by assumption, by assumption⟩).elim
      · rfl
    · rfl
  · rfl


variable [DecidableEq α]

/-- Read the grade in position i of the ordered visible set and its
following status, and compare with slot i. Even a padding slot is charged
a full label lookup, using grade zero as a dummy in that case. -/
private def compareSlot (c : Code n α k) (i : Fin k) : Bool × ℕ :=
  let x := if hi : i.val < W.card then
      (W.orderIsoOfFin rfl ⟨i.val,hi⟩).val else 0
  let p := lookupCounted c x
  let bit := if ht : x.val+1 < n+1 then decide (⟨x.val+1,ht⟩ ∈ U) else false
  let expected := if i.val < W.card then some (x,(p.1.getD (default,false)).1,bit) else none
  (decide (expected = c.2 i), p.2 + 3)

private theorem compareSlot_ok (c : Code n α k) (h : Valid U W k) (i : Fin k) :
    (compareSlot U W c i).1 = true ↔ (candidate U W c h).encode.2 i = c.2 i := by
  simp only [compareSlot, lookupCounted_spec, decide_eq_true_eq, candidate, encode,
    nextBit, label]
  by_cases hi : i.val < W.card <;> simp only [hi, if_true, if_false, dif_pos, dif_neg,
    not_false_eq_true]
  rfl

private theorem compareSlot_cost (c : Code n α k) (i : Fin k) :
    (compareSlot U W c i).2 = k+3 := by
  simp only [compareSlot, lookupCounted_spec]

/-- Compare every slot and the two initial bits. -/
def canonicalCounted (c : Code n α k) : Bool × ℕ :=
  let r := allCounted (compareSlot U W c)
  (decide (decide (0 ∈ U) = c.1) && r.1, r.2 + 2)

private theorem canonical_ok (c : Code n α k) (h : Valid U W k) :
    (canonicalCounted U W c).1 = true ↔ (candidate U W c h).encode = c := by
  rw [canonicalCounted, all_spec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, compareSlot_ok U W c h]
  rw [Prod.ext_iff, funext_iff]
  rfl

theorem canonicalCounted_cost (c : Code n α k) :
    (canonicalCounted U W c).2 = k*(k+4)+2 := by
  simp only [canonicalCounted, all_spec, compareSlot_cost, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul]

end Audit


open Audit

/-- The cost depends only on the input length and the code length. The
first sum counts the repeated status scans, the next term the visible
set, then come the boundary and canonical checks. -/
def decodeWork (n k : ℕ) : ℕ :=
  (∑ i : Fin (n+1), (1 + i.val * (k + k + 1) + 1)) +
    (n+1)*(k+1) + ((n+1)*(n+1)*4 + 1) + (k*(k+4)+2)

/-- A padded scan, charging the canonical test even on codes failing
the guard. Later table tests read the cached labels by grade. -/
def decodeCounted [Inhabited α] [DecidableEq α] (c : Code n α k) :
    Option (Entry n α k) × ℕ :=
  let u := processedCounted c
  let table := lookupTable c
  let v := visibleCounted table
  let g := guardCounted u.1 v.1 k
  let a := canonicalCounted u.1 v.1 c
  let result := if h : g.1 = true then
      if a.1 then some (cachedCandidate u.1 v.1 table ((guard_ok u.1 v.1 k).mp h)) else none
    else none
  (result, u.2 + v.2 + g.2 + a.2)

theorem decodeCounted_fst [Inhabited α] [DecidableEq α] (c : Code n α k) :
    (decodeCounted c).1 = decode c := by
  unfold decodeCounted
  simp only [processedCounted_spec, visibleCounted_spec]
  by_cases h : Valid (processed c) (visible c) k
  · have hg := (guard_ok _ _ _).mpr h
    rw [dif_pos hg, decode, build_valid _ _ _ h]
    simp only [canonical_ok _ _ _ h, cachedCandidate_eq]
  · have hg := mt (guard_ok _ _ _).mp h
    rw [dif_neg hg, decode, build_invalid _ _ _ h]

theorem decodeCounted_snd [Inhabited α] [DecidableEq α] (c : Code n α k) :
    (decodeCounted c).2 = decodeWork n k := by
  simp only [decodeCounted, processedCounted_spec, visibleCounted_spec, guard_spec,
    canonicalCounted_cost, decodeWork]

theorem decodeCounted_spec [Inhabited α] [DecidableEq α] (c : Code n α k) :
    decodeCounted c = (decode c, decodeWork n k) :=
  Prod.ext (decodeCounted_fst c) (decodeCounted_snd c)

theorem decodeWork_add_one_le (n k : ℕ) :
    decodeWork n k + 1 ≤ 16 * (n+1)^2 * (k+1)^2 := by
  have h : (∑ i : Fin (n+1), (1 + i.val * (k + k + 1) + 1)) ≤
      (n+1) * (1 + n * (k + k + 1) + 1) := by
    have hle (i : Fin (n+1)) (_ : i ∈ (univ : Finset (Fin (n+1)))) :
        1 + i.val * (k + k + 1) + 1 ≤ 1 + n * (k + k + 1) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)) _) _
    simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
      sum_le_card_nsmul univ (fun i : Fin (n+1) => 1 + i.val * (k + k + 1) + 1) _ hle
  unfold decodeWork
  have h' := Nat.add_le_add_right h ((n+1)*(k+1))
  apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h' _) _) _).trans
  ring_nf
  omega

theorem decodeWork_le (n k : ℕ) : decodeWork n k ≤ 16 * (n+1)^2 * (k+1)^2 :=
  (Nat.le_succ _).trans (decodeWork_add_one_le n k)

/-- Include the outer table visit that calls the decoder. -/
theorem decodeWork_add_one_le_pow (hn : 2 ≤ n) (hk : k ≤ n) :
    decodeWork n k + 1 ≤ n ^ 12 := by
  have h₁ : n+1 ≤ n^2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans (by omega : n+1 ≤ n*2) (Nat.mul_le_mul_left n hn)
  have h₂ : k+1 ≤ n^2 := (Nat.succ_le_succ hk).trans h₁
  have h₃ : 16 ≤ n^4 := Nat.pow_le_pow_left hn 4
  calc
    _ ≤ 16 * (n+1)^2 * (k+1)^2 := decodeWork_add_one_le n k
    _ ≤ n^4 * (n^2)^2 * (n^2)^2 := Nat.mul_le_mul
      (Nat.mul_le_mul h₃ (Nat.pow_le_pow_left h₁ 2)) (Nat.pow_le_pow_left h₂ 2)
    _ = n^12 := by ring

theorem decodeCounted_le [Inhabited α] [DecidableEq α] (c : Code n α k) :
    (decodeCounted c).2 ≤ 16 * (n+1)^2 * (k+1)^2 := by
  rw [decodeCounted_snd]
  exact decodeWork_le n k

end BDR.Entry
