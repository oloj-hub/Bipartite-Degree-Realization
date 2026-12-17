import BDR.PublicPath
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.Pi

/-! Executable table enumeration from the short codes of the public path.
Each code determines the visible grades and their labels. Scan the path
using the recorded bits to recover all processing statuses. Candidate
entries are then checked against the boundary condition and re-encoded
to remove padding ambiguities without a quadratic duplicate check. -/

namespace BDR.Entry
variable {n k : ℕ} {α : Type*}

abbrev Code (n : ℕ) (α : Type*) (k : ℕ) :=
  Bool × (Fin k → Option (Fin (n + 1) × α × Bool))

instance [DecidableEq α] : DecidableEq (Entry n α k) :=
  encode_injective.decidableEq

def readSlot (x : Fin (n + 1)) (p : Option (Fin (n + 1) × α × Bool)) :
    Option (α × Bool) :=
  p.bind fun t => if t.1 = x then some t.2 else none

def lookup (c : Code n α k) (x : Fin (n + 1)) : Option (α × Bool) :=
  (List.finRange k).findSome? fun i => readSlot x (c.2 i)

private theorem slot_present (e : Entry n α k) (x : ↥e.W) :
    ∃ i : Fin k, readSlot x.val (e.encode.2 i) = some (e.lab x, e.nextBit x.val) := by
  let a := (e.W.orderIsoOfFin rfl).symm x
  refine ⟨⟨a.val, Nat.lt_of_lt_of_le a.isLt e.size⟩, ?_⟩
  simp only [encode, dif_pos a.isLt]
  simp [readSlot, a]

private theorem slot_sound (e : Entry n α k) (x : Fin (n + 1))
    (i : Fin k) (y : α × Bool) (hy : readSlot x (e.encode.2 i) = some y) :
    ∃ h : x ∈ e.W, (e.lab ⟨x, h⟩, e.nextBit x) = y := by
  by_cases hi : i.val < e.W.card
  · let t := e.W.orderIsoOfFin rfl ⟨i.val, hi⟩
    have h : (if t.val = x then some (e.lab t, e.nextBit t.val) else none) = some y := by
      simpa only [readSlot, encode, dif_pos hi, Option.bind_some] using hy
    split at h
    · rename_i htx
      subst x
      exact ⟨t.property, Option.some.inj h⟩
    · contradiction
  · simp [readSlot, encode, hi] at hy

private theorem lookup_encode (e : Entry n α k) (x : Fin (n + 1)) :
    lookup e.encode x =
      if h : x ∈ e.W then some (e.lab ⟨x, h⟩, e.nextBit x) else none := by
  cases he : lookup e.encode x with
  | none =>
    split
    · rename_i hx
      obtain ⟨i, hi⟩ := slot_present e ⟨x, hx⟩
      have h := List.findSome?_eq_none_iff.mp he i (List.mem_finRange i)
      rw [hi] at h
      contradiction
    · rfl
  | some y =>
    obtain ⟨_, i, _, _, hi, _⟩ := List.findSome?_eq_some_iff.mp he
    obtain ⟨hx, hy⟩ := slot_sound e x i y hi
    rw [dif_pos hx, hy]

def visible (c : Code n α k) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => (lookup c i).isSome = true

private theorem visible_encode (e : Entry n α k) : visible e.encode = e.W := by
  ext x
  by_cases hx : x ∈ e.W <;> simp [visible, lookup_encode, hx]

/-- Between retained grades the processing bit stays constant. -/
def status (c : Code n α k) : (i : ℕ) → i < n + 1 → Bool
  | 0, _ => c.1
  | t + 1, ht =>
    let hi := Nat.lt_of_succ_lt ht
    match lookup c ⟨t + 1, ht⟩ with
    | some _ => true
    | none => match lookup c ⟨t, hi⟩ with
      | some p => p.2
      | none => status c t hi

private theorem status_encode (e : Entry n α k) (t : ℕ) (ht : t < n + 1) :
    status e.encode t ht = decide ((⟨t, ht⟩ : Fin (n + 1)) ∈ e.U) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let i : Fin (n + 1) := ⟨t, Nat.lt_of_succ_lt ht⟩
    let j : Fin (n + 1) := ⟨t + 1, ht⟩
    rw [status]
    by_cases hj : j ∈ e.W
    · have hu := e.subset hj
      simp [lookup_encode, show (⟨t + 1, ht⟩ : Fin (n + 1)) ∈ e.W from hj,
        show (⟨t + 1, ht⟩ : Fin (n + 1)) ∈ e.U from hu]
    have hx : (⟨t + 1, ht⟩ : Fin (n + 1)) ∉ e.W := hj
    by_cases hi : i ∈ e.W
    · have hy : (⟨t, i.isLt⟩ : Fin (n + 1)) ∈ e.W := hi
      simp [lookup_encode, hx, hy, nextBit, ht]
    · have hy : (⟨t, i.isLt⟩ : Fin (n + 1)) ∉ e.W := hi
      simp only [lookup_encode, dif_neg hx, dif_neg hy, ih]
      exact decide_eq_decide.mpr (e.adjacent_iff rfl hi hj)

def processed (c : Code n α k) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => status c i.val i.isLt = true

private theorem processed_encode (e : Entry n α k) : processed e.encode = e.U := by
  ext x
  simp [processed, status_encode]

def label [Inhabited α] (c : Code n α k) (x : Fin (n + 1)) : α :=
  ((lookup c x).getD (default, false)).1

private theorem label_encode [Inhabited α] (e : Entry n α k) (x : ↥e.W) :
    label e.encode x.val = e.lab x := by
  simp [label, lookup_encode, x.property]

def build (k : ℕ) (U W : Finset (Fin (n + 1))) (labels : Fin (n + 1) → α) :
    Option (Entry n α k) :=
  if hs : W ⊆ U then
    if hk : W.card ≤ k then
      if hb : ∀ i ∈ U, ∀ j : Fin (n + 1),
          (i.val + 1 = j.val ∨ j.val + 1 = i.val) → j ∉ U → i ∈ W then
        some ⟨U, W, hs, hk, fun x => labels x.val, hb⟩
      else none
    else none
  else none

private theorem build_encode [Inhabited α] (e : Entry n α k) :
    build k (processed e.encode) (visible e.encode) (label e.encode) = some e := by
  rw [processed_encode, visible_encode]
  have hl : (fun x : ↥e.W => label e.encode x.val) = e.lab := funext (label_encode e)
  rw [build, dif_pos e.subset, dif_pos e.size, dif_pos e.boundary, hl]

/-- Decode exactly the canonical public-path codes. The final comparison
rejects repeated grades, permuted slots, and inconsistent padding bits. -/
def decode [Inhabited α] [DecidableEq α] (c : Code n α k) : Option (Entry n α k) :=
  match build k (processed c) (visible c) (label c) with
  | some e => if e.encode = c then some e else none
  | none => none

@[simp] theorem decode_encode [Inhabited α] [DecidableEq α] (e : Entry n α k) :
    decode e.encode = some e := by
  simp [decode, build_encode]

theorem decode_eq_some_iff [Inhabited α] [DecidableEq α]
    {c : Code n α k} {e : Entry n α k} : decode c = some e ↔ e.encode = c := by
  constructor
  · intro h
    unfold decode at h
    split at h
    · split at h
      · rename_i henc
        rw [← Option.some.inj h]
        exact henc
      · contradiction
    · contradiction
  · rintro rfl
    exact decode_encode e

private theorem decode_unique [Inhabited α] [DecidableEq α]
    (a a' : Code n α k) (b : Entry n α k) (ha : b ∈ decode a) (ha' : b ∈ decode a') :
    a = a' :=
  (decode_eq_some_iff.mp ha).symm.trans (decode_eq_some_iff.mp ha')

/-- Enumerate the entries by scanning codes. The universe used here is
the one for codes, with no enumeration of processed subsets. -/
def entries (n : ℕ) (α : Type*) (k : ℕ) [Inhabited α] [DecidableEq α] [Fintype α] :
    Finset (Entry n α k) :=
  Finset.univ.filterMap decode decode_unique

@[simp] theorem mem_entries [Inhabited α] [DecidableEq α] [Fintype α]
    (e : Entry n α k) : e ∈ entries n α k := by
  exact (Finset.mem_filterMap decode).mpr ⟨e.encode, Finset.mem_univ _, decode_encode e⟩

theorem entries_nodup (n : ℕ) (α : Type*) (k : ℕ)
    [Inhabited α] [DecidableEq α] [Fintype α] : (entries n α k).val.Nodup :=
  (entries n α k).nodup

theorem card_entries_le (n : ℕ) (α : Type*) (k : ℕ)
    [Inhabited α] [DecidableEq α] [Fintype α] :
    (entries n α k).card ≤ 2 * ((n + 1) * (Fintype.card α * 2) + 1) ^ k := by
  have he : entries n α k = Finset.univ := Finset.eq_univ_of_forall mem_entries
  rw [he, Finset.card_univ]
  exact card_le n α k

end BDR.Entry
