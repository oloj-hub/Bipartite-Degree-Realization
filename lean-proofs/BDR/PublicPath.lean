import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Counting entries of the public path dynamic program

The public path runs through grades 0 to n. An entry remembers labels only at
W. A processed grade next to an unprocessed one must still belong to W.
Consequently a bit at grade 0 and one just after each grade of W suffice to
recover the entire processed set. Empty intervals may waste one bit.
-/

namespace BDR

/-- Processed grades, retained grades, and just the retained labels. -/
structure Entry (n : ℕ) (α : Type*) (k : ℕ) where
  U : Finset (Fin (n + 1))
  W : Finset (Fin (n + 1))
  subset : W ⊆ U
  size : W.card ≤ k
  lab : ↥W → α
  boundary : ∀ i ∈ U, ∀ j : Fin (n + 1),
    (i.val + 1 = j.val ∨ j.val + 1 = i.val) → j ∉ U → i ∈ W

namespace Entry

variable {n : ℕ} {α : Type*} {k : ℕ}

/-- Processing status at the next grade, with a dummy bit beyond the end. -/
def nextBit (e : Entry n α k) (i : Fin (n + 1)) : Bool :=
  if h : i.val + 1 < n + 1 then decide (⟨i.val + 1, h⟩ ∈ e.U) else false

/-- Two adjacent grades outside W have the same processing status. -/
theorem adjacent_iff (e : Entry n α k) {i j : Fin (n + 1)}
    (hij : i.val + 1 = j.val) (hi : i ∉ e.W) (hj : j ∉ e.W) :
    i ∈ e.U ↔ j ∈ e.U := by
  constructor
  · intro hui
    by_contra huj
    exact hi (e.boundary i hui j (.inl hij) huj)
  · intro huj
    by_contra hui
    exact hj (e.boundary j huj i (.inr hij) hui)

/-- Recover U from the first bit, W and the bits following W. -/
theorem processed_eq {e f : Entry n α k} (hw : e.W = f.W)
    (h0 : (0 : Fin (n + 1)) ∈ e.U ↔ 0 ∈ f.U)
    (hb : ∀ i ∈ e.W, e.nextBit i = f.nextBit i) : e.U = f.U := by
  suffices ∀ t (ht : t < n + 1), (⟨t, ht⟩ : Fin (n + 1)) ∈ e.U ↔ ⟨t, ht⟩ ∈ f.U from
    Finset.ext fun i => this i.val i.isLt
  intro t
  induction t with
  | zero => intro _; exact h0
  | succ t ih =>
    intro ht
    let i : Fin (n + 1) := ⟨t, Nat.lt_of_succ_lt ht⟩
    let j : Fin (n + 1) := ⟨t + 1, ht⟩
    change j ∈ e.U ↔ j ∈ f.U
    by_cases hi : i ∈ e.W
    · have h := hb i hi
      simpa [nextBit, i, j, ht] using h
    by_cases hj : j ∈ e.W
    · exact iff_of_true (e.subset hj) (f.subset (hw ▸ hj))
    have hi' : i ∉ f.W := hw ▸ hi
    have hj' : j ∉ f.W := hw ▸ hj
    exact (e.adjacent_iff rfl hi hj).symm.trans
      ((ih i.isLt).trans (f.adjacent_iff rfl hi' hj'))

/-- Store retained grades in increasing order and pad unused slots with none. -/
def encode (e : Entry n α k) :
    Bool × (Fin k → Option (Fin (n + 1) × α × Bool)) :=
  (decide (0 ∈ e.U), fun i =>
    if h : i.val < e.W.card then
      let x := e.W.orderIsoOfFin rfl ⟨i.val, h⟩
      some (x.val, e.lab x, e.nextBit x.val)
    else none)

private theorem slot (e : Entry n α k) (x : ↥e.W) :
    ∃ i : Fin k, e.encode.2 i = some (x.val, e.lab x, e.nextBit x.val) := by
  let a := (e.W.orderIsoOfFin rfl).symm x
  refine ⟨⟨a.val, Nat.lt_of_lt_of_le a.isLt e.size⟩, ?_⟩
  change (if h : a.val < e.W.card then _ else _) = _
  rw [dif_pos a.isLt]
  simp [a]

private theorem retained {e f : Entry n α k} (h : e.encode = f.encode)
    (x : Fin (n + 1)) (hx : x ∈ e.W) :
    ∃ hy : x ∈ f.W, e.lab ⟨x, hx⟩ = f.lab ⟨x, hy⟩ ∧ e.nextBit x = f.nextBit x := by
  obtain ⟨i, hi⟩ := e.slot ⟨x, hx⟩
  rw [h] at hi
  by_cases hi' : i.val < f.W.card
  · let y := f.W.orderIsoOfFin rfl ⟨i.val, hi'⟩
    have hy : (y.val, f.lab y, f.nextBit y.val) =
        (x, e.lab ⟨x, hx⟩, e.nextBit x) := by
      exact Option.some.inj (by simpa only [encode, dif_pos hi'] using hi)
    obtain ⟨hyx, heq⟩ := Prod.mk.inj hy
    subst x
    exact ⟨y.property, Prod.mk.inj heq.symm⟩
  · simp [encode, hi'] at hi

/-- Distinct table entries have distinct codes, even for arbitrary label types. -/
theorem encode_injective : Function.Injective (encode (n := n) (α := α) (k := k)) := by
  intro e f h
  have hw : e.W = f.W := Finset.ext fun x =>
    ⟨fun hx => (retained h x hx).choose, fun hx => (retained h.symm x hx).choose⟩
  have h0 : (0 : Fin (n + 1)) ∈ e.U ↔ 0 ∈ f.U := by
    simpa [encode] using congrArg Prod.fst h
  have hu := processed_eq hw h0 fun x hx => (retained h x hx).choose_spec.2
  have hl := retained h
  cases e
  cases f
  simp only at hw hu hl
  subst_vars
  congr 1
  funext x
  exact (hl x.val x.property).choose_spec.1

noncomputable instance [Fintype α] : Fintype (Entry n α k) :=
  Fintype.ofInjective encode encode_injective

/-- A uniform counting bound for public paths, including k = 0. -/
theorem card_le (n : ℕ) (α : Type*) (k : ℕ) [Fintype α] :
    Fintype.card (Entry n α k) ≤ 2 * ((n + 1) * (Fintype.card α * 2) + 1) ^ k := by
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_option] using
    Fintype.card_le_of_injective (encode (n := n) (α := α) (k := k)) encode_injective

/-- Polynomially many possible labels give at most n^O(k+1) table entries. -/
theorem card_le_pow (n : ℕ) (α : Type*) (k d : ℕ) [Fintype α]
    (hn : 2 ≤ n) (hl : Fintype.card α ≤ n ^ d) :
    Fintype.card (Entry n α k) ≤ n ^ ((d + 4) * (k + 1)) := by
  have hgrade : n + 1 ≤ n ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans (by omega : n + 1 ≤ n * 2) (Nat.mul_le_mul_left n hn)
  have hlabel : Fintype.card α * 2 ≤ n ^ (d + 1) := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul hl hn
  have hrecord : (n + 1) * (Fintype.card α * 2) ≤ n ^ (d + 3) := by
    rw [show d + 3 = 2 + (d + 1) by omega, Nat.pow_add]
    exact Nat.mul_le_mul hgrade hlabel
  have hslot : (n + 1) * (Fintype.card α * 2) + 1 ≤ n ^ (d + 4) := by
    rw [Nat.pow_succ]
    have hp : 0 < n ^ (d + 3) := Nat.pow_pos (by omega)
    exact Nat.le_trans (by omega : _ ≤ n ^ (d + 3) * 2)
      (Nat.mul_le_mul_left _ hn)
  have hbit : 2 ≤ n ^ (d + 4) := Nat.le_trans hn (Nat.le_pow (by omega))
  apply Nat.le_trans (card_le n α k)
  rw [Nat.pow_mul, Nat.pow_succ, Nat.mul_comm 2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hslot k) hbit

end Entry
end BDR
