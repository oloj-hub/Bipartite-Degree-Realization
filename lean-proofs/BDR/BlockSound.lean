import BDR.BlockTests
import BDR.BlockPartition

/-!
# Soundness of the block tests

The interval checks give a unique block for each grade. The profile
checks then recover one allocation for all blocks. For each rank,
minimize its penalty over the interval certified by the two endpoint
labels. The minimizing grade belongs to a requested block, so its
comparison has been checked.
-/

open Finset

namespace BDR.Sharp

variable {n m : ℕ} {d : Fin n → ℕ}

/-- Every valid assignment of block labels certifies a realization. -/
theorem block_sound (hd : ∀ v, d v < n) {f : Grade m → BLabel d m}
    (hf : (blockTests d m).Valid f) : Realizable d := by
  let A (i) := (f i).val
  have check (i j) (h : (blockTests d m).needs i (f i) j) :
      Check d i j (A i) (A j) := of_decide_eq_true (hf i j h)
  have self (i) := check i i (Or.inl rfl)
  have requested (i j) (hp : (A i).p ≤ j) (hq : j ≤ (A i).q) :=
    check i j (Or.inr (Or.inr (Or.inr (decide_eq_true ⟨hp, hq⟩))))
  have next (i j : Grade m) (h : i.val + 1 = j.val) :=
    (check i j (Or.inr (Or.inl h))).next h
  have ord (i) := (self i).ord
  obtain ⟨first, balance⟩ := (self 0).first rfl
  obtain ⟨last, top⟩ := (self (Fin.last m)).last rfl
  have adj (i j : Grade m) (h : i.val + 1 = j.val) := (next i j h).1
  obtain ⟨b, mono, _, fiber⟩ :=
    blocks_of_boundaries (fun i => (A i).lo) (fun i => (A i).hi) ord first last adj
  obtain ⟨s, profile⟩ := profiles_sound (R := fun i => (A i).R)
    (a := fun i => (A i).a.val) (e := fun i => (A i).e.val)
    hd fiber ord last adj (fun i => (f i).property.1) top fun i j h => (next i j h).2
  have left (i) : b (A i).lo = i := (fiber i _).mpr ⟨le_rfl, ord i⟩
  have right (i) : b (A i).hi = i := (fiber i _).mpr ⟨ord i, le_rfl⟩
  have hs : (∑ v ∈ s, d v) = ∑ v ∈ sᶜ, d v := by
    have zero := left 0
    rw [first] at zero
    rw [(profile 0 0 zero).2.2] at balance
    simp only [Fin.val_zero, excess, Nat.sub_zero] at balance
    have := sum_add_sum_compl s d
    omega
  apply realizable_of_row_admissible s hs
  intro y' hy'
  let y : Grade n := ⟨y', Nat.lt_succ_of_le hy'⟩
  let i := b y
  obtain ⟨lo, hi⟩ := (fiber i y).mp rfl
  obtain ⟨x, hxL, hxU, peak⟩ := exists_peak d s _ _ y (self i).bounds
  let j := b x
  have hp : (A i).p ≤ j := by
    rw [(requested i _ le_rfl (self i).order).left rfl] at hxL
    exact (left _).ge.trans (mono hxL)
  have hq : j ≤ (A i).q := by
    rw [(requested i _ (self i).order le_rfl).right rfl] at hxU
    exact (mono hxU).trans (right _).le
  obtain ⟨xlo, xhi⟩ := (fiber j x).mp rfl
  have px := profile j x rfl
  have row := (requested i j hp hq).row hp hq y x lo hi xlo xhi
  rw [px.1, px.2.1, px.2.2, (profile i y rfl).2.2] at row
  exact ⟨x.val, Nat.le_of_lt_succ x.isLt, (block_row_iff hs y.val x.val).mp (row peak)⟩

end BDR.Sharp
