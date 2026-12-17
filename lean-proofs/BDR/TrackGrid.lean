import BDR.ContactData
import BDR.Tracks

/-! Recover the grade windows of the public path from the closed
intervals of an ordered layout. Each occurrence keeps its own numeric
identifier throughout the conversion. -/

namespace BDR.Layout.Tracks
open BDR.OrderedGrid

variable {E : Type} {X Y : E → ℕ} {tag : E → Bool} {h r n : ℕ}
  (T : Tracks X Y tag h r)

private theorem hi_lt (sep : ∀ a b, X a + Y b < n)
    {i j : ℕ} (hi : i < h) (hj : j < r) : T.hi i j < n := by
  obtain ⟨_, b, _, hb⟩ := T.endpoints i j hi hj
  have := sep b b
  rw [hb]
  split <;> omega

/-- Convert closed track intervals to the half-open convention of Grid.
In row X, the position of a token of grade z is n-z. -/
def grid (d : ℕ → ℕ) (R S : Finset ℕ) (sep : ∀ a b, X a + Y b < n) : Grid n h r where
  lo := T.lo
  hi := fun i j => T.hi i (j-1) + 1
  pos := fun i v => if T.isX i then n - d v else d v
  up := fun _ => S
  down := fun _ => R
  track := by
    intro i j hi hj
    simp only [Nat.add_sub_cancel]
    have := T.hi_lt sep hi hj
    have := T.pos i j hi hj
    omega
  ordered := by
    intro i j k hi hj hjk hk
    exact T.ordered i (j-1) k hi (by omega) hk

/-- The grade of the contact on the first of the two rows. -/
def firstGrade (n i j : ℕ) : ℕ :=
  if T.isX i then n - X (T.contact i j) else Y (T.contact i j)

/-- The grade on the following row uses the other coordinate. -/
def secondGrade (n i j : ℕ) : ℕ :=
  if T.isX i then Y (T.contact i j) else n - X (T.contact i j)

/-- The recovered contact grades meet all spatial conditions of the
ordered-grid argument before invoking the plateau count inequalities. -/
theorem contactData (d : ℕ → ℕ) (R S : Finset ℕ) (sep : ∀ a b, X a + Y b < n)
    (hd : ∀ v ∈ S ∪ R, d v ≤ n) :
    (T.grid d R S sep).ContactData n d R S T.isX (T.firstGrade n) (T.secondGrade n) := by
  constructor
  · constructor
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · intro i j hi hj
      have := T.hi_lt sep hi hj
      simp [grid]
      omega
    · intro i v _ hx hv
      have := hd v hv
      simp [grid, hx]
      omega
    · intro i v _ hx _
      simp [grid, hx]
    · exact T.alt
  · intro i j hi hj
    have := T.first i j hi hj
    cases hx : T.isX i <;> simp [Grid.low, Grid.high, grid, firstGrade, hx] at * <;> omega
  · intro i j hi hj
    have := T.second i j hi hj
    have alt := T.alt i hi
    cases hx : T.isX i <;> cases hy : T.isX (i+1) <;>
      simp [Grid.low, Grid.high, grid, secondGrade, hx, hy] at * <;> omega
  · intro i j a s b t hi hj hx hy hs ht hr hr'
    obtain ⟨_, u, _, hu⟩ := T.endpoints i (a+s-1) hi (by omega)
    obtain ⟨_, v, _, hv⟩ := T.endpoints j (b+t-1) hj (by omega)
    have := sep u v
    simp [Grid.low, Grid.high, grid, hx, hy] at hu hv ⊢
    omega
  · intro i a s b t hi hs ht hr hr'
    have same : T.isX i = T.isX (i+2) := by
      have hl := T.alt i (by omega)
      have hu := T.alt (i+1) hi
      cases h₁ : T.isX i <;> cases h₂ : T.isX (i+1) <;> cases h₃ : T.isX (i+2) <;>
        simp_all
    have ord := T.later i (i+2) (a+s-1) b (by omega) hi same (by omega) (by omega)
    have hb := T.hi_lt sep (i := i+2) (j := b) hi (by omega)
    have hl := T.pos (i+2) b hi (by omega)
    constructor <;> intro hx <;> simp [Grid.low, Grid.high, grid, ← same, hx] <;> omega

/-- The family on the first interface determines whether we use the
original comparison path or the transposed path for the whole grid. -/
theorem contacts (n : ℕ) (P : ℕ → ℕ → Prop)
    (hp : ∀ e, if tag e then P (n-X e) (Y e) else P (Y e) (n-X e)) :
    ∀ i j, i+1 < h → j < r →
      if T.family then P (T.firstGrade n i j) (T.secondGrade n i j)
      else P (T.secondGrade n i j) (T.firstGrade n i j) := by
  intro i j hi hj
  have hc := hp (T.contact i j)
  rw [T.tags i j hi hj] at hc
  cases hx : T.isX i <;> cases hf : T.family <;>
    simpa [firstGrade, secondGrade, hx, hf] using hc

end BDR.Layout.Tracks
