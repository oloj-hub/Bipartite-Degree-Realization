import BDR.OrderedGrid
import BDR.Exchange

/-! Interface between contacts on the greedy path and the ordered grid.
All rows and tracks are indexed from zero. The arguments a,s specify
the tracks [a,a+s). Grade windows have both endpoints included. -/

namespace BDR.OrderedGrid.Grid

variable {N n h r : ℕ}

/-- Occurrence IDs carry the original input grades. Coordinates on X
are reversed, so all grid tracks still progress from left to right. -/
structure TokenData (G : Grid N h r) (n : ℕ) (d : ℕ → ℕ) (R S : Finset ℕ)
    (isX : ℕ → Bool) : Prop where
  down : ∀ i, i < h → G.down i = R
  up : ∀ i, i < h → G.up i = S
  bound : ∀ i j, i < h → j < r → G.hi i (j+1) ≤ n+1
  dec : ∀ i v, i < h → isX i = true → v ∈ G.up i ∪ G.down i → G.pos i v + d v = n
  inc : ∀ i v, i < h → isX i = false → v ∈ G.up i ∪ G.down i → G.pos i v = d v
  alt : ∀ i, i+1 < h → isX i ≠ isX (i+1)

/-- Minimum grade in the window. -/
def low (G : Grid N h r) (n : ℕ) (isX : ℕ → Bool) (i a s : ℕ) : ℕ :=
  if isX i then n + 1 - G.hi i (a+s) else G.lo i a

/-- Maximum grade in the window. -/
def high (G : Grid N h r) (n : ℕ) (isX : ℕ → Bool) (i a s : ℕ) : ℕ :=
  if isX i then n - G.lo i a else G.hi i (a+s) - 1

/-- The plateau of the contact coordinate at u meets the count interval
of D between the two neighboring contacts l and r. -/
def Bracket (D : Multiset ℕ) (u l r : ℕ) : Prop :=
  ∃ C : ℕ, Exchange.countGE D (u+1) ≤ (C : ℤ) ∧ (C : ℤ) ≤ Exchange.countGE D u ∧
    min l r ≤ C ∧ C ≤ max l r

/-- x i j is the grade on row i facing row i+1, and y i j is the grade
on row i+1 facing row i, for contact j. The two paths are disjoint
in grade order, and successive visits to either path move forward. -/
structure ContactData (G : Grid N h r) (n : ℕ) (d : ℕ → ℕ) (R S : Finset ℕ)
    (isX : ℕ → Bool) (x y : ℕ → ℕ → ℕ) : Prop where
  tokens : G.TokenData n d R S isX
  first : ∀ i j, i+1 < h → j < r →
    G.low n isX i j 1 ≤ x i j ∧ x i j ≤ G.high n isX i j 1
  second : ∀ i j, i+1 < h → j < r →
    G.low n isX (i+1) j 1 ≤ y i j ∧ y i j ≤ G.high n isX (i+1) j 1
  across : ∀ i j a s b t, i < h → j < h → isX i = true → isX j = false →
    0 < s → 0 < t → a+s ≤ r → b+t ≤ r → G.high n isX j b t < G.low n isX i a s
  later : ∀ i a s b t, i+2 < h → 0 < s → 0 < t → a+s ≤ r → b+t ≤ r →
    (isX i = true → G.high n isX (i+2) b t < G.low n isX i a s) ∧
    (isX i = false → G.high n isX i a s < G.low n isX (i+2) b t)

/-- Count intervals for both coordinates of every interior contact. -/
structure Brackets (h r : ℕ) (d : ℕ → ℕ) (R S : Finset ℕ) (x y : ℕ → ℕ → ℕ) : Prop where
  first : ∀ i j, i+1 < h → 0 < j → j+1 < r →
    Bracket (R.val.map d) (x i j) (y i (j-1)) (y i (j+1))
  second : ∀ i j, i+1 < h → 0 < j → j+1 < r →
    Bracket (S.val.map d) (y i j) (x i (j-1)) (x i (j+1))

variable {G : Grid N h r} {d : ℕ → ℕ} {R S : Finset ℕ} {isX : ℕ → Bool}

theorem TokenData.bounds (T : G.TokenData n d R S isX) (i a s : ℕ)
    (hi : i < h) (hs : 0 < s) (hr : a+s ≤ r) :
    G.lo i a < G.hi i (a+s) ∧ G.hi i (a+s) ≤ n+1 := by
  have hl := (G.widths.bounds i a s hi hs hr).1
  unfold span at hl
  have hu := T.bound i (a+s-1) hi (by omega)
  rw [show a+s-1+1 = a+s by omega] at hu
  omega

theorem TokenData.separated (T : G.TokenData n d R S isX) (i a s b t : ℕ)
    (hi : i < h) (hs : 0 < s) (ht : 0 < t) (hab : a+s ≤ b) (hr : b+t ≤ r) :
    (isX i = true → G.high n isX i b t < G.low n isX i a s) ∧
    (isX i = false → G.high n isX i a s < G.low n isX i b t) := by
  have hb := T.bounds i b t hi ht hr
  have ha := T.bounds i a s hi hs (by omega)
  have ho := G.ordered i (a+s) b hi (by omega) hab (by omega)
  constructor <;> intro hx <;> simp [low, high, hx] <;> omega

end BDR.OrderedGrid.Grid
